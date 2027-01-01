//! IETF `mlswg/mls-implementations` `MLSClient` gRPC server wrapping `rmls`
//! (supports both `RustCryptoProvider` and `LibcruxPqProvider` backends).

use std::collections::HashMap;
use std::sync::Mutex;

use rand_core::{Rng, TryCryptoRng, TryRng};
use rmls::codec::{Decode, Encode, Writer};
use rmls::commit::KeyPackageSecrets;
use rmls::crypto::{CryptoProvider, LibcruxPqProvider, RustCryptoProvider};
use rmls::framing::{
    FramedContent, FramedContentBody, MlsMessage, MlsMessageBody, PublicMessage,
    sign_framed_content,
};
use rmls::group::{CommitOptions, Group, GroupConfig, ProcessedMessage, StagedCommit};
use rmls::proposals::{Proposal, ReInitProposal};
use rmls::tree::RatchetTree;
use rmls::types::{
    Capabilities, CipherSuite, Credential, Extension, ExternalSender, GroupInfo, KeyPackage,
    Lifetime, PreSharedKeyId, ProtocolVersion, Psk, ResumptionPskUsage, SecretBytes, Sender,
    WireFormat,
};
use tonic::{Request, Response, Status, transport::Server};

pub mod pb {
    tonic::include_proto!("mls_client");
}

use pb::mls_client_server::{MlsClient, MlsClientServer};
use pb::*;

struct OsXorShiftRng(u64);

impl OsXorShiftRng {
    fn from_time() -> Self {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos() as u64)
            .unwrap_or(0x1234_5678_9ABC_DEF0);
        Self(nanos ^ 0x9E37_79B9_7F4A_7C15)
    }
}

impl TryRng for OsXorShiftRng {
    type Error = core::convert::Infallible;
    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        Ok(self.try_next_u64()? as u32)
    }
    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        Ok(z ^ (z >> 31))
    }
    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), Self::Error> {
        for chunk in dest.chunks_mut(8) {
            let b = self.try_next_u64()?.to_le_bytes();
            chunk.copy_from_slice(&b[..chunk.len()]);
        }
        Ok(())
    }
}
impl TryCryptoRng for OsXorShiftRng {}

fn map_err<E: std::fmt::Debug>(ctx: &str, e: E) -> Status {
    Status::internal(format!("{ctx}: {e:?}"))
}

fn default_caps() -> Capabilities {
    Capabilities {
        versions: vec![ProtocolVersion::Mls10 as u16],
        cipher_suites: vec![0x0001, 0x0003, 0x0010, 0x0020],
        extensions: vec![],
        proposals: vec![],
        credentials: vec![Credential::BASIC_TYPE],
    }
}

fn default_lifetime() -> Lifetime {
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(1_700_000_000);
    Lifetime {
        not_before: now.saturating_sub(3600),
        not_after: now + 30 * 86_400,
    }
}

fn default_config() -> GroupConfig {
    GroupConfig {
        max_past_epochs: 16,
        allow_new_member_proposals: true,
        ..GroupConfig::default()
    }
}

fn decode_suite(id: u32) -> Result<CipherSuite, Status> {
    let id16 = u16::try_from(id).map_err(|_| Status::invalid_argument("invalid cipher_suite"))?;
    CipherSuite::from_u16(id16)
        .map_err(|_| Status::invalid_argument(format!("unsupported cipher_suite {id:#x}")))
}

fn decode_ratchet_tree(bytes: &[u8]) -> Result<Option<RatchetTree>, Status> {
    if bytes.is_empty() {
        return Ok(None);
    }
    RatchetTree::decode_wire(bytes)
        .map(Some)
        .map_err(|e| map_err("decode ratchet_tree", e))
}

fn decode_group_info(bytes: &[u8]) -> Result<GroupInfo, Status> {
    match MlsMessage::from_bytes(bytes) {
        Ok(MlsMessage {
            body: MlsMessageBody::GroupInfo(gi),
            ..
        }) => Ok(*gi),
        _ => GroupInfo::from_bytes(bytes).map_err(|e| map_err("decode GroupInfo", e)),
    }
}

fn decode_key_package(bytes: &[u8]) -> Result<KeyPackage, Status> {
    match MlsMessage::from_bytes(bytes) {
        Ok(MlsMessage {
            body: MlsMessageBody::KeyPackage(kp),
            ..
        }) => Ok(*kp),
        _ => KeyPackage::from_bytes(bytes).map_err(|e| map_err("decode KeyPackage", e)),
    }
}

fn convert_extensions(exts: &[pb::Extension]) -> Result<Vec<Extension>, Status> {
    exts.iter()
        .map(|e| {
            let ext_type = u16::try_from(e.extension_type)
                .map_err(|_| Status::invalid_argument("invalid extension_type"))?;
            Ok(Extension {
                extension_type: ext_type,
                extension_data: e.extension_data.clone(),
            })
        })
        .collect()
}

fn find_member_leaf(tree: &RatchetTree, identity: &[u8]) -> Result<u32, Status> {
    let target = Credential::Basic(identity.to_vec());
    for l in 0..tree.n_leaves() {
        if let Some(leaf) = tree.leaf(l)
            && leaf.credential == target
        {
            return Ok(l);
        }
    }
    Err(Status::not_found(format!(
        "member {:?} not found in tree",
        String::from_utf8_lossy(identity)
    )))
}

fn proposal_from_description(
    suite: CipherSuite,
    group_id: &[u8],
    tree: &RatchetTree,
    desc: &ProposalDescription,
    rng: &mut OsXorShiftRng,
) -> Result<Proposal, Status> {
    let pt = std::str::from_utf8(&desc.proposal_type)
        .map_err(|_| Status::invalid_argument("non-utf8 proposal_type"))?;
    match pt {
        "add" => {
            let kp = decode_key_package(&desc.key_package)?;
            Ok(Proposal::Add(Box::new(kp)))
        }
        "remove" => {
            let leaf = find_member_leaf(tree, &desc.removed_id)?;
            Ok(Proposal::Remove(leaf))
        }
        "externalPSK" => {
            let mut nonce = vec![0u8; suite.hash_len()];
            rng.fill_bytes(&mut nonce);
            Ok(Proposal::PreSharedKey(PreSharedKeyId {
                psk: Psk::External(desc.psk_id.clone()),
                psk_nonce: nonce,
            }))
        }
        "resumptionPSK" => {
            let mut nonce = vec![0u8; suite.hash_len()];
            rng.fill_bytes(&mut nonce);
            Ok(Proposal::PreSharedKey(PreSharedKeyId {
                psk: Psk::Resumption {
                    usage: ResumptionPskUsage::Application,
                    psk_group_id: group_id.to_vec(),
                    psk_epoch: desc.epoch_id,
                },
                psk_nonce: nonce,
            }))
        }
        "groupContextExtensions" => {
            let exts = convert_extensions(&desc.extensions)?;
            Ok(Proposal::GroupContextExtensions(exts))
        }
        "reinit" => {
            let cs = decode_suite(desc.cipher_suite)?;
            let exts = convert_extensions(&desc.extensions)?;
            Ok(Proposal::ReInit(ReInitProposal {
                group_id: desc.group_id.clone(),
                version: ProtocolVersion::Mls10,
                cipher_suite: cs,
                extensions: exts,
            }))
        }
        other => Err(Status::invalid_argument(format!(
            "unsupported proposal_type: {other}"
        ))),
    }
}

struct StateEntry<P: CryptoProvider> {
    group: Group<P>,
    encrypt_handshake: bool,
    identity: Vec<u8>,
    sig_seed: [u8; 32],
    external_psks: HashMap<Vec<u8>, Vec<u8>>,
    resumption_psks: HashMap<(Vec<u8>, u64), SecretBytes>,
    pending_commit: Option<StagedCommit<P>>,
    pending_commit_wire: Option<Vec<u8>>,
}

fn lookup_psk(
    external_psks: &HashMap<Vec<u8>, Vec<u8>>,
    resumption_psks: &HashMap<(Vec<u8>, u64), SecretBytes>,
    pid: &PreSharedKeyId,
) -> Option<SecretBytes> {
    match &pid.psk {
        Psk::External(id) => external_psks.get(id).map(|v| SecretBytes::from_slice(v)),
        Psk::Resumption {
            psk_group_id,
            psk_epoch,
            ..
        } => resumption_psks
            .get(&(psk_group_id.clone(), *psk_epoch))
            .cloned(),
    }
}

impl<P: CryptoProvider> StateEntry<P> {
    fn record_current_resumption_psk(&mut self) {
        if let Ok(rpsk) = self.group.resumption_psk() {
            self.resumption_psks
                .insert((self.group.group_id().to_vec(), self.group.epoch()), rpsk);
        }
    }
}

struct JoinEntry {
    kp: KeyPackage,
    sec: KeyPackageSecrets,
    identity: Vec<u8>,
    sig_seed: [u8; 32],
    external_psks: HashMap<Vec<u8>, Vec<u8>>,
}

struct ReInitEntry<P: CryptoProvider> {
    predecessor: Group<P>,
    kp: KeyPackage,
    sec: KeyPackageSecrets,
    encrypt_handshake: bool,
    identity: Vec<u8>,
    sig_seed: [u8; 32],
}

struct SignerEntry {
    suite: CipherSuite,
    sig_seed: [u8; 32],
}

struct ServiceInner<P: CryptoProvider> {
    next_id: u32,
    rng: OsXorShiftRng,
    states: HashMap<u32, StateEntry<P>>,
    joins: HashMap<u32, JoinEntry>,
    reinits: HashMap<u32, ReInitEntry<P>>,
    signers: HashMap<u32, SignerEntry>,
}

impl<P: CryptoProvider> ServiceInner<P> {
    fn new() -> Self {
        Self {
            next_id: 1,
            rng: OsXorShiftRng::from_time(),
            states: HashMap::new(),
            joins: HashMap::new(),
            reinits: HashMap::new(),
            signers: HashMap::new(),
        }
    }

    fn alloc_id(&mut self) -> u32 {
        let id = self.next_id;
        self.next_id = self.next_id.wrapping_add(1).max(1);
        id
    }

    fn new_sig_seed(&mut self) -> [u8; 32] {
        let mut s = [0u8; 32];
        self.rng.fill_bytes(&mut s);
        s
    }

    fn create_kp(
        &mut self,
        suite: CipherSuite,
        identity: Vec<u8>,
    ) -> Result<(KeyPackage, KeyPackageSecrets, [u8; 32]), Status> {
        let sig_seed = self.new_sig_seed();
        let (kp, sec) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(identity),
            &sig_seed,
            default_caps(),
            default_lifetime(),
            vec![],
            vec![],
            &mut self.rng,
        )
        .map_err(|e| map_err("create_key_package", e))?;
        Ok((kp, sec, sig_seed))
    }

    fn ingest_proposals(
        entry: &mut StateEntry<P>,
        raw_proposals: &[Vec<u8>],
    ) -> Result<(), Status> {
        for raw in raw_proposals {
            if raw.is_empty() {
                continue;
            }
            // If this proposal is already queued (e.g. we created it locally), skip duplicate.
            let psk_ext = entry.external_psks.clone();
            let psk_res = entry.resumption_psks.clone();
            let lookup = |pid: &PreSharedKeyId| lookup_psk(&psk_ext, &psk_res, pid);
            match entry.group.process_message(raw, None, &lookup) {
                Ok(ProcessedMessage::Proposal { .. }) => {}
                Ok(_) => return Err(Status::invalid_argument("expected proposal message")),
                Err(rmls::Error::OwnRatchetSkippedSlotForbidden)
                | Err(rmls::Error::GenerationAlreadyConsumed)
                | Err(rmls::Error::DuplicateProposal) => {
                    // Proposal was already queued locally (e.g. when this member created it).
                }
                Err(e) => {
                    return Err(map_err("process proposal", e));
                }
            }
        }
        Ok(())
    }

    fn do_commit(&mut self, req: CommitRequest) -> Result<CommitResponse, Status> {
        let mut rng = OsXorShiftRng(self.rng.next_u64());
        let entry = self
            .states
            .get_mut(&req.state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;

        Self::ingest_proposals(entry, &req.by_reference)?;

        let suite = entry.group.suite();
        let group_id = entry.group.group_id().to_vec();
        let mut inline = Vec::with_capacity(req.by_value.len());
        for desc in &req.by_value {
            inline.push(proposal_from_description(
                suite,
                &group_id,
                entry.group.tree(),
                desc,
                &mut rng,
            )?);
        }

        let psk_ext = entry.external_psks.clone();
        let psk_res = entry.resumption_psks.clone();
        let lookup = |pid: &PreSharedKeyId| lookup_psk(&psk_ext, &psk_res, pid);

        let opts = CommitOptions {
            app_processor: None,
            omit_welcome_ratchet_tree: req.external_tree,
            force_path: req.force_path,
        };
        let staged = entry
            .group
            .create_commit_with_options(
                inline,
                true,
                vec![],
                entry.encrypt_handshake,
                None,
                opts,
                &lookup,
                &mut rng,
            )
            .map_err(|e| map_err("create_commit", e))?;

        let commit_wire = staged
            .commit_message
            .clone()
            .ok_or_else(|| Status::internal("missing commit_message"))?;
        let welcome_wire = staged.welcome.clone().unwrap_or_default();
        let ratchet_tree = if req.external_tree {
            staged
                .export_ratchet_tree()
                .map_err(|e| map_err("export_ratchet_tree", e))?
                .unwrap_or_default()
        } else {
            Vec::new()
        };

        entry.pending_commit = Some(staged);
        entry.pending_commit_wire = Some(commit_wire.clone());

        Ok(CommitResponse {
            commit: commit_wire,
            welcome: welcome_wire,
            ratchet_tree,
        })
    }

    fn finish_commit_into_state(
        &mut self,
        base_id: u32,
        next_group: Group<P>,
    ) -> Result<(u32, Vec<u8>), Status> {
        let base = self
            .states
            .get(&base_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;
        let epoch_auth = if next_group.is_evicted() {
            Vec::new()
        } else {
            next_group
                .epoch_authenticator()
                .map_err(|e| map_err("epoch_authenticator", e))?
                .to_vec()
        };
        let mut next_entry = StateEntry {
            group: next_group,
            encrypt_handshake: base.encrypt_handshake,
            identity: base.identity.clone(),
            sig_seed: base.sig_seed,
            external_psks: base.external_psks.clone(),
            resumption_psks: base.resumption_psks.clone(),
            pending_commit: None,
            pending_commit_wire: None,
        };
        next_entry.record_current_resumption_psk();
        let next_id = self.alloc_id();
        self.states.insert(next_id, next_entry);
        Ok((next_id, epoch_auth))
    }

    #[allow(clippy::too_many_arguments)]
    fn create_resumption_subgroup(
        predecessor: &Group<P>,
        usage: ResumptionPskUsage,
        new_group_id: Vec<u8>,
        new_suite: CipherSuite,
        new_extensions: Vec<Extension>,
        identity: &[u8],
        sig_seed: &[u8; 32],
        kps: Vec<KeyPackage>,
        force_path: bool,
        external_tree: bool,
        rng: &mut OsXorShiftRng,
    ) -> Result<(Group<P>, Vec<u8>, Vec<u8>), Status> {
        let mut new_group = Group::<P>::create(
            new_suite,
            new_group_id,
            Credential::Basic(identity.to_vec()),
            sig_seed,
            default_caps(),
            default_lifetime(),
            vec![],
            new_extensions,
            default_config(),
            rng,
        )
        .map_err(|e| map_err("resumption Group::create", e))?;

        let mut psk_nonce = vec![0u8; new_suite.hash_len()];
        rng.fill_bytes(&mut psk_nonce);
        let psk_id = PreSharedKeyId {
            psk: Psk::Resumption {
                usage,
                psk_group_id: predecessor.group_id().to_vec(),
                psk_epoch: predecessor.epoch(),
            },
            psk_nonce,
        };
        let rpsk = predecessor
            .resumption_psk()
            .map_err(|e| map_err("predecessor resumption_psk", e))?;
        let mut proposals: Vec<Proposal> = kps
            .into_iter()
            .map(|kp| Proposal::Add(Box::new(kp)))
            .collect();
        proposals.push(Proposal::PreSharedKey(psk_id.clone()));

        let opts = CommitOptions {
            app_processor: None,
            omit_welcome_ratchet_tree: external_tree,
            force_path,
        };
        let mut staged = new_group
            .create_commit_with_options(
                proposals,
                false,
                vec![],
                false,
                None,
                opts,
                &|id| if id == &psk_id { Some(rpsk.clone()) } else { None },
                rng,
            )
            .map_err(|e| map_err("resumption create_commit", e))?;
        let welcome = staged
            .welcome
            .take()
            .ok_or_else(|| Status::internal("missing resumption welcome"))?;
        let ratchet_tree = if external_tree {
            staged
                .export_ratchet_tree()
                .map_err(|e| map_err("export_ratchet_tree", e))?
                .unwrap_or_default()
        } else {
            Vec::new()
        };
        new_group
            .merge_staged_commit(staged)
            .map_err(|e| map_err("resumption merge_staged_commit", e))?;
        Ok((new_group, welcome, ratchet_tree))
    }

    fn make_reinit_entry(
        &mut self,
        predecessor: Group<P>,
        encrypt_handshake: bool,
        identity: Vec<u8>,
    ) -> Result<HandleReInitCommitResponse, Status> {
        let epoch_auth = predecessor
            .epoch_authenticator()
            .map_err(|e| map_err("reinit epoch_authenticator", e))?
            .to_vec();
        let reinit = predecessor
            .suspended_reinit()
            .ok_or_else(|| Status::failed_precondition("group not suspended by ReInit"))?;
        let new_suite = reinit.cipher_suite;
        let (kp, sec, sig_seed) = self.create_kp(new_suite, identity.clone())?;
        let kp_wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::KeyPackage(Box::new(kp.clone())),
        }
        .to_bytes()
        .map_err(|e| map_err("encode reinit kp", e))?;
        let reinit_id = self.alloc_id();
        self.reinits.insert(
            reinit_id,
            ReInitEntry {
                predecessor,
                kp,
                sec,
                encrypt_handshake,
                identity,
                sig_seed,
            },
        );
        Ok(HandleReInitCommitResponse {
            reinit_id,
            key_package: kp_wire,
            epoch_authenticator: epoch_auth,
        })
    }
}

struct RmlsGrpcService<P: CryptoProvider> {
    name: &'static str,
    inner: Mutex<ServiceInner<P>>,
}

impl<P: CryptoProvider> RmlsGrpcService<P> {
    fn new(name: &'static str) -> Self {
        Self {
            name,
            inner: Mutex::new(ServiceInner::new()),
        }
    }
}

#[tonic::async_trait]
impl<P: CryptoProvider + Send + Sync + 'static> MlsClient for RmlsGrpcService<P> {
    async fn name(&self, _req: Request<NameRequest>) -> Result<Response<NameResponse>, Status> {
        Ok(Response::new(NameResponse {
            name: self.name.to_string(),
        }))
    }

    async fn supported_ciphersuites(
        &self,
        _req: Request<SupportedCiphersuitesRequest>,
    ) -> Result<Response<SupportedCiphersuitesResponse>, Status> {
        Ok(Response::new(SupportedCiphersuitesResponse {
            ciphersuites: vec![0x0001, 0x0003, 0x0010, 0x0020],
        }))
    }

    async fn create_group(
        &self,
        req: Request<CreateGroupRequest>,
    ) -> Result<Response<CreateGroupResponse>, Status> {
        let req = req.into_inner();
        let suite = decode_suite(req.cipher_suite)?;
        let mut inner = self.inner.lock().unwrap();
        let sig_seed = inner.new_sig_seed();
        let group = Group::<P>::create(
            suite,
            req.group_id,
            Credential::Basic(req.identity.clone()),
            &sig_seed,
            default_caps(),
            default_lifetime(),
            vec![],
            vec![],
            default_config(),
            &mut inner.rng,
        )
        .map_err(|e| map_err("Group::create", e))?;
        let mut entry = StateEntry {
            group,
            encrypt_handshake: req.encrypt_handshake,
            identity: req.identity,
            sig_seed,
            external_psks: HashMap::new(),
            resumption_psks: HashMap::new(),
            pending_commit: None,
            pending_commit_wire: None,
        };
        entry.record_current_resumption_psk();
        let state_id = inner.alloc_id();
        inner.states.insert(state_id, entry);
        Ok(Response::new(CreateGroupResponse { state_id }))
    }

    async fn create_key_package(
        &self,
        req: Request<CreateKeyPackageRequest>,
    ) -> Result<Response<CreateKeyPackageResponse>, Status> {
        let req = req.into_inner();
        let suite = decode_suite(req.cipher_suite)?;
        let mut inner = self.inner.lock().unwrap();
        let (kp, sec, sig_seed) = inner.create_kp(suite, req.identity.clone())?;
        let kp_wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::KeyPackage(Box::new(kp.clone())),
        }
        .to_bytes()
        .map_err(|e| map_err("encode kp", e))?;
        let init_priv = sec.init_sk.as_slice().to_vec();
        let encryption_priv = sec.leaf_sk.as_slice().to_vec();
        let signature_priv = sig_seed.to_vec();
        let transaction_id = inner.alloc_id();
        inner.joins.insert(
            transaction_id,
            JoinEntry {
                kp,
                sec,
                identity: req.identity,
                sig_seed,
                external_psks: HashMap::new(),
            },
        );
        Ok(Response::new(CreateKeyPackageResponse {
            transaction_id,
            key_package: kp_wire,
            init_priv,
            encryption_priv,
            signature_priv,
        }))
    }

    async fn join_group(
        &self,
        req: Request<JoinGroupRequest>,
    ) -> Result<Response<JoinGroupResponse>, Status> {
        let req = req.into_inner();
        let ext_tree = decode_ratchet_tree(&req.ratchet_tree)?;
        let mut inner = self.inner.lock().unwrap();
        let join = inner
            .joins
            .remove(&req.transaction_id)
            .ok_or_else(|| Status::not_found("unknown transaction_id"))?;
        let lookup = |pid: &PreSharedKeyId| match &pid.psk {
            Psk::External(id) => join
                .external_psks
                .get(id)
                .map(|v| SecretBytes::from_slice(v)),
            _ => None,
        };
        let group = Group::<P>::join_from_welcome(
            &req.welcome,
            &join.kp,
            &join.sec,
            ext_tree,
            default_config(),
            &lookup,
        )
        .map_err(|e| map_err("join_from_welcome", e))?;
        let epoch_authenticator = group
            .epoch_authenticator()
            .map_err(|e| map_err("epoch_authenticator", e))?
            .to_vec();
        let mut entry = StateEntry {
            group,
            encrypt_handshake: req.encrypt_handshake,
            identity: if req.identity.is_empty() {
                join.identity
            } else {
                req.identity
            },
            sig_seed: join.sig_seed,
            external_psks: join.external_psks,
            resumption_psks: HashMap::new(),
            pending_commit: None,
            pending_commit_wire: None,
        };
        entry.record_current_resumption_psk();
        let state_id = inner.alloc_id();
        inner.states.insert(state_id, entry);
        Ok(Response::new(JoinGroupResponse {
            state_id,
            epoch_authenticator,
        }))
    }

    async fn external_join(
        &self,
        req: Request<ExternalJoinRequest>,
    ) -> Result<Response<ExternalJoinResponse>, Status> {
        let req = req.into_inner();
        let ext_tree = decode_ratchet_tree(&req.ratchet_tree)?;
        let gi = decode_group_info(&req.group_info)?;
        let suite = gi.group_context.cipher_suite;

        let mut inner = self.inner.lock().unwrap();
        let sig_seed = inner.new_sig_seed();

        let mut extra_proposals = Vec::new();
        if req.remove_prior {
            let tree = if let Some(ref t) = ext_tree {
                t.clone()
            } else {
                let raw = gi
                    .extensions
                    .iter()
                    .find(|e| e.extension_type == Extension::RATCHET_TREE)
                    .ok_or_else(|| Status::invalid_argument("missing ratchet_tree"))?;
                RatchetTree::decode_wire(&raw.extension_data)
                    .map_err(|e| map_err("decode tree", e))?
            };
            let prior_leaf = find_member_leaf(&tree, &req.identity)?;
            extra_proposals.push(Proposal::Remove(prior_leaf));
        }

        let mut ext_psks: HashMap<Vec<u8>, Vec<u8>> = HashMap::new();
        for p in &req.psks {
            ext_psks.insert(p.psk_id.clone(), p.psk_secret.clone());
            let mut nonce = vec![0u8; suite.hash_len()];
            inner.rng.fill_bytes(&mut nonce);
            extra_proposals.push(Proposal::PreSharedKey(PreSharedKeyId {
                psk: Psk::External(p.psk_id.clone()),
                psk_nonce: nonce,
            }));
        }

        let lookup = |pid: &PreSharedKeyId| match &pid.psk {
            Psk::External(id) => ext_psks.get(id).map(|v| SecretBytes::from_slice(v)),
            _ => None,
        };
        let (group, commit) = Group::<P>::join_by_external_commit(
            &req.group_info,
            ext_tree,
            Credential::Basic(req.identity.clone()),
            &sig_seed,
            default_caps(),
            vec![],
            extra_proposals,
            vec![],
            default_config(),
            &lookup,
            &mut inner.rng,
        )
        .map_err(|e| map_err("join_by_external_commit", e))?;

        let epoch_authenticator = group
            .epoch_authenticator()
            .map_err(|e| map_err("epoch_authenticator", e))?
            .to_vec();
        let mut entry = StateEntry {
            group,
            encrypt_handshake: req.encrypt_handshake,
            identity: req.identity,
            sig_seed,
            external_psks: ext_psks,
            resumption_psks: HashMap::new(),
            pending_commit: None,
            pending_commit_wire: None,
        };
        entry.record_current_resumption_psk();
        let state_id = inner.alloc_id();
        inner.states.insert(state_id, entry);
        Ok(Response::new(ExternalJoinResponse {
            state_id,
            commit,
            epoch_authenticator,
        }))
    }

    async fn group_info(
        &self,
        req: Request<GroupInfoRequest>,
    ) -> Result<Response<GroupInfoResponse>, Status> {
        let req = req.into_inner();
        let mut inner = self.inner.lock().unwrap();
        let mut rng = OsXorShiftRng(inner.rng.next_u64());
        let entry = inner
            .states
            .get(&req.state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;
        let group_info = entry
            .group
            .export_group_info(!req.external_tree, true, &mut rng)
            .map_err(|e| map_err("export_group_info", e))?;
        let ratchet_tree = if req.external_tree {
            entry
                .group
                .export_ratchet_tree()
                .map_err(|e| map_err("export_ratchet_tree", e))?
        } else {
            Vec::new()
        };
        Ok(Response::new(GroupInfoResponse {
            group_info,
            ratchet_tree,
        }))
    }

    async fn state_auth(
        &self,
        req: Request<StateAuthRequest>,
    ) -> Result<Response<StateAuthResponse>, Status> {
        let inner = self.inner.lock().unwrap();
        let entry = inner
            .states
            .get(&req.into_inner().state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;
        let auth = entry
            .group
            .epoch_authenticator()
            .map_err(|e| map_err("epoch_authenticator", e))?
            .to_vec();
        Ok(Response::new(StateAuthResponse {
            state_auth_secret: auth,
        }))
    }

    async fn export(
        &self,
        req: Request<ExportRequest>,
    ) -> Result<Response<ExportResponse>, Status> {
        let req = req.into_inner();
        let inner = self.inner.lock().unwrap();
        let entry = inner
            .states
            .get(&req.state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;
        let secret = entry
            .group
            .export_secret(req.label.as_bytes(), &req.context, req.key_length as usize)
            .map_err(|e| map_err("export_secret", e))?;
        Ok(Response::new(ExportResponse {
            exported_secret: secret.as_slice().to_vec(),
        }))
    }

    async fn protect(
        &self,
        req: Request<ProtectRequest>,
    ) -> Result<Response<ProtectResponse>, Status> {
        let req = req.into_inner();
        let mut inner = self.inner.lock().unwrap();
        let mut rng = OsXorShiftRng(inner.rng.next_u64());
        let entry = inner
            .states
            .get_mut(&req.state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;
        let ciphertext = entry
            .group
            .create_application_message(&req.plaintext, req.authenticated_data, &mut rng)
            .map_err(|e| map_err("create_application_message", e))?;
        Ok(Response::new(ProtectResponse { ciphertext }))
    }

    async fn unprotect(
        &self,
        req: Request<UnprotectRequest>,
    ) -> Result<Response<UnprotectResponse>, Status> {
        let req = req.into_inner();
        let mut inner = self.inner.lock().unwrap();
        let entry = inner
            .states
            .get_mut(&req.state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;
        let processed = entry
            .group
            .process_message(&req.ciphertext, None, &|_| None)
            .map_err(|e| map_err("unprotect", e))?;
        match processed {
            ProcessedMessage::Application {
                authenticated_data,
                plaintext,
                ..
            } => Ok(Response::new(UnprotectResponse {
                authenticated_data,
                plaintext,
            })),
            _ => Err(Status::invalid_argument("not an application message")),
        }
    }

    async fn store_psk(
        &self,
        req: Request<StorePskRequest>,
    ) -> Result<Response<StorePskResponse>, Status> {
        let req = req.into_inner();
        let mut inner = self.inner.lock().unwrap();
        let id = req.state_or_transaction_id;
        let mut found = false;
        if let Some(st) = inner.states.get_mut(&id) {
            st.external_psks
                .insert(req.psk_id.clone(), req.psk_secret.clone());
            found = true;
        }
        if let Some(j) = inner.joins.get_mut(&id) {
            j.external_psks.insert(req.psk_id, req.psk_secret);
            found = true;
        }
        if !found {
            return Err(Status::not_found("unknown state_or_transaction_id"));
        }
        Ok(Response::new(StorePskResponse {}))
    }

    async fn add_proposal(
        &self,
        req: Request<AddProposalRequest>,
    ) -> Result<Response<ProposalResponse>, Status> {
        let req = req.into_inner();
        let kp = decode_key_package(&req.key_package)?;
        let mut inner = self.inner.lock().unwrap();
        let mut rng = OsXorShiftRng(inner.rng.next_u64());
        let entry = inner
            .states
            .get_mut(&req.state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;
        let (proposal, _) = entry
            .group
            .send_proposal(
                Proposal::Add(Box::new(kp)),
                vec![],
                entry.encrypt_handshake,
                &mut rng,
            )
            .map_err(|e| map_err("add_proposal", e))?;
        Ok(Response::new(ProposalResponse { proposal }))
    }

    async fn update_proposal(
        &self,
        req: Request<UpdateProposalRequest>,
    ) -> Result<Response<ProposalResponse>, Status> {
        let req = req.into_inner();
        let mut inner = self.inner.lock().unwrap();
        let mut rng = OsXorShiftRng(inner.rng.next_u64());
        let entry = inner
            .states
            .get_mut(&req.state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;
        let (proposal, _) = entry
            .group
            .propose_update(None, None, None, vec![], entry.encrypt_handshake, &mut rng)
            .map_err(|e| map_err("update_proposal", e))?;
        Ok(Response::new(ProposalResponse { proposal }))
    }

    async fn remove_proposal(
        &self,
        req: Request<RemoveProposalRequest>,
    ) -> Result<Response<ProposalResponse>, Status> {
        let req = req.into_inner();
        let mut inner = self.inner.lock().unwrap();
        let mut rng = OsXorShiftRng(inner.rng.next_u64());
        let entry = inner
            .states
            .get_mut(&req.state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;
        let leaf = find_member_leaf(entry.group.tree(), &req.removed_id)?;
        let (proposal, _) = entry
            .group
            .send_proposal(
                Proposal::Remove(leaf),
                vec![],
                entry.encrypt_handshake,
                &mut rng,
            )
            .map_err(|e| map_err("remove_proposal", e))?;
        Ok(Response::new(ProposalResponse { proposal }))
    }

    async fn external_psk_proposal(
        &self,
        req: Request<ExternalPskProposalRequest>,
    ) -> Result<Response<ProposalResponse>, Status> {
        let req = req.into_inner();
        let mut inner = self.inner.lock().unwrap();
        let mut rng = OsXorShiftRng(inner.rng.next_u64());
        let entry = inner
            .states
            .get_mut(&req.state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;
        let mut nonce = vec![0u8; entry.group.suite().hash_len()];
        rng.fill_bytes(&mut nonce);
        let (proposal, _) = entry
            .group
            .send_proposal(
                Proposal::PreSharedKey(PreSharedKeyId {
                    psk: Psk::External(req.psk_id),
                    psk_nonce: nonce,
                }),
                vec![],
                entry.encrypt_handshake,
                &mut rng,
            )
            .map_err(|e| map_err("external_psk_proposal", e))?;
        Ok(Response::new(ProposalResponse { proposal }))
    }

    async fn resumption_psk_proposal(
        &self,
        req: Request<ResumptionPskProposalRequest>,
    ) -> Result<Response<ProposalResponse>, Status> {
        let req = req.into_inner();
        let mut inner = self.inner.lock().unwrap();
        let mut rng = OsXorShiftRng(inner.rng.next_u64());
        let entry = inner
            .states
            .get_mut(&req.state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;
        let mut nonce = vec![0u8; entry.group.suite().hash_len()];
        rng.fill_bytes(&mut nonce);
        let gid = entry.group.group_id().to_vec();
        let (proposal, _) = entry
            .group
            .send_proposal(
                Proposal::PreSharedKey(PreSharedKeyId {
                    psk: Psk::Resumption {
                        usage: ResumptionPskUsage::Application,
                        psk_group_id: gid,
                        psk_epoch: req.epoch_id,
                    },
                    psk_nonce: nonce,
                }),
                vec![],
                entry.encrypt_handshake,
                &mut rng,
            )
            .map_err(|e| map_err("resumption_psk_proposal", e))?;
        Ok(Response::new(ProposalResponse { proposal }))
    }

    async fn group_context_extensions_proposal(
        &self,
        req: Request<GroupContextExtensionsProposalRequest>,
    ) -> Result<Response<ProposalResponse>, Status> {
        let req = req.into_inner();
        let exts = convert_extensions(&req.extensions)?;
        let mut inner = self.inner.lock().unwrap();
        let mut rng = OsXorShiftRng(inner.rng.next_u64());
        let entry = inner
            .states
            .get_mut(&req.state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;
        let (proposal, _) = entry
            .group
            .send_proposal(
                Proposal::GroupContextExtensions(exts),
                vec![],
                entry.encrypt_handshake,
                &mut rng,
            )
            .map_err(|e| map_err("gce_proposal", e))?;
        Ok(Response::new(ProposalResponse { proposal }))
    }

    async fn commit(
        &self,
        req: Request<CommitRequest>,
    ) -> Result<Response<CommitResponse>, Status> {
        let mut inner = self.inner.lock().unwrap();
        Ok(Response::new(inner.do_commit(req.into_inner())?))
    }

    async fn handle_commit(
        &self,
        req: Request<HandleCommitRequest>,
    ) -> Result<Response<HandleCommitResponse>, Status> {
        let req = req.into_inner();
        let mut inner = self.inner.lock().unwrap();
        let entry = inner
            .states
            .get_mut(&req.state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;

        // If this is our own pending commit, merge it directly.
        if entry.pending_commit_wire.as_deref() == Some(req.commit.as_slice())
            && let Some(staged) = entry.pending_commit.take()
        {
            entry.pending_commit_wire = None;
            let mut next_group = entry.group.clone();
            next_group
                .merge_staged_commit(staged)
                .map_err(|e| map_err("merge own commit", e))?;
            let (state_id, epoch_authenticator) =
                inner.finish_commit_into_state(req.state_id, next_group)?;
            return Ok(Response::new(HandleCommitResponse {
                state_id,
                epoch_authenticator,
            }));
        }

        // Work on a cloned group so old state_id stays valid for cross-epoch Unprotect.
        let mut next_entry = StateEntry {
            group: entry.group.clone(),
            encrypt_handshake: entry.encrypt_handshake,
            identity: entry.identity.clone(),
            sig_seed: entry.sig_seed,
            external_psks: entry.external_psks.clone(),
            resumption_psks: entry.resumption_psks.clone(),
            pending_commit: None,
            pending_commit_wire: None,
        };
        ServiceInner::<P>::ingest_proposals(&mut next_entry, &req.proposal)?;
        let ext_psks = next_entry.external_psks.clone();
        let res_psks = next_entry.resumption_psks.clone();
        let lookup = |pid: &PreSharedKeyId| lookup_psk(&ext_psks, &res_psks, pid);
        let processed = next_entry
            .group
            .process_message(&req.commit, None, &lookup)
            .map_err(|e| map_err("handle_commit process_message", e))?;
        let ProcessedMessage::StagedCommit(staged) = processed else {
            return Err(Status::invalid_argument("expected Commit message"));
        };
        next_entry
            .group
            .merge_staged_commit(*staged)
            .map_err(|e| map_err("handle_commit merge", e))?;
        let (state_id, epoch_authenticator) =
            inner.finish_commit_into_state(req.state_id, next_entry.group)?;
        Ok(Response::new(HandleCommitResponse {
            state_id,
            epoch_authenticator,
        }))
    }

    async fn handle_pending_commit(
        &self,
        req: Request<HandlePendingCommitRequest>,
    ) -> Result<Response<HandleCommitResponse>, Status> {
        let state_id = req.into_inner().state_id;
        let mut inner = self.inner.lock().unwrap();
        let entry = inner
            .states
            .get_mut(&state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;
        let staged = entry
            .pending_commit
            .take()
            .ok_or_else(|| Status::failed_precondition("no pending commit"))?;
        entry.pending_commit_wire = None;
        let mut next_group = entry.group.clone();
        next_group
            .merge_staged_commit(staged)
            .map_err(|e| map_err("merge_staged_commit", e))?;
        let (next_id, epoch_authenticator) =
            inner.finish_commit_into_state(state_id, next_group)?;
        Ok(Response::new(HandleCommitResponse {
            state_id: next_id,
            epoch_authenticator,
        }))
    }

    async fn re_init_proposal(
        &self,
        req: Request<ReInitProposalRequest>,
    ) -> Result<Response<ProposalResponse>, Status> {
        let req = req.into_inner();
        let new_suite = decode_suite(req.cipher_suite)?;
        let exts = convert_extensions(&req.extensions)?;
        let mut inner = self.inner.lock().unwrap();
        let mut rng = OsXorShiftRng(inner.rng.next_u64());
        let entry = inner
            .states
            .get_mut(&req.state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;
        let (proposal, _) = entry
            .group
            .send_proposal(
                Proposal::ReInit(ReInitProposal {
                    group_id: req.group_id,
                    version: ProtocolVersion::Mls10,
                    cipher_suite: new_suite,
                    extensions: exts,
                }),
                vec![],
                entry.encrypt_handshake,
                &mut rng,
            )
            .map_err(|e| map_err("reinit_proposal", e))?;
        Ok(Response::new(ProposalResponse { proposal }))
    }

    async fn re_init_commit(
        &self,
        req: Request<CommitRequest>,
    ) -> Result<Response<CommitResponse>, Status> {
        let mut inner = self.inner.lock().unwrap();
        Ok(Response::new(inner.do_commit(req.into_inner())?))
    }

    async fn handle_pending_re_init_commit(
        &self,
        req: Request<HandlePendingCommitRequest>,
    ) -> Result<Response<HandleReInitCommitResponse>, Status> {
        let state_id = req.into_inner().state_id;
        let mut inner = self.inner.lock().unwrap();
        let entry = inner
            .states
            .get_mut(&state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;
        let staged = entry
            .pending_commit
            .take()
            .ok_or_else(|| Status::failed_precondition("no pending reinit commit"))?;
        entry.pending_commit_wire = None;
        let encrypt_handshake = entry.encrypt_handshake;
        let identity = entry.identity.clone();
        let mut next_group = entry.group.clone();
        next_group
            .merge_staged_commit(staged)
            .map_err(|e| map_err("merge reinit commit", e))?;
        Ok(Response::new(inner.make_reinit_entry(
            next_group,
            encrypt_handshake,
            identity,
        )?))
    }

    async fn handle_re_init_commit(
        &self,
        req: Request<HandleCommitRequest>,
    ) -> Result<Response<HandleReInitCommitResponse>, Status> {
        let req = req.into_inner();
        let mut inner = self.inner.lock().unwrap();
        let entry = inner
            .states
            .get(&req.state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;
        let encrypt_handshake = entry.encrypt_handshake;
        let identity = entry.identity.clone();
        let mut next_entry = StateEntry {
            group: entry.group.clone(),
            encrypt_handshake,
            identity: identity.clone(),
            sig_seed: entry.sig_seed,
            external_psks: entry.external_psks.clone(),
            resumption_psks: entry.resumption_psks.clone(),
            pending_commit: None,
            pending_commit_wire: None,
        };
        ServiceInner::<P>::ingest_proposals(&mut next_entry, &req.proposal)?;
        let ext_psks = next_entry.external_psks.clone();
        let res_psks = next_entry.resumption_psks.clone();
        let lookup = |pid: &PreSharedKeyId| lookup_psk(&ext_psks, &res_psks, pid);
        let processed = next_entry
            .group
            .process_message(&req.commit, None, &lookup)
            .map_err(|e| map_err("handle_reinit_commit", e))?;
        let ProcessedMessage::StagedCommit(staged) = processed else {
            return Err(Status::invalid_argument("expected Commit"));
        };
        next_entry
            .group
            .merge_staged_commit(*staged)
            .map_err(|e| map_err("merge reinit commit", e))?;
        Ok(Response::new(inner.make_reinit_entry(
            next_entry.group,
            encrypt_handshake,
            identity,
        )?))
    }

    async fn re_init_welcome(
        &self,
        req: Request<ReInitWelcomeRequest>,
    ) -> Result<Response<CreateSubgroupResponse>, Status> {
        let req = req.into_inner();
        let kps: Vec<KeyPackage> = req
            .key_package
            .iter()
            .map(|b| decode_key_package(b))
            .collect::<Result<_, _>>()?;
        let mut inner = self.inner.lock().unwrap();
        let ri = inner
            .reinits
            .remove(&req.reinit_id)
            .ok_or_else(|| Status::not_found("unknown reinit_id"))?;
        let reinit = ri
            .predecessor
            .suspended_reinit()
            .ok_or_else(|| Status::failed_precondition("not suspended"))?
            .clone();
        let (new_group, welcome, ratchet_tree) = ServiceInner::<P>::create_resumption_subgroup(
            &ri.predecessor,
            ResumptionPskUsage::Reinit,
            reinit.group_id,
            reinit.cipher_suite,
            reinit.extensions,
            &ri.identity,
            &ri.sig_seed,
            kps,
            req.force_path,
            req.external_tree,
            &mut inner.rng,
        )?;
        let epoch_authenticator = new_group
            .epoch_authenticator()
            .map_err(|e| map_err("epoch_authenticator", e))?
            .to_vec();
        let mut entry = StateEntry {
            group: new_group,
            encrypt_handshake: ri.encrypt_handshake,
            identity: ri.identity,
            sig_seed: ri.sig_seed,
            external_psks: HashMap::new(),
            resumption_psks: HashMap::new(),
            pending_commit: None,
            pending_commit_wire: None,
        };
        entry.record_current_resumption_psk();
        let state_id = inner.alloc_id();
        inner.states.insert(state_id, entry);
        Ok(Response::new(CreateSubgroupResponse {
            state_id,
            welcome,
            ratchet_tree,
            epoch_authenticator,
        }))
    }

    async fn handle_re_init_welcome(
        &self,
        req: Request<HandleReInitWelcomeRequest>,
    ) -> Result<Response<JoinGroupResponse>, Status> {
        let req = req.into_inner();
        let ext_tree = decode_ratchet_tree(&req.ratchet_tree)?;
        let mut inner = self.inner.lock().unwrap();
        let ri = inner
            .reinits
            .remove(&req.reinit_id)
            .ok_or_else(|| Status::not_found("unknown reinit_id"))?;
        let new_group = Group::<P>::join_reinit_from_welcome(
            &ri.predecessor,
            &req.welcome,
            &ri.kp,
            &ri.sec,
            ext_tree,
            None,
            default_config(),
        )
        .map_err(|e| map_err("join_reinit_from_welcome", e))?;
        let epoch_authenticator = new_group
            .epoch_authenticator()
            .map_err(|e| map_err("epoch_authenticator", e))?
            .to_vec();
        let mut entry = StateEntry {
            group: new_group,
            encrypt_handshake: ri.encrypt_handshake,
            identity: ri.identity,
            sig_seed: ri.sig_seed,
            external_psks: HashMap::new(),
            resumption_psks: HashMap::new(),
            pending_commit: None,
            pending_commit_wire: None,
        };
        entry.record_current_resumption_psk();
        let state_id = inner.alloc_id();
        inner.states.insert(state_id, entry);
        Ok(Response::new(JoinGroupResponse {
            state_id,
            epoch_authenticator,
        }))
    }

    async fn create_branch(
        &self,
        req: Request<CreateBranchRequest>,
    ) -> Result<Response<CreateSubgroupResponse>, Status> {
        let req = req.into_inner();
        let exts = convert_extensions(&req.extensions)?;
        let kps: Vec<KeyPackage> = req
            .key_packages
            .iter()
            .map(|b| decode_key_package(b))
            .collect::<Result<_, _>>()?;
        let mut inner = self.inner.lock().unwrap();
        let mut rng = OsXorShiftRng(inner.rng.next_u64());
        let sig_seed = inner.new_sig_seed();
        let base = inner
            .states
            .get(&req.state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;
        let suite = base.group.suite();
        let encrypt_handshake = base.encrypt_handshake;
        let identity = base.identity.clone();
        let (new_group, welcome, ratchet_tree) = ServiceInner::<P>::create_resumption_subgroup(
            &base.group,
            ResumptionPskUsage::Branch,
            req.group_id,
            suite,
            exts,
            &identity,
            &sig_seed,
            kps,
            req.force_path,
            req.external_tree,
            &mut rng,
        )?;
        let epoch_authenticator = new_group
            .epoch_authenticator()
            .map_err(|e| map_err("epoch_authenticator", e))?
            .to_vec();
        let mut entry = StateEntry {
            group: new_group,
            encrypt_handshake,
            identity,
            sig_seed,
            external_psks: HashMap::new(),
            resumption_psks: HashMap::new(),
            pending_commit: None,
            pending_commit_wire: None,
        };
        entry.record_current_resumption_psk();
        let state_id = inner.alloc_id();
        inner.states.insert(state_id, entry);
        Ok(Response::new(CreateSubgroupResponse {
            state_id,
            welcome,
            ratchet_tree,
            epoch_authenticator,
        }))
    }

    async fn handle_branch(
        &self,
        req: Request<HandleBranchRequest>,
    ) -> Result<Response<HandleBranchResponse>, Status> {
        let req = req.into_inner();
        let ext_tree = decode_ratchet_tree(&req.ratchet_tree)?;
        let mut inner = self.inner.lock().unwrap();
        let join = inner
            .joins
            .remove(&req.transaction_id)
            .ok_or_else(|| Status::not_found("unknown transaction_id"))?;
        let base = inner
            .states
            .get(&req.state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;
        let encrypt_handshake = base.encrypt_handshake;
        let new_group = Group::<P>::join_branch_from_welcome(
            &base.group,
            &req.welcome,
            &join.kp,
            &join.sec,
            ext_tree,
            None,
            default_config(),
        )
        .map_err(|e| map_err("join_branch_from_welcome", e))?;
        let epoch_authenticator = new_group
            .epoch_authenticator()
            .map_err(|e| map_err("epoch_authenticator", e))?
            .to_vec();
        let mut entry = StateEntry {
            group: new_group,
            encrypt_handshake,
            identity: join.identity,
            sig_seed: join.sig_seed,
            external_psks: HashMap::new(),
            resumption_psks: HashMap::new(),
            pending_commit: None,
            pending_commit_wire: None,
        };
        entry.record_current_resumption_psk();
        let state_id = inner.alloc_id();
        inner.states.insert(state_id, entry);
        Ok(Response::new(HandleBranchResponse {
            state_id,
            epoch_authenticator,
        }))
    }

    async fn new_member_add_proposal(
        &self,
        req: Request<NewMemberAddProposalRequest>,
    ) -> Result<Response<NewMemberAddProposalResponse>, Status> {
        let req = req.into_inner();
        let gi = decode_group_info(&req.group_info)?;
        let suite = gi.group_context.cipher_suite;
        let mut inner = self.inner.lock().unwrap();
        let (kp, sec, sig_seed) = inner.create_kp(suite, req.identity.clone())?;
        let content = FramedContent {
            group_id: gi.group_context.group_id,
            epoch: gi.group_context.epoch,
            sender: Sender::NewMemberProposal,
            authenticated_data: vec![],
            body: FramedContentBody::Proposal(Box::new(Proposal::Add(Box::new(kp.clone())))),
        };
        let auth = sign_framed_content::<P>(
            suite,
            WireFormat::PublicMessage,
            content,
            None,
            None,
            &sig_seed,
            &mut inner.rng,
        )
        .map_err(|e| map_err("sign new_member_add", e))?;
        let pm = PublicMessage {
            content: auth.content,
            auth: auth.auth,
            membership_tag: None,
        };
        let proposal = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::PublicMessage(Box::new(pm)),
        }
        .to_bytes()
        .map_err(|e| map_err("encode new_member_add", e))?;
        let init_priv = sec.init_sk.as_slice().to_vec();
        let encryption_priv = sec.leaf_sk.as_slice().to_vec();
        let signature_priv = sig_seed.to_vec();
        let transaction_id = inner.alloc_id();
        inner.joins.insert(
            transaction_id,
            JoinEntry {
                kp,
                sec,
                identity: req.identity,
                sig_seed,
                external_psks: HashMap::new(),
            },
        );
        Ok(Response::new(NewMemberAddProposalResponse {
            transaction_id,
            proposal,
            init_priv,
            encryption_priv,
            signature_priv,
        }))
    }

    async fn create_external_signer(
        &self,
        req: Request<CreateExternalSignerRequest>,
    ) -> Result<Response<CreateExternalSignerResponse>, Status> {
        let req = req.into_inner();
        let suite = decode_suite(req.cipher_suite)?;
        let mut inner = self.inner.lock().unwrap();
        let sig_seed = inner.new_sig_seed();
        let sig_pk = P::sig_public_key(suite, &sig_seed);
        let ext_sender = ExternalSender {
            signature_key: sig_pk,
            credential: Credential::Basic(req.identity),
        };
        let external_sender = ext_sender
            .to_bytes()
            .map_err(|e| map_err("encode ExternalSender", e))?;
        let signer_id = inner.alloc_id();
        inner.signers.insert(signer_id, SignerEntry { suite, sig_seed });
        Ok(Response::new(CreateExternalSignerResponse {
            signer_id,
            external_sender,
        }))
    }

    async fn add_external_signer(
        &self,
        req: Request<AddExternalSignerRequest>,
    ) -> Result<Response<ProposalResponse>, Status> {
        let req = req.into_inner();
        let new_sender = ExternalSender::from_bytes(&req.external_sender)
            .map_err(|e| map_err("decode ExternalSender", e))?;
        let mut inner = self.inner.lock().unwrap();
        let mut rng = OsXorShiftRng(inner.rng.next_u64());
        let entry = inner
            .states
            .get_mut(&req.state_id)
            .ok_or_else(|| Status::not_found("unknown state_id"))?;
        let mut exts = entry.group.group_context().extensions.clone();
        let mut senders = rmls::commit::parse_external_senders(&exts)
            .map_err(|e| map_err("parse_external_senders", e))?;
        senders.push(new_sender);
        let mut w = Writer::new();
        w.write_vec(&senders)
            .map_err(|e| map_err("encode external_senders", e))?;
        let ext_data = w.into_bytes();
        if let Some(existing) = exts
            .iter_mut()
            .find(|e| e.extension_type == Extension::EXTERNAL_SENDERS)
        {
            existing.extension_data = ext_data;
        } else {
            exts.push(Extension {
                extension_type: Extension::EXTERNAL_SENDERS,
                extension_data: ext_data,
            });
        }
        let (proposal, _) = entry
            .group
            .send_proposal(
                Proposal::GroupContextExtensions(exts),
                vec![],
                entry.encrypt_handshake,
                &mut rng,
            )
            .map_err(|e| map_err("add_external_signer", e))?;
        Ok(Response::new(ProposalResponse { proposal }))
    }

    async fn external_signer_proposal(
        &self,
        req: Request<ExternalSignerProposalRequest>,
    ) -> Result<Response<ProposalResponse>, Status> {
        let req = req.into_inner();
        let gi = decode_group_info(&req.group_info)?;
        let ext_tree = decode_ratchet_tree(&req.ratchet_tree)?;
        let tree = if let Some(t) = ext_tree {
            t
        } else {
            let raw = gi
                .extensions
                .iter()
                .find(|e| e.extension_type == Extension::RATCHET_TREE)
                .ok_or_else(|| Status::invalid_argument("missing ratchet_tree"))?;
            RatchetTree::decode_wire(&raw.extension_data)
                .map_err(|e| map_err("decode tree", e))?
        };
        let desc = req
            .description
            .ok_or_else(|| Status::invalid_argument("missing description"))?;
        let mut inner = self.inner.lock().unwrap();
        let mut rng = OsXorShiftRng(inner.rng.next_u64());
        let signer = inner
            .signers
            .get(&req.signer_id)
            .ok_or_else(|| Status::not_found("unknown signer_id"))?;
        let sig_seed = signer.sig_seed;
        let suite = signer.suite;
        let proposal = proposal_from_description(
            suite,
            &gi.group_context.group_id,
            &tree,
            &desc,
            &mut rng,
        )?;
        let wire = Group::<P>::create_external_proposal(
            suite,
            gi.group_context.group_id,
            gi.group_context.epoch,
            req.signer_index,
            proposal,
            vec![],
            &sig_seed,
            &mut rng,
        )
        .map_err(|e| map_err("create_external_proposal", e))?;
        Ok(Response::new(ProposalResponse { proposal: wire }))
    }

    async fn free(&self, req: Request<FreeRequest>) -> Result<Response<FreeResponse>, Status> {
        let mut inner = self.inner.lock().unwrap();
        inner.states.remove(&req.into_inner().state_id);
        Ok(Response::new(FreeResponse {}))
    }
}

#[tokio::main]
async fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().collect();
    let mut port: u16 = 50051;
    let mut backend = "rustcrypto".to_string();
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--port" | "-p" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    port = v.parse()?;
                }
            }
            "--backend" | "-b" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    backend = v.clone();
                }
            }
            _ => {}
        }
        i += 1;
    }

    let addr = format!("0.0.0.0:{port}").parse()?;
    eprintln!("rmls-grpc-client ({backend}) listening on {addr}");
    match backend.as_str() {
        "rustcrypto" | "rc" => {
            let svc = RmlsGrpcService::<RustCryptoProvider>::new("rmls-rc");
            Server::builder()
                .add_service(MlsClientServer::new(svc))
                .serve(addr)
                .await?;
        }
        "libcrux" | "libcrux-pq" => {
            let svc = RmlsGrpcService::<LibcruxPqProvider>::new("rmls-libcrux");
            Server::builder()
                .add_service(MlsClientServer::new(svc))
                .serve(addr)
                .await?;
        }
        other => {
            return Err(format!(
                "unknown --backend '{other}'; expected 'rustcrypto' or 'libcrux'"
            )
            .into());
        }
    }
    Ok(())
}
