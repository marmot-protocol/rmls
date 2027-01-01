//! `rmls` adapter supporting both `RustCryptoProvider` and `LibcruxPqProvider`.

use rand_core::{Rng, TryCryptoRng, TryRng};
use rmls::codec::{Decode, Encode};
use rmls::commit::KeyPackageSecrets;
use rmls::crypto::CryptoProvider;
use rmls::framing::{MlsMessage, MlsMessageBody};
use rmls::group::{Group, GroupConfig, ProcessedMessage};
use rmls::proposals::Proposal;
use rmls::types::{
    Capabilities, CipherSuite, Credential, Extension, KeyPackage, Lifetime, ProtocolVersion,
};

use crate::peer::{CommitBundle, GroupSnapshotState, ImplKind, InteropPeer};

struct DetRng(u64);
impl TryRng for DetRng {
    type Error = core::convert::Infallible;
    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        Ok(self.try_next_u64()? as u32)
    }
    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        Ok(self.0)
    }
    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), Self::Error> {
        for c in dest.chunks_mut(8) {
            let b = self.try_next_u64()?.to_le_bytes();
            c.copy_from_slice(&b[..c.len()]);
        }
        Ok(())
    }
}
impl TryCryptoRng for DetRng {}

fn interop_caps() -> Capabilities {
    Capabilities {
        versions: vec![ProtocolVersion::Mls10 as u16],
        cipher_suites: vec![0x0001, 0x0003, 0x0010, 0x0020],
        extensions: vec![
            Extension::APP_DATA_DICTIONARY,
            Extension::LAST_RESORT_LEGACY,
            0xff01,
        ],
        proposals: vec![8, 9, 10],
        credentials: vec![Credential::BASIC_TYPE],
    }
}

pub fn now_secs() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs()
}

fn interop_lifetime() -> Lifetime {
    let now = now_secs();
    Lifetime {
        not_before: now.saturating_sub(3600),
        not_after: now + 604_800,
    }
}

pub struct RmlsPeer<P: CryptoProvider> {
    kind: ImplKind,
    suite: CipherSuite,
    id: Vec<u8>,
    pub sig_seed: [u8; 32],
    rng: DetRng,
    pub kp: Option<(KeyPackage, KeyPackageSecrets)>,
    pub group: Option<Group<P>>,
}

impl<P: CryptoProvider> RmlsPeer<P> {
    pub fn new(kind: ImplKind, suite: u16, id: &[u8], seed: u64) -> Self {
        let mut rng = DetRng(seed);
        let mut sig_seed = [0u8; 32];
        rng.fill_bytes(&mut sig_seed);
        Self {
            kind,
            suite: CipherSuite::from_u16(suite).expect("valid suite"),
            id: id.to_vec(),
            sig_seed,
            rng,
            kp: None,
            group: None,
        }
    }

    fn g(&mut self) -> &mut Group<P> {
        self.group.as_mut().expect("rmls group active")
    }
}

impl<P: CryptoProvider> InteropPeer for RmlsPeer<P> {
    fn kind(&self) -> ImplKind {
        self.kind
    }

    fn create_key_package(&mut self) -> Vec<u8> {
        let (kp, sec) = Group::<P>::create_key_package(
            self.suite,
            Credential::Basic(self.id.clone()),
            &self.sig_seed,
            interop_caps(),
            interop_lifetime(),
            vec![],
            vec![],
            &mut self.rng,
        )
        .expect("rmls create_key_package");
        let msg = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::KeyPackage(Box::new(kp.clone())),
        };
        self.kp = Some((kp, sec));
        msg.to_bytes().expect("encode kp")
    }

    fn create_group(&mut self, group_id: &[u8]) {
        let g = Group::<P>::create(
            self.suite,
            group_id.to_vec(),
            Credential::Basic(self.id.clone()),
            &self.sig_seed,
            interop_caps(),
            interop_lifetime(),
            vec![],
            vec![],
            GroupConfig::default(),
            &mut self.rng,
        )
        .expect("rmls create_group");
        self.group = Some(g);
    }

    fn join_welcome(&mut self, welcome_wire: &[u8]) {
        let (kp, sec) = self.kp.take().expect("key package prepared");
        let g = Group::<P>::join_from_welcome(
            welcome_wire,
            &kp,
            &sec,
            None,
            GroupConfig::default(),
            &|_| None,
        )
        .expect("rmls join_from_welcome");
        self.group = Some(g);
    }

    fn export_group_info(&mut self) -> Vec<u8> {
        let g = self.group.as_mut().expect("active");
        g.export_group_info(true, true, &mut self.rng)
            .expect("export_group_info")
    }

    fn external_join(&mut self, group_info_wire: &[u8]) -> Vec<u8> {
        let (g, commit_wire) = Group::<P>::join_by_external_commit(
            group_info_wire,
            None,
            Credential::Basic(self.id.clone()),
            &self.sig_seed,
            interop_caps(),
            vec![],
            vec![],
            vec![],
            GroupConfig::default(),
            &|_| None,
            &mut self.rng,
        )
        .expect("rmls external_join");
        self.group = Some(g);
        commit_wire
    }

    fn commit_add(&mut self, kp_wire: &[u8], private: bool) -> CommitBundle {
        let MlsMessage {
            body: MlsMessageBody::KeyPackage(kp),
            ..
        } = MlsMessage::from_bytes(kp_wire).expect("decode kp msg")
        else {
            panic!("expected KeyPackage");
        };
        let g = self.group.as_mut().expect("active");
        let st = g
            .create_commit(
                vec![Proposal::Add(kp)],
                false,
                vec![],
                private,
                None,
                &|_| None,
                &mut self.rng,
            )
            .expect("rmls commit_add");
        let out = CommitBundle {
            commit_wire: st.commit_message.clone().expect("commit wire"),
            welcome_wire: st.welcome.clone(),
        };
        g.merge_staged_commit(st).expect("merge_staged_commit");
        out
    }

    fn commit_remove(&mut self, leaf_idx: u32, private: bool) -> CommitBundle {
        let g = self.group.as_mut().expect("active");
        let st = g
            .create_commit(
                vec![Proposal::Remove(leaf_idx)],
                false,
                vec![],
                private,
                None,
                &|_| None,
                &mut self.rng,
            )
            .expect("rmls commit_remove");
        let out = CommitBundle {
            commit_wire: st.commit_message.clone().expect("commit wire"),
            welcome_wire: st.welcome.clone(),
        };
        g.merge_staged_commit(st).expect("merge");
        out
    }

    fn commit_update(&mut self, private: bool) -> CommitBundle {
        let g = self.group.as_mut().expect("active");
        let st = g
            .create_commit(
                vec![],
                false,
                vec![],
                private,
                None,
                &|_| None,
                &mut self.rng,
            )
            .expect("rmls commit_update");
        let out = CommitBundle {
            commit_wire: st.commit_message.clone().expect("commit wire"),
            welcome_wire: st.welcome.clone(),
        };
        g.merge_staged_commit(st).expect("merge");
        out
    }

    fn commit_pending(&mut self, private: bool) -> CommitBundle {
        let g = self.group.as_mut().expect("active");
        let st = g
            .create_commit(
                vec![],
                true,
                vec![],
                private,
                None,
                &|_| None,
                &mut self.rng,
            )
            .expect("rmls commit_pending");
        let out = CommitBundle {
            commit_wire: st.commit_message.clone().expect("commit wire"),
            welcome_wire: st.welcome.clone(),
        };
        g.merge_staged_commit(st).expect("merge");
        out
    }

    fn propose_self_remove(&mut self) -> Vec<u8> {
        let g = self.group.as_mut().expect("active");
        g.propose_self_remove(vec![], &mut self.rng)
            .expect("rmls self_remove")
            .0
    }

    fn process_proposal(&mut self, wire: &[u8]) {
        let res = self
            .g()
            .process_message(wire, None, &|_| None)
            .expect("rmls process_proposal");
        assert!(matches!(res, ProcessedMessage::Proposal { .. }));
    }

    fn process_commit(&mut self, wire: &[u8], expect_removed: bool) {
        let res = self
            .g()
            .process_message(wire, None, &|_| None)
            .expect("rmls process_commit");
        let ProcessedMessage::StagedCommit(st) = res else {
            panic!("expected commit");
        };
        if expect_removed {
            assert!(st.self_removed());
            self.group = None;
        } else {
            self.g().merge_staged_commit(*st).expect("merge");
        }
    }

    fn try_process_commit_expect_err(&mut self, wire: &[u8]) {
        assert!(self.g().process_message(wire, None, &|_| None).is_err());
    }

    fn try_process_message(&mut self, wire: &[u8]) -> Result<(), String> {
        let now = now_secs();
        let res = self
            .g()
            .process_message(wire, Some(now), &|_| None)
            .map_err(|e| format!("{e:?}"))?;
        if let ProcessedMessage::StagedCommit(st) = res {
            self.g()
                .merge_staged_commit(*st)
                .map_err(|e| format!("{e:?}"))?;
        }
        Ok(())
    }

    fn try_join_welcome(&mut self, welcome_wire: &[u8]) -> Result<(), String> {
        let (kp, sec) = self
            .kp
            .as_ref()
            .ok_or_else(|| "no key package".to_string())?;
        let g = Group::<P>::join_from_welcome_at(
            welcome_wire,
            kp,
            sec,
            None,
            Some(now_secs()),
            GroupConfig::default(),
            &|_| None,
        )
        .map_err(|e| format!("{e:?}"))?;
        self.group = Some(g);
        Ok(())
    }

    fn try_external_join(&mut self, group_info_wire: &[u8]) -> Result<(), String> {
        let opts = rmls::group::ExternalCommitOptions {
            now_secs: Some(now_secs()),
            ..rmls::group::ExternalCommitOptions::default()
        };
        let (g, _) = Group::<P>::join_by_external_commit_with_options(
            group_info_wire,
            None,
            Credential::Basic(self.id.clone()),
            &self.sig_seed,
            interop_caps(),
            vec![],
            vec![],
            vec![],
            GroupConfig::default(),
            opts,
            &|_| None,
            &mut self.rng,
        )
        .map_err(|e| format!("{e:?}"))?;
        self.group = Some(g);
        Ok(())
    }

    fn try_commit_add(&mut self, kp_wire: &[u8]) -> Result<(), String> {
        let msg = MlsMessage::from_bytes(kp_wire).map_err(|e| format!("{e:?}"))?;
        let MlsMessageBody::KeyPackage(kp) = msg.body else {
            return Err("not a KeyPackage".to_string());
        };
        let now = now_secs();
        let g = self.group.as_mut().ok_or_else(|| "no group".to_string())?;
        let st = g
            .create_commit(
                vec![Proposal::Add(kp)],
                false,
                vec![],
                false,
                Some(now),
                &|_| None,
                &mut self.rng,
            )
            .map_err(|e| format!("{e:?}"))?;
        g.merge_staged_commit(st).map_err(|e| format!("{e:?}"))?;
        Ok(())
    }

    fn encrypt_app(&mut self, plaintext: &[u8]) -> Vec<u8> {
        let g = self.group.as_mut().expect("active");
        g.create_application_message(plaintext, vec![], &mut self.rng)
            .expect("rmls encrypt_app")
    }

    fn decrypt_app(&mut self, wire: &[u8]) -> Vec<u8> {
        let res = self
            .g()
            .process_message(wire, None, &|_| None)
            .expect("rmls decrypt_app");
        let ProcessedMessage::Application { plaintext, .. } = res else {
            panic!("expected application");
        };
        plaintext
    }

    fn state(&mut self) -> GroupSnapshotState {
        let g = self.g();
        GroupSnapshotState {
            epoch: g.epoch(),
            tree_hash: g.tree_hash().to_vec(),
            epoch_authenticator: g.epoch_authenticator().expect("auth").to_vec(),
            exported_secret: g
                .export_secret(b"interop", b"ctx", 32)
                .expect("export_secret")
                .as_slice()
                .to_vec(),
        }
    }

    fn own_leaf(&mut self) -> u32 {
        self.g().own_leaf()
    }
}
