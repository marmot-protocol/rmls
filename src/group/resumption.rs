//! RFC 9420 §11.2–§11.3 / §12.1.5 `ReInit`/`Branch` resumption helpers and §12.1.8.1 external proposals.

use std::collections::{HashMap, HashSet};
use rand_core::CryptoRng;

use crate::codec::Encode;
use crate::commit::KeyPackageSecrets;
use crate::crypto::CryptoProvider;
use crate::extensions::empty_aad;
use crate::framing::{
    FramedContent, FramedContentBody, MlsMessage, MlsMessageBody, PublicMessage,
    sign_framed_content,
};
use crate::proposals::Proposal;
use crate::tree::RatchetTree;
use crate::types::{
    Capabilities, CipherSuite, Credential, Error, Extension, KeyPackage, Lifetime, PreSharedKeyId,
    ProtocolVersion, Psk, ResumptionPskUsage, Result, Sender, WireFormat,
};

use super::{CommitOptions, CredentialMatcher, Group, GroupConfig};

fn credential_in_parent(
    cred: &Credential,
    parent_set: &HashSet<&Credential>,
    parent_list: &[&Credential],
    matcher: Option<&CredentialMatcher<'_>>,
) -> bool {
    match matcher {
        Some(m) => parent_list.iter().any(|p| m(p, cred)),
        None => parent_set.contains(cred),
    }
}

/// RFC 9420 §11.2 / §12.4.3.1: every member of the re-initialized group MUST be retained
/// in the successor (respecting credential multiplicities).
fn all_parents_present(
    parents: &[&Credential],
    successors: &[&Credential],
    matcher: Option<&CredentialMatcher<'_>>,
) -> bool {
    if let Some(m) = matcher {
        let mut used = vec![false; successors.len()];
        return parents.iter().all(|p| {
            if let Some(pos) = successors
                .iter()
                .enumerate()
                .position(|(i, c)| !used[i] && m(p, c))
            {
                used[pos] = true;
                true
            } else {
                false
            }
        });
    }
    let mut left: HashMap<&Credential, usize> = HashMap::new();
    for c in successors {
        *left.entry(c).or_default() += 1;
    }
    parents.iter().all(|p| match left.get_mut(p) {
        Some(n) if *n > 0 => {
            *n -= 1;
            true
        }
        _ => false,
    })
}

impl<P: CryptoProvider> Group<P> {
    /// Create a successor group from a `ReInit` (suspended predecessor) or `Branch` (active parent)
    /// using the predecessor's `resumption_psk` (RFC 9420 §11.2–11.3, §12.1.5 / §12.4.3.3).
    #[allow(clippy::too_many_arguments)]
    pub fn create_resumption_group(
        predecessor: &Self,
        usage: ResumptionPskUsage,
        new_group_id: Vec<u8>,
        new_suite: CipherSuite,
        new_extensions: Vec<Extension>,
        creator_credential: Credential,
        creator_sig_seed: &[u8; 32],
        creator_capabilities: Capabilities,
        creator_lifetime: Lifetime,
        creator_leaf_extensions: Vec<Extension>,
        member_key_packages: Vec<KeyPackage>,
        now_secs: Option<u64>,
        config: GroupConfig,
        rng: &mut impl CryptoRng,
    ) -> Result<(Self, Vec<u8>)> {
        Self::create_resumption_group_with_matcher(
            predecessor,
            usage,
            new_group_id,
            new_suite,
            new_extensions,
            creator_credential,
            creator_sig_seed,
            creator_capabilities,
            creator_lifetime,
            creator_leaf_extensions,
            member_key_packages,
            now_secs,
            config,
            None,
            rng,
        )
    }

    /// Like `create_resumption_group`, with a configurable identity-equivalence matcher for
    /// RFC 9420 §11.2 (`ReInit`) and §11.3 (`Branch`) membership validation.
    #[allow(clippy::too_many_arguments)]
    pub fn create_resumption_group_with_matcher(
        predecessor: &Self,
        usage: ResumptionPskUsage,
        new_group_id: Vec<u8>,
        new_suite: CipherSuite,
        new_extensions: Vec<Extension>,
        creator_credential: Credential,
        creator_sig_seed: &[u8; 32],
        creator_capabilities: Capabilities,
        creator_lifetime: Lifetime,
        creator_leaf_extensions: Vec<Extension>,
        member_key_packages: Vec<KeyPackage>,
        now_secs: Option<u64>,
        config: GroupConfig,
        identity_matcher: Option<&CredentialMatcher<'_>>,
        rng: &mut impl CryptoRng,
    ) -> Result<(Self, Vec<u8>)> {
        Self::create_resumption_group_with_options(
            predecessor,
            usage,
            new_group_id,
            new_suite,
            new_extensions,
            creator_credential,
            creator_sig_seed,
            creator_capabilities,
            creator_lifetime,
            creator_leaf_extensions,
            member_key_packages,
            now_secs,
            config,
            CommitOptions::default(),
            identity_matcher,
            rng,
        )
    }

    /// Like `create_resumption_group_with_matcher`, additionally threading [`CommitOptions`]
    /// (e.g. `force_path`, `omit_welcome_ratchet_tree`) into the initial resumption Commit.
    #[allow(clippy::too_many_arguments)]
    pub fn create_resumption_group_with_options(
        predecessor: &Self,
        usage: ResumptionPskUsage,
        new_group_id: Vec<u8>,
        new_suite: CipherSuite,
        new_extensions: Vec<Extension>,
        creator_credential: Credential,
        creator_sig_seed: &[u8; 32],
        creator_capabilities: Capabilities,
        creator_lifetime: Lifetime,
        creator_leaf_extensions: Vec<Extension>,
        member_key_packages: Vec<KeyPackage>,
        now_secs: Option<u64>,
        config: GroupConfig,
        commit_opts: CommitOptions<'_>,
        identity_matcher: Option<&CredentialMatcher<'_>>,
        rng: &mut impl CryptoRng,
    ) -> Result<(Self, Vec<u8>)> {
        let parent_list: Vec<&Credential> =
            predecessor.members().map(|(_, l)| &l.credential).collect();
        let parent_set: HashSet<&Credential> = parent_list.iter().copied().collect();

        match usage {
            ResumptionPskUsage::Application => return Err(Error::ReInitError),
            ResumptionPskUsage::Reinit => {
                if !predecessor.suspended || predecessor.evicted {
                    return Err(Error::ReInitError);
                }
                let reinit = predecessor
                    .suspended_reinit
                    .as_ref()
                    .ok_or(Error::ReInitError)?;
                if reinit.version != ProtocolVersion::Mls10
                    || new_group_id != reinit.group_id
                    || new_group_id == predecessor.group_id()
                    || new_suite != reinit.cipher_suite
                    || new_extensions != reinit.extensions
                {
                    return Err(Error::ReInitError);
                }
                // RFC 9420 §11.2: ReInit members MUST come from the predecessor group
                if !credential_in_parent(&creator_credential, &parent_set, &parent_list, identity_matcher)
                {
                    return Err(Error::ReInitError);
                }
                for kp in &member_key_packages {
                    if !credential_in_parent(
                        &kp.leaf_node.credential,
                        &parent_set,
                        &parent_list,
                        identity_matcher,
                    ) {
                        return Err(Error::ReInitError);
                    }
                }
                let mut successors = Vec::with_capacity(1 + member_key_packages.len());
                successors.push(&creator_credential);
                successors.extend(member_key_packages.iter().map(|kp| &kp.leaf_node.credential));
                if !all_parents_present(&parent_list, &successors, identity_matcher) {
                    return Err(Error::ReInitError);
                }
            }
            ResumptionPskUsage::Branch => {
                predecessor.check_active()?;
                if new_suite != predecessor.suite || new_group_id == predecessor.group_id() {
                    return Err(Error::ReInitError);
                }
                // RFC 9420 §11.3: every branch member credential MUST belong to the predecessor group
                if !credential_in_parent(&creator_credential, &parent_set, &parent_list, identity_matcher)
                {
                    return Err(Error::ReInitError);
                }
                for kp in &member_key_packages {
                    if !credential_in_parent(
                        &kp.leaf_node.credential,
                        &parent_set,
                        &parent_list,
                        identity_matcher,
                    ) {
                        return Err(Error::ReInitError);
                    }
                }
            }
        }

        let aad = empty_aad(&new_extensions)?;
        let mut new_group = Self::create(
            new_suite,
            new_group_id,
            creator_credential,
            creator_sig_seed,
            creator_capabilities,
            creator_lifetime,
            creator_leaf_extensions,
            new_extensions,
            config,
            rng,
        )?;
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
        let rpsk = predecessor.resumption_psk()?;
        let mut proposals: Vec<Proposal> = member_key_packages
            .into_iter()
            .map(|kp| Proposal::Add(Box::new(kp)))
            .collect();
        proposals.push(Proposal::PreSharedKey(psk_id.clone()));

        let mut staged = new_group.create_commit_with_options(
            proposals,
            false,
            aad,
            false,
            now_secs,
            commit_opts,
            &|id| {
                if id == &psk_id {
                    Some(rpsk.clone())
                } else {
                    None
                }
            },
            rng,
        )?;
        let welcome = staged.welcome.take().ok_or(Error::ReInitError)?;
        new_group.merge_staged_commit(staged)?;
        Ok((new_group, welcome))
    }

    /// Join a `ReInit` successor group from `Welcome`, enforcing epoch == 1, exact parameter
    /// match against the suspended `predecessor.suspended_reinit()`, and predecessor membership
    /// (RFC 9420 §11.2 / §12.1.5).
    #[allow(clippy::too_many_arguments)]
    pub fn join_reinit_from_welcome(
        predecessor: &Self,
        welcome_bytes: &[u8],
        kp: &KeyPackage,
        kp_secrets: &KeyPackageSecrets,
        external_tree: Option<RatchetTree>,
        now_secs: Option<u64>,
        config: GroupConfig,
    ) -> Result<Self> {
        Self::join_reinit_from_welcome_with_matcher(
            predecessor,
            welcome_bytes,
            kp,
            kp_secrets,
            external_tree,
            now_secs,
            config,
            None,
        )
    }

    /// Like `join_reinit_from_welcome`, with a configurable identity-equivalence matcher.
    #[allow(clippy::too_many_arguments)]
    pub fn join_reinit_from_welcome_with_matcher(
        predecessor: &Self,
        welcome_bytes: &[u8],
        kp: &KeyPackage,
        kp_secrets: &KeyPackageSecrets,
        external_tree: Option<RatchetTree>,
        now_secs: Option<u64>,
        config: GroupConfig,
        identity_matcher: Option<&CredentialMatcher<'_>>,
    ) -> Result<Self> {
        if !predecessor.suspended || predecessor.evicted {
            return Err(Error::ReInitError);
        }
        let reinit = predecessor
            .suspended_reinit
            .as_ref()
            .ok_or(Error::ReInitError)?;
        let rpsk = predecessor.resumption_psk()?;
        let (g, psks) = Self::join_from_welcome_inner(
            welcome_bytes,
            kp,
            kp_secrets,
            external_tree,
            now_secs,
            0,
            config,
            &|pid| match &pid.psk {
                Psk::Resumption {
                    usage: ResumptionPskUsage::Reinit,
                    psk_group_id,
                    psk_epoch,
                } if psk_group_id == predecessor.group_id() && *psk_epoch == predecessor.epoch() => {
                    Some(rpsk.clone())
                }
                _ => None,
            },
        )?;
        // RFC 9420 §11.2: Welcome MUST explicitly specify the predecessor's Reinit resumption PSK!
        let has_reinit_psk = psks.iter().any(|pid| {
            matches!(
                &pid.psk,
                Psk::Resumption {
                    usage: ResumptionPskUsage::Reinit,
                    psk_group_id,
                    psk_epoch,
                } if psk_group_id == predecessor.group_id() && *psk_epoch == predecessor.epoch()
            )
        });
        if !has_reinit_psk
            || g.epoch() != 1
            || g.group_id() != reinit.group_id.as_slice()
            || g.suite() != reinit.cipher_suite
            || g.group_context().extensions != reinit.extensions
        {
            return Err(Error::ReInitError);
        }
        let parent_list: Vec<&Credential> =
            predecessor.members().map(|(_, l)| &l.credential).collect();
        let parent_set: HashSet<&Credential> = parent_list.iter().copied().collect();
        for (_, leaf) in g.members() {
            if !credential_in_parent(&leaf.credential, &parent_set, &parent_list, identity_matcher) {
                return Err(Error::ReInitError);
            }
        }
        let successors: Vec<&Credential> = g.members().map(|(_, l)| &l.credential).collect();
        if !all_parents_present(&parent_list, &successors, identity_matcher) {
            return Err(Error::ReInitError);
        }
        Ok(g)
    }

    /// Join a `Branch` successor group from `Welcome`, looking up `ResumptionPskUsage::Branch`
    /// across BOTH the current epoch and retained `past_epochs`, and enforcing RFC 9420 §11.3
    /// membership subset against the matched epoch.
    #[allow(clippy::too_many_arguments)]
    pub fn join_branch_from_welcome(
        predecessor: &Self,
        welcome_bytes: &[u8],
        kp: &KeyPackage,
        kp_secrets: &KeyPackageSecrets,
        external_tree: Option<RatchetTree>,
        now_secs: Option<u64>,
        config: GroupConfig,
    ) -> Result<Self> {
        Self::join_branch_from_welcome_with_matcher(
            predecessor,
            welcome_bytes,
            kp,
            kp_secrets,
            external_tree,
            now_secs,
            config,
            None,
        )
    }

    /// Like `join_branch_from_welcome`, with a configurable identity-equivalence matcher.
    #[allow(clippy::too_many_arguments)]
    pub fn join_branch_from_welcome_with_matcher(
        predecessor: &Self,
        welcome_bytes: &[u8],
        kp: &KeyPackage,
        kp_secrets: &KeyPackageSecrets,
        external_tree: Option<RatchetTree>,
        now_secs: Option<u64>,
        config: GroupConfig,
        identity_matcher: Option<&CredentialMatcher<'_>>,
    ) -> Result<Self> {
        let (g, _matched_epoch) = Self::join_branch_from_welcome_with_epoch(
            predecessor,
            welcome_bytes,
            kp,
            kp_secrets,
            external_tree,
            now_secs,
            config,
            identity_matcher,
        )?;
        Ok(g)
    }

    /// Join a `Branch` successor group from `Welcome`, returning `(branched_group, matched_parent_epoch)`
    /// so callers can inspect or restrict past-epoch branches (F-28).
    #[allow(clippy::too_many_arguments)]
    pub fn join_branch_from_welcome_with_epoch(
        predecessor: &Self,
        welcome_bytes: &[u8],
        kp: &KeyPackage,
        kp_secrets: &KeyPackageSecrets,
        external_tree: Option<RatchetTree>,
        now_secs: Option<u64>,
        config: GroupConfig,
        identity_matcher: Option<&CredentialMatcher<'_>>,
    ) -> Result<(Self, u64)> {
        predecessor.check_active()?;
        let rpsk = predecessor.resumption_psk()?;
        let (g, psks) = Self::join_from_welcome_inner(
            welcome_bytes,
            kp,
            kp_secrets,
            external_tree,
            now_secs,
            0,
            config,
            &|pid| match &pid.psk {
                Psk::Resumption {
                    usage: ResumptionPskUsage::Branch,
                    psk_group_id,
                    psk_epoch,
                } if psk_group_id == predecessor.group_id() => {
                    if *psk_epoch == predecessor.epoch() {
                        Some(rpsk.clone())
                    } else {
                        predecessor
                            .past_epochs
                            .iter()
                            .find(|pe| pe.epoch == *psk_epoch)
                            .map(|pe| pe.resumption_psk.clone())
                    }
                }
                _ => None,
            },
        )?;
        // RFC 9420 §11.3: Welcome MUST specify the predecessor's Branch resumption PSK (current or retained past epoch)
        let matched_epoch = psks.iter().find_map(|pid| match &pid.psk {
            Psk::Resumption {
                usage: ResumptionPskUsage::Branch,
                psk_group_id,
                psk_epoch,
            } if psk_group_id == predecessor.group_id()
                && (*psk_epoch == predecessor.epoch()
                    || predecessor.past_epochs.iter().any(|pe| pe.epoch == *psk_epoch)) =>
            {
                Some(*psk_epoch)
            }
            _ => None,
        });
        let Some(matched_epoch) = matched_epoch else {
            return Err(Error::ReInitError);
        };
        if g.epoch() != 1
            || g.suite() != predecessor.suite()
            || g.group_id() == predecessor.group_id()
        {
            return Err(Error::ReInitError);
        }
        // RFC 9420 §11.3: every leaf in the branched group MUST match a member credential from `matched_epoch`
        let parent_list: Vec<&Credential> = if matched_epoch == predecessor.epoch() {
            predecessor.members().map(|(_, l)| &l.credential).collect()
        } else {
            let pe = predecessor
                .past_epochs
                .iter()
                .find(|pe| pe.epoch == matched_epoch)
                .ok_or(Error::ReInitError)?;
            pe.members.iter().map(|m| &m.credential).collect()
        };
        let parent_set: HashSet<&Credential> = parent_list.iter().copied().collect();
        for (_, leaf) in g.members() {
            if !credential_in_parent(&leaf.credential, &parent_set, &parent_list, identity_matcher) {
                return Err(Error::ReInitError);
            }
        }
        Ok((g, matched_epoch))
    }

    /// Create a signed RFC 9420 §12.1.8.1 external proposal (`Sender::External(sender_index)`).
    #[allow(clippy::too_many_arguments)]
    pub fn create_external_proposal(
        suite: CipherSuite,
        group_id: Vec<u8>,
        epoch: u64,
        sender_index: u32,
        proposal: Proposal,
        authenticated_data: Vec<u8>,
        external_sig_seed: &[u8; 32],
        rng: &mut impl CryptoRng,
    ) -> Result<Vec<u8>> {
        proposal.validate_syntax()?;
        if matches!(
            proposal,
            Proposal::Update(_) | Proposal::SelfRemove | Proposal::ExternalInit(_)
        ) {
            return Err(Error::InvalidProposal);
        }
        let content = FramedContent {
            group_id,
            epoch,
            sender: Sender::External(sender_index),
            authenticated_data,
            body: FramedContentBody::Proposal(Box::new(proposal)),
        };
        let auth = sign_framed_content::<P>(
            suite,
            WireFormat::PublicMessage,
            content,
            None,
            None,
            external_sig_seed,
            rng,
        )?;
        let pm = PublicMessage {
            content: auth.content,
            auth: auth.auth,
            membership_tag: None,
        };
        MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::PublicMessage(Box::new(pm)),
        }
        .to_bytes()
    }
}
