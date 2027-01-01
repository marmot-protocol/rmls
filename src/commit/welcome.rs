//! RFC 9420 §12 KeyPackage, GroupInfo, and Welcome creation & verification.

use std::collections::HashSet;

use rand_core::CryptoRng;
use subtle::{Choice, ConditionallySelectable as _, ConstantTimeEq as _};

use crate::codec::{Decode, Encode, Reader, SecretWriter, Writer};
use crate::crypto::{
    CryptoProvider, ExpandedSigKey, ct_eq, sign_with_label, sign_with_label_cached,
    verify_with_label,
};
use crate::extensions::{
    ContextRequirements, ExtensionSite, check_leaf_capabilities, find_extension,
    validate_extensions,
};
use crate::hpke;
use crate::key_schedule::{
    EpochSecrets, compute_interim_transcript_hash, compute_psk_secret, verify_confirmation_tag,
};
use crate::proposals::make_key_package_ref;
use crate::tree::{PrivateTreeKeys, RatchetTree};
use crate::tree_math;
use crate::types::{
    Capabilities, CipherSuite, Credential, EncryptedGroupSecrets, Error, Extension, ExternalSender,
    GroupContext, GroupInfo, GroupSecrets, KeyPackage, LeafNode, LeafNodeSource, Lifetime,
    MAX_CAPABILITIES, PreSharedKeyId, ProtocolVersion, Psk, ResumptionPskUsage, Result,
    SecretArray, SecretBytes, Welcome,
};

use super::validate_tree_capabilities;

/// Secret keys corresponding to a locally generated `KeyPackage`.
#[derive(Clone)]
pub struct KeyPackageSecrets {
    pub init_sk: SecretArray<32>,
    pub leaf_sk: SecretArray<32>,
    pub sig_seed: SecretArray<32>,
    pub key_package_ref: Vec<u8>,
}

/// Build and sign a fresh `KeyPackage` + its `KeyPackageSecrets`.
#[allow(clippy::too_many_arguments)]
pub fn create_key_package<P: CryptoProvider>(
    suite: CipherSuite,
    credential: Credential,
    sig_seed: &[u8; 32],
    capabilities: Capabilities,
    lifetime: Lifetime,
    leaf_extensions: Vec<Extension>,
    kp_extensions: Vec<Extension>,
    rng: &mut impl CryptoRng,
) -> Result<(KeyPackage, KeyPackageSecrets)> {
    if lifetime.not_after <= lifetime.not_before {
        return Err(Error::ExpiredLifetime);
    }
    validate_extensions(&leaf_extensions, ExtensionSite::LeafNode)?;
    validate_extensions(&kp_extensions, ExtensionSite::KeyPackage)?;
    for ext in &kp_extensions {
        if ext.extension_type > 5
            && !crate::types::is_rfc9420_grease(ext.extension_type)
            && !capabilities.extensions.contains(&ext.extension_type)
        {
            return Err(Error::UnsupportedExtension(ext.extension_type));
        }
    }

    let mut init_ikm = SecretArray::<32>::zeroed();
    let mut leaf_ikm = SecretArray::<32>::zeroed();
    rng.fill_bytes(init_ikm.as_mut_array());
    rng.fill_bytes(leaf_ikm.as_mut_array());

    let (init_sk, init_pk) = hpke::derive_key_pair::<P>(suite, init_ikm.as_slice())?;
    let (leaf_sk, leaf_pk) = hpke::derive_key_pair::<P>(suite, leaf_ikm.as_slice())?;
    if ct_eq(&init_pk, &leaf_pk) {
        return Err(Error::InvalidKeyPackage);
    }
    let sig_pk = P::sig_public_key(suite, sig_seed);

    let mut leaf = LeafNode {
        encryption_key: leaf_pk,
        signature_key: sig_pk,
        credential,
        capabilities,
        leaf_node_source: LeafNodeSource::KeyPackage(lifetime),
        extensions: leaf_extensions,
        signature: Vec::new(),
    };
    check_leaf_capabilities(suite, &leaf)?;
    let leaf_tbs = leaf.encode_tbs(None, None)?;
    leaf.signature = sign_with_label::<P>(suite, sig_seed, b"LeafNodeTBS", &leaf_tbs, rng)?;

    let mut kp = KeyPackage {
        version: ProtocolVersion::Mls10,
        cipher_suite: suite,
        init_key: init_pk,
        leaf_node: leaf,
        extensions: kp_extensions,
        signature: Vec::new(),
    };
    let kp_tbs = kp.encode_tbs()?;
    kp.signature = sign_with_label::<P>(suite, sig_seed, b"KeyPackageTBS", &kp_tbs, rng)?;

    let kp_ref = make_key_package_ref::<P>(suite, &kp.to_bytes()?)?;
    Ok((
        kp,
        KeyPackageSecrets {
            init_sk,
            leaf_sk,
            sig_seed: SecretArray::new(*sig_seed),
            key_package_ref: kp_ref,
        },
    ))
}

/// Validate a `KeyPackage` against suite, lifetime, extensions, capabilities, and signatures.
pub fn validate_key_package<P: CryptoProvider>(
    suite: CipherSuite,
    kp: &KeyPackage,
    gc_exts: &[Extension],
    now_secs: Option<u64>,
) -> Result<()> {
    let ctx_reqs = ContextRequirements::parse(gc_exts)?;
    validate_key_package_inner::<P>(suite, kp, &ctx_reqs, now_secs, false)
}

/// Verify only the cryptographic key validity and signatures of a `KeyPackage` (independent of GroupContext).
pub(crate) fn verify_key_package_crypto<P: CryptoProvider>(
    suite: CipherSuite,
    kp: &KeyPackage,
) -> Result<()> {
    hpke::validate_public_key::<P>(suite, &kp.init_key)?;
    hpke::validate_public_key::<P>(suite, &kp.leaf_node.encryption_key)?;
    P::validate_sig_key(suite, &kp.leaf_node.signature_key)?;

    let leaf_tbs = kp.leaf_node.encode_tbs(None, None)?;
    verify_with_label::<P>(
        suite,
        &kp.leaf_node.signature_key,
        b"LeafNodeTBS",
        &leaf_tbs,
        &kp.leaf_node.signature,
    )?;
    let kp_tbs = kp.encode_tbs()?;
    verify_with_label::<P>(
        suite,
        &kp.leaf_node.signature_key,
        b"KeyPackageTBS",
        &kp_tbs,
        &kp.signature,
    )
}

pub(crate) fn validate_key_package_inner<P: CryptoProvider>(
    suite: CipherSuite,
    kp: &KeyPackage,
    ctx_reqs: &ContextRequirements,
    now_secs: Option<u64>,
    skip_sig: bool,
) -> Result<()> {
    if kp.version != ProtocolVersion::Mls10 || kp.cipher_suite != suite {
        return Err(Error::CipherSuiteMismatch);
    }
    if ct_eq(&kp.init_key, &kp.leaf_node.encryption_key) {
        return Err(Error::InvalidKeyPackage);
    }
    let LeafNodeSource::KeyPackage(lt) = kp.leaf_node.leaf_node_source else {
        return Err(Error::InvalidKeyPackage);
    };
    if lt.not_after <= lt.not_before {
        return Err(Error::ExpiredLifetime);
    }
    if let Some(now) = now_secs
        && !lt.is_valid_at(now)
    {
        return Err(Error::ExpiredLifetime);
    }
    validate_extensions(&kp.extensions, ExtensionSite::KeyPackage)?;
    validate_extensions(&kp.leaf_node.extensions, ExtensionSite::LeafNode)?;
    check_leaf_capabilities(suite, &kp.leaf_node)?;
    for ext in &kp.extensions {
        if ext.extension_type > 5
            && !crate::types::is_grease(ext.extension_type)
            && !kp
                .leaf_node
                .capabilities
                .extensions
                .contains(&ext.extension_type)
        {
            return Err(Error::UnsupportedExtension(ext.extension_type));
        }
    }
    ctx_reqs.check_leaf(&kp.leaf_node)?;
    if !skip_sig {
        verify_key_package_crypto::<P>(suite, kp)?;
    }
    Ok(())
}

/// Parse external senders list from `GroupContext` extension 5 (`external_senders`).
pub fn parse_external_senders(gc_exts: &[Extension]) -> Result<Vec<ExternalSender>> {
    let Some(bytes) = find_extension(gc_exts, Extension::EXTERNAL_SENDERS) else {
        return Ok(Vec::new());
    };
    let mut r = Reader::new(bytes);
    let senders: Vec<ExternalSender> = r.read_vec(MAX_CAPABILITIES)?;
    r.finish()?;
    Ok(senders)
}

/// Build and sign a `GroupInfo` (RFC 9420 §12.4.3).
#[allow(clippy::too_many_arguments)]
pub fn make_group_info<P: CryptoProvider>(
    suite: CipherSuite,
    group_context: &GroupContext,
    tree: &RatchetTree,
    external_secret: &[u8],
    confirmation_tag: Vec<u8>,
    signer_leaf: u32,
    include_tree: bool,
    include_external_pub: bool,
    sig_seed: &[u8; 32],
    rng: &mut impl CryptoRng,
) -> Result<GroupInfo> {
    make_group_info_cached::<P>(
        suite,
        group_context,
        tree,
        external_secret,
        confirmation_tag,
        signer_leaf,
        include_tree,
        include_external_pub,
        None,
        sig_seed,
        rng,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn make_group_info_cached<P: CryptoProvider>(
    suite: CipherSuite,
    group_context: &GroupContext,
    tree: &RatchetTree,
    external_secret: &[u8],
    confirmation_tag: Vec<u8>,
    signer_leaf: u32,
    include_tree: bool,
    include_external_pub: bool,
    expanded_sig: Option<&ExpandedSigKey>,
    sig_seed: &[u8; 32],
    rng: &mut impl CryptoRng,
) -> Result<GroupInfo> {
    let mut extensions = Vec::new();
    if include_tree {
        extensions.push(Extension {
            extension_type: Extension::RATCHET_TREE,
            extension_data: tree.encode_wire()?,
        });
    }
    if include_external_pub {
        let (_, ext_pub) = hpke::derive_key_pair::<P>(suite, external_secret)?;
        let mut w = Writer::new();
        w.write_opaque(&ext_pub)?;
        extensions.push(Extension {
            extension_type: Extension::EXTERNAL_PUB,
            extension_data: w.into_bytes(),
        });
    }
    let mut gi = GroupInfo {
        group_context: group_context.clone(),
        extensions,
        confirmation_tag,
        signer: signer_leaf,
        signature: Vec::new(),
    };
    let tbs = gi.encode_tbs()?;
    gi.signature = sign_with_label_cached::<P>(
        suite,
        expanded_sig,
        sig_seed,
        b"GroupInfoTBS",
        &tbs,
        rng,
    )?;
    Ok(gi)
}

/// Build a `Welcome` message for newly added `KeyPackage`s (RFC 9420 §12.4.3.1).
/// Uses `SecretWriter` so serialized `GroupSecrets` are wiped on drop.
#[allow(clippy::too_many_arguments)]
pub fn make_welcome<P: CryptoProvider>(
    suite: CipherSuite,
    group_info: &GroupInfo,
    epoch_secrets: &EpochSecrets,
    added_members: &[(u32, KeyPackage)],
    signer_leaf: u32,
    path_secrets: &[(u32, SecretBytes)],
    psks: &[PreSharedKeyId],
    rng: &mut impl CryptoRng,
) -> Result<Welcome> {
    let gi_bytes = group_info.to_bytes()?;
    let (wkey, wnonce) =
        EpochSecrets::welcome_key_nonce::<P>(suite, epoch_secrets.welcome_secret.as_slice())?;
    let encrypted_group_info =
        P::aead_seal(suite, wkey.as_slice(), wnonce.as_slice(), &[], &gi_bytes)?;

    // Hoist invariant EncryptContext("Welcome", encrypted_group_info) & encoded PSKs outside the
    // recipient loop (eliminates N * 5 MiB repeated context allocations during batch Welcomes!).
    let welcome_info = hpke::encode_encrypt_context(b"Welcome", &encrypted_group_info)?;
    let mut psks_w = Writer::new();
    psks_w.write_vec(psks)?;
    let psks_encoded = psks_w.into_bytes();

    let signer_node = tree_math::leaf_to_node(signer_leaf)?;
    let mut secrets = Vec::with_capacity(added_members.len());
    for (new_leaf_idx, kp) in added_members {
        let new_node = tree_math::leaf_to_node(*new_leaf_idx)?;
        let ancestor = tree_math::common_ancestor(signer_node, new_node)?;
        let path_secret = path_secrets
            .iter()
            .find(|(node, _)| *node == ancestor)
            .map(|(_, s)| s.as_slice());
        // Pre-size SecretWriter to the EXACT GroupSecrets wire length (zero secret reallocations!)
        let exact_gs_len = crate::codec::opaque_wire_len(epoch_secrets.joiner_secret.len())
            + 1
            + path_secret.map_or(0, |s| crate::codec::opaque_wire_len(s.len()))
            + psks_encoded.len();
        let mut gs_writer = SecretWriter::with_capacity(exact_gs_len);
        let gw = gs_writer.writer();
        gw.write_opaque(epoch_secrets.joiner_secret.as_slice())?;
        match path_secret {
            None => gw.write_u8(0),
            Some(ps) => {
                gw.write_u8(1);
                gw.write_opaque(ps)?;
            }
        }
        gw.write_bytes(&psks_encoded);
        debug_assert_eq!(gs_writer.len(), exact_gs_len);
        let ct = hpke::seal_base::<P>(
            suite,
            &kp.init_key,
            &welcome_info,
            &[],
            gs_writer.as_slice(),
            rng,
        )?;
        let kp_ref = make_key_package_ref::<P>(suite, &kp.to_bytes()?)?;
        secrets.push(EncryptedGroupSecrets {
            new_member: kp_ref,
            encrypted_group_secrets: ct,
        });
    }

    Ok(Welcome {
        cipher_suite: suite,
        secrets,
        encrypted_group_info,
    })
}

/// Output of joining from a `Welcome` message.
pub struct JoinedGroupState {
    pub own_leaf: u32,
    pub group_context: GroupContext,
    pub interim_transcript_hash: Vec<u8>,
    pub tree: RatchetTree,
    pub epoch_secrets: EpochSecrets,
    pub private_keys: PrivateTreeKeys,
    pub confirmation_tag: Vec<u8>,
    pub psks: Vec<PreSharedKeyId>,
}

/// Process a `Welcome` message using our `KeyPackageSecrets`, optional `now_secs` for leaf
/// lifetime checks, and PSK resolver.
pub fn process_welcome<P: CryptoProvider>(
    welcome: &Welcome,
    kp: &KeyPackage,
    kp_secrets: &KeyPackageSecrets,
    external_tree: Option<RatchetTree>,
    now_secs: Option<u64>,
    psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
) -> Result<JoinedGroupState> {
    let suite = welcome.cipher_suite;
    if kp.cipher_suite != suite {
        return Err(Error::CipherSuiteMismatch);
    }
    let kp_ref = make_key_package_ref::<P>(suite, &kp.to_bytes()?)?;
    // Full-scan constant-time recipient lookup (first-match semantics without early return).
    let mut found = Choice::from(0u8);
    let mut matched_idx = 0u64;
    for (idx, s) in welcome.secrets.iter().enumerate() {
        let eq = s.new_member.as_slice().ct_eq(kp_ref.as_slice());
        let take = eq & !found;
        matched_idx.conditional_assign(&(idx as u64), take);
        found |= take;
    }
    if !bool::from(found) {
        return Err(Error::NoMatchingEncryptedSecrets);
    }
    let enc_entry = usize::try_from(matched_idx)
        .ok()
        .and_then(|i| welcome.secrets.get(i))
        .ok_or(Error::NoMatchingEncryptedSecrets)?;

    let gs_bytes = hpke::decrypt_with_label::<P>(
        suite,
        kp_secrets.init_sk.as_array(),
        b"Welcome",
        &welcome.encrypted_group_info,
        &enc_entry.encrypted_group_secrets,
    )?;
    let gs = GroupSecrets::from_bytes(gs_bytes.as_slice())?;
    if gs.joiner_secret.len() != suite.hash_len() {
        return Err(Error::InvalidWelcome);
    }

    // RFC 9420 §12.4.3.1: check PSK nonce lengths, no duplicates (O(K·L)), and at most one Reinit/Branch PSK
    let mut psk_pairs = Vec::with_capacity(gs.psks.len());
    let mut seen_psks: HashSet<&PreSharedKeyId> = HashSet::with_capacity(gs.psks.len());
    let mut resumption_init_count = 0usize;
    for pid in &gs.psks {
        if pid.psk_nonce.len() != suite.hash_len() || !seen_psks.insert(pid) {
            return Err(Error::InvalidWelcome);
        }
        if let Psk::Resumption {
            usage,
            psk_group_id,
            ..
        } = &pid.psk
        {
            if psk_group_id.is_empty() {
                return Err(Error::InvalidWelcome);
            }
            if matches!(usage, ResumptionPskUsage::Reinit | ResumptionPskUsage::Branch) {
                resumption_init_count += 1;
                if resumption_init_count > 1 {
                    return Err(Error::InvalidWelcome);
                }
            }
        }
        let val = psk_lookup(pid).ok_or(Error::MissingPsk)?;
        psk_pairs.push((pid.clone(), val));
    }
    let psk_secret = compute_psk_secret::<P>(suite, &psk_pairs)?;

    let member_secret = P::hkdf_extract(suite, gs.joiner_secret.as_slice(), psk_secret.as_slice());
    let welcome_secret =
        crate::crypto::derive_secret::<P>(suite, member_secret.as_slice(), b"welcome")?;
    let (wkey, wnonce) = EpochSecrets::welcome_key_nonce::<P>(suite, welcome_secret.as_slice())?;
    let gi_bytes = P::aead_open(
        suite,
        wkey.as_slice(),
        wnonce.as_slice(),
        &[],
        &welcome.encrypted_group_info,
    )?;
    let gi = GroupInfo::from_bytes(&gi_bytes)?;
    if gi.group_context.group_id.is_empty() {
        return Err(Error::GroupIdMismatch);
    }
    if gi.group_context.version != ProtocolVersion::Mls10 || gi.group_context.cipher_suite != suite
    {
        return Err(Error::InvalidWelcome);
    }
    // RFC 9420 §11.2 / §11.3 / §12.4.3.1: Reinit / Branch resumption PSKs are valid ONLY
    // in the initial Commit (epoch == 1) of a successor group with a distinct group_id.
    for pid in &gs.psks {
        if let Psk::Resumption {
            usage,
            psk_group_id,
            ..
        } = &pid.psk
            && matches!(usage, ResumptionPskUsage::Reinit | ResumptionPskUsage::Branch)
            && (gi.group_context.epoch != 1 || gi.group_context.group_id == *psk_group_id)
        {
            return Err(Error::ReInitError);
        }
    }
    validate_extensions(&gi.extensions, ExtensionSite::GroupInfo)?;
    validate_extensions(&gi.group_context.extensions, ExtensionSite::GroupContext)?;

    let mut tree = match find_extension(&gi.extensions, Extension::RATCHET_TREE) {
        Some(raw) => RatchetTree::decode_wire(raw)?,
        None => external_tree.ok_or(Error::InvalidWelcome)?,
    };

    let computed_tree_hash = tree.compute_and_cache_tree_hash::<P>(suite)?;
    if !ct_eq(&computed_tree_hash, &gi.group_context.tree_hash) {
        return Err(Error::InvalidTreeHash);
    }
    tree.validate::<P>(suite, &gi.group_context.group_id)?;
    if let Some(now) = now_secs {
        for l in 0..tree.n_leaves() {
            if let Some(leaf) = tree.leaf(l)
                && let LeafNodeSource::KeyPackage(lt) = leaf.leaf_node_source
                && !lt.is_valid_at(now)
            {
                return Err(Error::ExpiredLifetime);
            }
        }
    }
    validate_tree_capabilities::<P>(suite, &gi.group_context.extensions, &tree)?;

    let signer_leaf = tree.leaf(gi.signer).ok_or(Error::InvalidWelcome)?;
    let gi_tbs = gi.encode_tbs()?;
    verify_with_label::<P>(
        suite,
        &signer_leaf.signature_key,
        b"GroupInfoTBS",
        &gi_tbs,
        &gi.signature,
    )?;

    let mut own_leaf = None;
    for l in 0..tree.n_leaves() {
        if let Some(node) = tree.leaf(l)
            && node == &kp.leaf_node
        {
            own_leaf = Some(l);
            break;
        }
    }
    let own_leaf = own_leaf.ok_or(Error::InvalidWelcome)?;

    let gc_bytes = gi.group_context.to_bytes()?;
    let epoch_secrets = EpochSecrets::from_joiner_secret::<P>(
        suite,
        gs.joiner_secret.as_slice(),
        psk_secret.as_slice(),
        &gc_bytes,
    )?;
    verify_confirmation_tag::<P>(
        suite,
        epoch_secrets.confirmation_key.as_slice(),
        &gi.group_context.confirmed_transcript_hash,
        &gi.confirmation_tag,
    )?;

    let interim_transcript_hash = compute_interim_transcript_hash::<P>(
        suite,
        &gi.group_context.confirmed_transcript_hash,
        &gi.confirmation_tag,
    )?;

    let mut private_keys = PrivateTreeKeys::new();
    private_keys.set(
        tree_math::leaf_to_node(own_leaf)?,
        kp_secrets.leaf_sk.clone(),
    );
    if let Some(ref ps) = gs.path_secret {
        tree.apply_welcome_path_secret::<P>(
            suite,
            gi.signer,
            own_leaf,
            ps.as_slice(),
            &mut private_keys,
        )?;
    }

    Ok(JoinedGroupState {
        own_leaf,
        group_context: gi.group_context,
        interim_transcript_hash,
        tree,
        epoch_secrets,
        private_keys,
        confirmation_tag: gi.confirmation_tag,
        psks: gs.psks,
    })
}
