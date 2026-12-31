//! RFC 9420 §6.1–6.3 PublicMessage and PrivateMessage signing, protection, and zero-burn unprotection.

use rand_core::CryptoRng;
use zeroize::Zeroize as _;

use crate::codec::{Decode, Encode, Reader, SecretWriter, Writer};
use crate::crypto::{
    CryptoProvider, ExpandedSigKey, ct_eq, sign_with_label, sign_with_label_cached,
    verify_with_label,
};
use crate::key_schedule::{compute_membership_tag, verify_membership_tag};
use crate::secret_tree::{
    PendingRatchetAdvance, PendingSendAdvance, SecretTree, apply_reuse_guard,
};
use crate::tree::RatchetTree;
use crate::types::{
    CipherSuite, ContentType, Error, GroupContext, Result, SecretBytes, Sender, WireFormat,
};

use super::{
    AuthenticatedContent, FramedContent, FramedContentAuthData, FramedContentBody, PrivateMessage,
    PublicMessage, SenderData,
};

fn encode_sender_data_aad(
    group_id: &[u8],
    epoch: u64,
    content_type: ContentType,
) -> Result<Vec<u8>> {
    let mut w = Writer::new();
    w.write_opaque(group_id)?;
    w.write_u64(epoch);
    content_type.encode(&mut w)?;
    Ok(w.into_bytes())
}

fn encode_private_content_aad(
    group_id: &[u8],
    epoch: u64,
    content_type: ContentType,
    authenticated_data: &[u8],
) -> Result<Vec<u8>> {
    let mut w = Writer::new();
    w.write_opaque(group_id)?;
    w.write_u64(epoch);
    content_type.encode(&mut w)?;
    w.write_opaque(authenticated_data)?;
    Ok(w.into_bytes())
}

fn zeroize_application_body(body: &mut FramedContentBody) {
    if let FramedContentBody::Application(app) = body {
        app.zeroize();
    }
}

/// Sign `FramedContent` into `AuthenticatedContent` (RFC 9420 §6.1).
pub fn sign_framed_content<P: CryptoProvider>(
    suite: CipherSuite,
    wire_format: WireFormat,
    mut content: FramedContent,
    group_context: Option<&GroupContext>,
    confirmation_tag: Option<Vec<u8>>,
    sig_seed: &[u8; 32],
    rng: &mut impl CryptoRng,
) -> Result<AuthenticatedContent> {
    let tbs = match content.encode_tbs_secret(wire_format, group_context) {
        Ok(t) => t,
        Err(e) => {
            zeroize_application_body(&mut content.body);
            return Err(e);
        }
    };
    let signature =
        match sign_with_label::<P>(suite, sig_seed, b"FramedContentTBS", tbs.as_slice(), rng) {
            Ok(s) => s,
            Err(e) => {
                zeroize_application_body(&mut content.body);
                return Err(e);
            }
        };
    Ok(AuthenticatedContent {
        wire_format,
        content,
        auth: FramedContentAuthData {
            signature,
            confirmation_tag,
        },
    })
}

/// Fast-path `sign_framed_content` reusing pre-expanded `ExpandedSigKey` and cached `group_context_bytes`.
#[allow(clippy::too_many_arguments)]
pub fn sign_framed_content_cached<P: CryptoProvider>(
    suite: CipherSuite,
    wire_format: WireFormat,
    mut content: FramedContent,
    group_context_bytes: Option<&[u8]>,
    confirmation_tag: Option<Vec<u8>>,
    cached_sig: Option<&ExpandedSigKey>,
    sig_seed: &[u8; 32],
    rng: &mut impl CryptoRng,
) -> Result<AuthenticatedContent> {
    let tbs = match content.encode_tbs_secret_with_gc_bytes(wire_format, group_context_bytes) {
        Ok(t) => t,
        Err(e) => {
            zeroize_application_body(&mut content.body);
            return Err(e);
        }
    };
    let signature = match sign_with_label_cached::<P>(
        suite,
        cached_sig,
        sig_seed,
        b"FramedContentTBS",
        tbs.as_slice(),
        rng,
    ) {
        Ok(s) => s,
        Err(e) => {
            zeroize_application_body(&mut content.body);
            return Err(e);
        }
    };
    Ok(AuthenticatedContent {
        wire_format,
        content,
        auth: FramedContentAuthData {
            signature,
            confirmation_tag,
        },
    })
}

/// Protect an `AuthenticatedContent` into a `PublicMessage` (adding `membership_tag` for members).
pub fn protect_public_message<P: CryptoProvider>(
    suite: CipherSuite,
    auth_content: AuthenticatedContent,
    group_context: &GroupContext,
    membership_key: Option<&[u8]>,
) -> Result<PublicMessage> {
    if auth_content.content.content_type() == ContentType::Application {
        return Err(Error::InvalidProposal);
    }
    let membership_tag = if matches!(auth_content.content.sender, Sender::Member(_)) {
        let mk = membership_key.ok_or(Error::InvalidMac)?;
        let tbs = auth_content
            .content
            .encode_tbs(WireFormat::PublicMessage, Some(group_context))?;
        let mut auth_w = Writer::new();
        auth_content
            .auth
            .encode_for(auth_content.content.content_type(), &mut auth_w)?;
        Some(compute_membership_tag::<P>(
            suite,
            mk,
            &tbs,
            auth_w.as_slice(),
        )?)
    } else {
        None
    };
    Ok(PublicMessage {
        content: auth_content.content,
        auth: auth_content.auth,
        membership_tag,
    })
}

/// Verify a `PublicMessage`'s `membership_tag` (if Member) and `FramedContentTBS` signature.
pub fn unprotect_public_message<P: CryptoProvider>(
    suite: CipherSuite,
    msg: &PublicMessage,
    group_context: &GroupContext,
    membership_key: &[u8],
    sender_sig_pk: &[u8],
) -> Result<AuthenticatedContent> {
    if msg.content.content_type() == ContentType::Application {
        return Err(Error::InvalidProposal);
    }
    let tbs = msg
        .content
        .encode_tbs(WireFormat::PublicMessage, Some(group_context))?;
    if matches!(msg.content.sender, Sender::Member(_)) {
        let tag = msg.membership_tag.as_ref().ok_or(Error::InvalidMac)?;
        let mut auth_w = Writer::new();
        msg.auth
            .encode_for(msg.content.content_type(), &mut auth_w)?;
        verify_membership_tag::<P>(suite, membership_key, &tbs, auth_w.as_slice(), tag)?;
    }
    verify_with_label::<P>(
        suite,
        sender_sig_pk,
        b"FramedContentTBS",
        &tbs,
        &msg.auth.signature,
    )?;
    Ok(AuthenticatedContent {
        wire_format: WireFormat::PublicMessage,
        content: msg.content.clone(),
        auth: msg.auth.clone(),
    })
}

/// Encrypt an `AuthenticatedContent` into a `PrivateMessage` (RFC 9420 §6.3.1) WITHOUT mutating
/// `secret_tree` (zero full-tree clone!). Caller commits `PendingSendAdvance` after wire encoding.
#[allow(clippy::too_many_arguments)]
pub fn protect_private_message_peek<P: CryptoProvider>(
    suite: CipherSuite,
    auth_content: &AuthenticatedContent,
    secret_tree: &SecretTree,
    sender_data_secret: &[u8],
    own_leaf: u32,
    padding_len: usize,
    rng: &mut impl CryptoRng,
) -> Result<(PrivateMessage, PendingSendAdvance)> {
    let ct = auth_content.content.content_type();
    let (generation, gk, plan) = secret_tree.peek_send_key::<P>(own_leaf, ct)?;

    let mut reuse_guard = [0u8; 4];
    rng.fill_bytes(&mut reuse_guard);
    let nonce = apply_reuse_guard(gk.nonce.as_array(), &reuse_guard);

    // Pre-size `pt_sw` to exact wire length for Application messages (zero secret reallocations, F-16)
    // and pad to a multiple of `padding_len` bytes (RFC 9420 §15.1, F-27).
    let exact_base_len = match &auth_content.content.body {
        FramedContentBody::Application(data) => Some(
            crate::codec::opaque_wire_len(data.len())
                + crate::codec::opaque_wire_len(auth_content.auth.signature.len()),
        ),
        _ => None,
    };
    let mut pt_sw = if let Some(base_len) = exact_base_len {
        let pad = match padding_len {
            0 => 0,
            block => (block - (base_len % block)) % block,
        };
        SecretWriter::with_capacity(base_len + pad)
    } else {
        SecretWriter::with_capacity(512 + padding_len)
    };
    auth_content.content.body.encode_body(pt_sw.writer())?;
    auth_content.auth.encode_for(ct, pt_sw.writer())?;
    let pad = match padding_len {
        0 => 0,
        block => (block - (pt_sw.len() % block)) % block,
    };
    const ZEROS: [u8; 64] = [0u8; 64];
    let mut rem = pad;
    while rem > 0 {
        let chunk = rem.min(ZEROS.len());
        pt_sw.writer().write_bytes(&ZEROS[..chunk]);
        rem -= chunk;
    }

    let content_aad = encode_private_content_aad(
        &auth_content.content.group_id,
        auth_content.content.epoch,
        ct,
        &auth_content.content.authenticated_data,
    )?;
    let ciphertext = P::aead_seal(
        suite,
        gk.key.as_slice(),
        nonce.as_slice(),
        &content_aad,
        pt_sw.as_slice(),
    )?;

    let sd_gk = SecretTree::sender_data_key_nonce::<P>(suite, sender_data_secret, &ciphertext)?;
    let sd_aad = encode_sender_data_aad(
        &auth_content.content.group_id,
        auth_content.content.epoch,
        ct,
    )?;
    let sd = SenderData {
        leaf_index: own_leaf,
        generation,
        reuse_guard,
    };
    let sd_bytes = sd.to_secret_array();
    let encrypted_sender_data = P::aead_seal(
        suite,
        sd_gk.key.as_slice(),
        sd_gk.nonce.as_slice(),
        &sd_aad,
        sd_bytes.as_slice(),
    )?;

    Ok((
        PrivateMessage {
            group_id: auth_content.content.group_id.clone(),
            epoch: auth_content.content.epoch,
            content_type: ct,
            authenticated_data: auth_content.content.authenticated_data.clone(),
            encrypted_sender_data,
            ciphertext,
        },
        plan,
    ))
}

/// Encrypt an `AuthenticatedContent` into a `PrivateMessage` (RFC 9420 §6.3.1).
/// Consumes one send generation on `own_leaf`.
#[allow(clippy::too_many_arguments)]
pub fn protect_private_message<P: CryptoProvider>(
    suite: CipherSuite,
    auth_content: &AuthenticatedContent,
    secret_tree: &mut SecretTree,
    sender_data_secret: &[u8],
    own_leaf: u32,
    padding_len: usize,
    rng: &mut impl CryptoRng,
) -> Result<PrivateMessage> {
    let (pm, plan) = protect_private_message_peek::<P>(
        suite,
        auth_content,
        secret_tree,
        sender_data_secret,
        own_leaf,
        padding_len,
        rng,
    )?;
    secret_tree.commit_send_key::<P>(plan)?;
    Ok(pm)
}

/// Decrypted + verified PrivateMessage alongside its non-burning `PendingRatchetAdvance`.
pub struct UnprotectedPrivateMessage {
    pub sender_data: SenderData,
    pub auth_content: AuthenticatedContent,
    pub ratchet_plan: PendingRatchetAdvance,
}

/// Validate-first, zero-burn `PrivateMessage` decryption (RFC 9420 §6.3.2):
/// 1. Opens `SenderData` (no ratchet mutation).
/// 2. Peeks sender ratchet key (no ratchet mutation; refuses own-ratchet skipped slots).
/// 3. AEAD-opens ciphertext into a `SecretBytes` buffer.
/// 4. Parses `PrivateMessageContent` and checks **ALL padding bytes are `0x00`** BEFORE
///    signature verification and BEFORE returning the ratchet plan!
/// 5. Verifies `FramedContentTBS` signature against the sender leaf's signature key.
#[allow(clippy::too_many_arguments)]
pub fn unprotect_private_message_peek<P: CryptoProvider>(
    suite: CipherSuite,
    msg: &PrivateMessage,
    group_context: &GroupContext,
    tree: &RatchetTree,
    secret_tree: &SecretTree,
    sender_data_secret: &[u8],
    own_leaf: Option<u32>,
) -> Result<UnprotectedPrivateMessage> {
    unprotect_private_message_peek_with_sig_key::<P>(
        suite,
        msg,
        group_context,
        |leaf_idx| tree.leaf(leaf_idx).map(|n| n.signature_key.as_slice()),
        secret_tree,
        sender_data_secret,
        own_leaf,
    )
}

/// Like `unprotect_private_message_peek`, resolving sender signature keys via a compact lookup
/// callback.
#[allow(clippy::too_many_arguments)]
pub fn unprotect_private_message_peek_with_sig_key<'a, P: CryptoProvider>(
    suite: CipherSuite,
    msg: &PrivateMessage,
    group_context: &GroupContext,
    sig_key_lookup: impl Fn(u32) -> Option<&'a [u8]>,
    secret_tree: &SecretTree,
    sender_data_secret: &[u8],
    own_leaf: Option<u32>,
) -> Result<UnprotectedPrivateMessage> {
    unprotect_private_message_peek_fast::<P>(
        suite,
        msg,
        &group_context.group_id,
        group_context.epoch,
        None,
        Some(group_context),
        sig_key_lookup,
        secret_tree,
        sender_data_secret,
        own_leaf,
    )
}

/// Fast-path `unprotect_private_message_peek` reusing pre-encoded `group_context_bytes`.
#[allow(clippy::too_many_arguments)]
pub fn unprotect_private_message_peek_fast<'a, P: CryptoProvider>(
    suite: CipherSuite,
    msg: &PrivateMessage,
    expected_group_id: &[u8],
    expected_epoch: u64,
    group_context_bytes: Option<&[u8]>,
    group_context: Option<&GroupContext>,
    sig_key_lookup: impl Fn(u32) -> Option<&'a [u8]>,
    secret_tree: &SecretTree,
    sender_data_secret: &[u8],
    own_leaf: Option<u32>,
) -> Result<UnprotectedPrivateMessage> {
    if msg.group_id != expected_group_id {
        return Err(Error::GroupIdMismatch);
    }
    if msg.epoch != expected_epoch {
        return Err(Error::InvalidEpoch);
    }

    // 1. Decrypt SenderData
    let sd_gk =
        SecretTree::sender_data_key_nonce::<P>(suite, sender_data_secret, &msg.ciphertext)?;
    let sd_aad = encode_sender_data_aad(&msg.group_id, msg.epoch, msg.content_type)?;
    let mut sd_bytes = P::aead_open(
        suite,
        sd_gk.key.as_slice(),
        sd_gk.nonce.as_slice(),
        &sd_aad,
        &msg.encrypted_sender_data,
    )?;
    let sender_data_res = SenderData::from_bytes(&sd_bytes);
    sd_bytes.zeroize();
    let sender_data = sender_data_res?;

    // Check sender leaf exists BEFORE peeking ratchet
    let sender_sig_pk = sig_key_lookup(sender_data.leaf_index).ok_or(Error::InvalidSender)?;

    // 2. Peek ratchet key without mutating SecretTree
    let (gk, ratchet_plan) = secret_tree.peek_receive_key::<P>(
        sender_data.leaf_index,
        own_leaf,
        msg.content_type,
        sender_data.generation,
    )?;

    // 3. AEAD-open content into a zeroizing buffer so plaintext is wiped on EVERY return path
    let nonce = apply_reuse_guard(gk.nonce.as_array(), &sender_data.reuse_guard);
    let content_aad = encode_private_content_aad(
        &msg.group_id,
        msg.epoch,
        msg.content_type,
        &msg.authenticated_data,
    )?;
    let plaintext = SecretBytes::new(P::aead_open(
        suite,
        gk.key.as_slice(),
        nonce.as_slice(),
        &content_aad,
        &msg.ciphertext,
    )?);

    // 4. Decode PrivateMessageContent and CHECK NONZERO PADDING BEFORE SIGNATURE VERIFICATION
    // Branchless OR-fold + constant-time zero check (F-32); wipe Application plaintext on error (F-16)!
    let mut r = Reader::new(plaintext.as_slice());
    let mut body = FramedContentBody::decode_body(msg.content_type, &mut r)?;
    let auth = match FramedContentAuthData::decode_for(msg.content_type, &mut r) {
        Ok(a) => a,
        Err(e) => {
            if let FramedContentBody::Application(ref mut app) = body {
                app.zeroize();
            }
            return Err(e);
        }
    };
    let mut pad_acc = 0u8;
    for &b in r.rest() {
        pad_acc |= b;
    }
    if !ct_eq(&[pad_acc], &[0u8]) {
        if let FramedContentBody::Application(ref mut app) = body {
            app.zeroize();
        }
        return Err(Error::NonzeroPadding);
    }

    // 5. Verify FramedContentTBS signature using zeroized `SecretBytes` TBS buffer (F-16)
    let mut content = FramedContent {
        group_id: msg.group_id.clone(),
        epoch: msg.epoch,
        sender: Sender::Member(sender_data.leaf_index),
        authenticated_data: msg.authenticated_data.clone(),
        body,
    };
    let tbs_res = if let Some(gc_b) = group_context_bytes {
        content.encode_tbs_secret_with_gc_bytes(WireFormat::PrivateMessage, Some(gc_b))
    } else {
        content.encode_tbs_secret(WireFormat::PrivateMessage, group_context)
    };
    let tbs = match tbs_res {
        Ok(t) => t,
        Err(e) => {
            if let FramedContentBody::Application(ref mut app) = content.body {
                app.zeroize();
            }
            return Err(e);
        }
    };
    if let Err(e) = verify_with_label::<P>(
        suite,
        sender_sig_pk,
        b"FramedContentTBS",
        tbs.as_slice(),
        &auth.signature,
    ) {
        if let FramedContentBody::Application(ref mut app) = content.body {
            app.zeroize();
        }
        return Err(e);
    }

    Ok(UnprotectedPrivateMessage {
        sender_data,
        auth_content: AuthenticatedContent {
            wire_format: WireFormat::PrivateMessage,
            content,
            auth,
        },
        ratchet_plan,
    })
}
