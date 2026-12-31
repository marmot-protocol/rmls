//! Snapshot v2 zero-reallocation secret-bearing sub-encoders & `O(N)` DFS decoders
//! (`ActiveEpochSecrets`, `SecretTree`, `Ratchet`).
//! Eliminates all unzeroized `Writer::write_sub` temporary buffers by computing exact wire
//! lengths upfront and writing directly into the caller's single pre-sized `SecretWriter`.

use zeroize::Zeroize as _;

use crate::codec::{Reader, Writer, opaque_wire_len, varint_len};
use crate::key_schedule::ActiveEpochSecrets;
use crate::secret_tree::{GenerationKey, Ratchet, RatchetLimits, SecretTree};
use crate::tree_math;
use crate::types::{CipherSuite, Error, Result, SecretArray, SecretBytes};

use super::MAX_SNAPSHOT_BYTES;

pub(crate) fn active_epoch_secrets_wire_len(es: &ActiveEpochSecrets) -> usize {
    opaque_wire_len(es.sender_data_secret.len())
        + opaque_wire_len(es.exporter_secret.len())
        + opaque_wire_len(es.epoch_authenticator.len())
        + opaque_wire_len(es.external_secret.len())
        + opaque_wire_len(es.confirmation_key.len())
        + opaque_wire_len(es.membership_key.len())
        + opaque_wire_len(es.resumption_psk.len())
        + opaque_wire_len(es.init_secret.len())
}

pub(crate) fn encode_active_epoch_secrets_into(
    w: &mut Writer,
    es: &ActiveEpochSecrets,
) -> Result<()> {
    w.write_opaque(es.sender_data_secret.as_slice())?;
    w.write_opaque(es.exporter_secret.as_slice())?;
    w.write_opaque(es.epoch_authenticator.as_slice())?;
    w.write_opaque(es.external_secret.as_slice())?;
    w.write_opaque(es.confirmation_key.as_slice())?;
    w.write_opaque(es.membership_key.as_slice())?;
    w.write_opaque(es.resumption_psk.as_slice())?;
    w.write_opaque(es.init_secret.as_slice())
}

pub(crate) fn decode_active_epoch_secrets(
    suite: CipherSuite,
    bytes: &[u8],
) -> Result<ActiveEpochSecrets> {
    let nh = suite.hash_len();
    let mut r = Reader::new(bytes);
    let mut read_sec = || -> Result<SecretBytes> {
        let s = r.read_opaque_slice()?;
        if s.len() != nh {
            return Err(Error::InvalidSnapshot);
        }
        Ok(SecretBytes::from_slice(s))
    };
    let es = ActiveEpochSecrets {
        sender_data_secret: read_sec()?,
        exporter_secret: read_sec()?,
        epoch_authenticator: read_sec()?,
        external_secret: read_sec()?,
        confirmation_key: read_sec()?,
        membership_key: read_sec()?,
        resumption_psk: read_sec()?,
        init_secret: read_sec()?,
    };
    r.finish()?;
    Ok(es)
}

fn ratchet_skipped_body_len(rat: &Ratchet) -> usize {
    rat.skipped
        .iter()
        .map(|(_, gk)| 4 + opaque_wire_len(gk.key.len()) + 12)
        .sum()
}

fn ratchet_wire_len(r: &Option<Ratchet>) -> usize {
    match r {
        None => 1,
        Some(rat) => {
            let skip_body = ratchet_skipped_body_len(rat);
            1 + 4 + opaque_wire_len(rat.secret.len()) + varint_len(skip_body) + skip_body
        }
    }
}

fn encode_ratchet_into(w: &mut Writer, r: &Option<Ratchet>) -> Result<()> {
    match r {
        None => {
            w.write_u8(0);
            Ok(())
        }
        Some(rat) => {
            w.write_u8(1);
            w.write_u32(rat.generation);
            w.write_opaque(rat.secret.as_slice())?;
            let skip_body = ratchet_skipped_body_len(rat);
            w.write_varint(skip_body)?;
            for (g, gk) in &rat.skipped {
                w.write_u32(*g);
                w.write_opaque(gk.key.as_slice())?;
                w.write_bytes(gk.nonce.as_slice());
            }
            Ok(())
        }
    }
}

fn decode_ratchet(
    r: &mut Reader<'_>,
    suite: CipherSuite,
    is_own: bool,
    max_skipped: usize,
) -> Result<Option<Ratchet>> {
    let nh = suite.hash_len();
    let key_len = suite.aead_key_len();
    r.read_option(|sr| {
        let generation = sr.read_u32()?;
        let sec_slice = sr.read_opaque_slice()?;
        if sec_slice.len() != nh {
            return Err(Error::InvalidSnapshot);
        }
        let mut sub = sr.read_sub_reader()?;
        let mut skipped: Vec<(u32, GenerationKey)> = Vec::new();
        let mut prev_g: Option<u32> = None;
        while !sub.is_empty() {
            let g = sub.read_u32()?;
            let k_slice = sub.read_opaque_slice()?;
            if k_slice.len() != key_len {
                return Err(Error::InvalidSnapshot);
            }
            let mut n_arr = sub.read_fixed::<12>()?;
            let nonce = Box::new(SecretArray::<12>::from_slice(&n_arr)?);
            n_arr.zeroize();
            if is_own || g >= generation {
                return Err(Error::NonCanonicalSnapshotSlot);
            }
            if let Some(pg) = prev_g
                && g <= pg
            {
                return Err(Error::NonCanonicalSnapshotSlot);
            }
            prev_g = Some(g);
            if skipped.len() >= max_skipped {
                return Err(Error::NonCanonicalSnapshotSlot);
            }
            skipped.push((
                g,
                GenerationKey {
                    key: SecretBytes::from_slice(k_slice),
                    nonce,
                },
            ));
        }
        Ok(Ratchet {
            generation,
            secret: SecretBytes::from_slice(sec_slice),
            skipped,
        })
    })
}

fn secret_tree_section_lens(st: &SecretTree) -> (usize, usize, usize) {
    let nodes_body: usize = st
        .nodes
        .iter()
        .map(|opt| match opt {
            None => 1,
            Some(s) => 1 + opaque_wire_len(s.len()),
        })
        .sum();
    let hs_body: usize = st.handshake.iter().map(ratchet_wire_len).sum();
    let app_body: usize = st.application.iter().map(ratchet_wire_len).sum();
    (nodes_body, hs_body, app_body)
}

pub(crate) fn secret_tree_wire_len(st: &SecretTree) -> usize {
    let (nodes_body, hs_body, app_body) = secret_tree_section_lens(st);
    4 + opaque_wire_len(nodes_body) + opaque_wire_len(hs_body) + opaque_wire_len(app_body)
}

pub(crate) fn encode_secret_tree_into(w: &mut Writer, st: &SecretTree) -> Result<()> {
    let (nodes_body, hs_body, app_body) = secret_tree_section_lens(st);
    w.write_u32(st.n_leaves);
    w.write_varint(nodes_body)?;
    for opt in &st.nodes {
        match opt {
            None => w.write_u8(0),
            Some(s) => {
                w.write_u8(1);
                w.write_opaque(s.as_slice())?;
            }
        }
    }
    w.write_varint(hs_body)?;
    for opt in &st.handshake {
        encode_ratchet_into(w, opt)?;
    }
    w.write_varint(app_body)?;
    for opt in &st.application {
        encode_ratchet_into(w, opt)?;
    }
    Ok(())
}

/// `O(N)` zero-allocation DFS verifying SecretTree forward-secrecy erasure & no half-init leaves.
fn verify_secret_tree_dfs(
    nodes: &[Option<SecretBytes>],
    handshake: &[Option<Ratchet>],
    application: &[Option<Ratchet>],
    x: u32,
    n_leaves: u32,
    ancestor_has_secret: bool,
) -> Result<()> {
    let here = nodes[x as usize].is_some();
    if here && ancestor_has_secret {
        return Err(Error::NonCanonicalSnapshotSlot);
    }
    let seen = ancestor_has_secret || here;
    if tree_math::is_leaf(x) {
        let li = (x / 2) as usize;
        let has_hs = handshake[li].is_some();
        let has_app = application[li].is_some();
        if has_hs != has_app || has_hs == seen {
            return Err(Error::NonCanonicalSnapshotSlot);
        }
        Ok(())
    } else {
        let l = tree_math::left(x)?;
        let r = tree_math::right(x, n_leaves)?;
        verify_secret_tree_dfs(nodes, handshake, application, l, n_leaves, seen)?;
        verify_secret_tree_dfs(nodes, handshake, application, r, n_leaves, seen)
    }
}

pub(crate) fn decode_secret_tree(
    suite: CipherSuite,
    bytes: &[u8],
    expected_n_leaves: u32,
    own_leaf: u32,
    limits: RatchetLimits,
) -> Result<SecretTree> {
    let nh = suite.hash_len();
    let mut r = Reader::new(bytes);
    let n_leaves = r.read_u32()?;
    // Enforce bounds BEFORE computing node_width or allocating Vec::with_capacity!
    if n_leaves == 0
        || n_leaves > tree_math::MAX_LEAVES
        || !n_leaves.is_power_of_two()
        || n_leaves != expected_n_leaves
    {
        return Err(Error::InvalidSnapshot);
    }
    let width = tree_math::node_width(n_leaves)? as usize;

    let mut nodes_sub = r.read_sub_reader_bounded(MAX_SNAPSHOT_BYTES)?;
    let mut nodes = Vec::with_capacity(width);
    while !nodes_sub.is_empty() {
        if nodes.len() >= width {
            return Err(Error::InvalidSnapshot);
        }
        let opt = nodes_sub.read_option(|sr| {
            let s = sr.read_opaque_slice()?;
            if s.len() != nh {
                return Err(Error::InvalidSnapshot);
            }
            Ok(SecretBytes::from_slice(s))
        })?;
        nodes.push(opt);
    }
    if nodes.len() != width {
        return Err(Error::InvalidSnapshot);
    }

    let mut hs_sub = r.read_sub_reader_bounded(MAX_SNAPSHOT_BYTES)?;
    let mut handshake = Vec::with_capacity(n_leaves as usize);
    let mut idx = 0u32;
    while !hs_sub.is_empty() {
        if handshake.len() >= n_leaves as usize {
            return Err(Error::InvalidSnapshot);
        }
        handshake.push(decode_ratchet(
            &mut hs_sub,
            suite,
            idx == own_leaf,
            limits.max_skipped_keys,
        )?);
        idx += 1;
    }
    if handshake.len() != n_leaves as usize {
        return Err(Error::InvalidSnapshot);
    }

    let mut app_sub = r.read_sub_reader_bounded(MAX_SNAPSHOT_BYTES)?;
    let mut application = Vec::with_capacity(n_leaves as usize);
    idx = 0;
    while !app_sub.is_empty() {
        if application.len() >= n_leaves as usize {
            return Err(Error::InvalidSnapshot);
        }
        application.push(decode_ratchet(
            &mut app_sub,
            suite,
            idx == own_leaf,
            limits.max_skipped_keys,
        )?);
        idx += 1;
    }
    if application.len() != n_leaves as usize {
        return Err(Error::InvalidSnapshot);
    }
    r.finish()?;

    // O(N) zero-allocation DFS invariant verification!
    let root = tree_math::root(n_leaves)?;
    verify_secret_tree_dfs(&nodes, &handshake, &application, root, n_leaves, false)?;

    Ok(SecretTree {
        suite,
        n_leaves,
        nodes,
        handshake,
        application,
        limits,
    })
}
