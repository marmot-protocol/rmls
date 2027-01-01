//! RFC 9420 §9 Secret Tree, Forward-Secrecy Ratchets, and Non-Burning Skipped-Key Cache.
//! Enforces:
//! - True forward secrecy: skipped slots store ONLY `(generation, key, nonce)`, NEVER the chain secret!
//! - Own-ratchet skipped/receive refusal (`OwnRatchetSkippedSlotForbidden`).
//! - Non-burning peek (`peek_receive_key`) + base-generation-bound commit (`commit_receive_key`).

use crate::crypto::{CryptoProvider, expand_with_label};
use crate::tree_math;
use crate::types::{CipherSuite, ContentType, Error, Result, SecretArray, SecretBytes};

/// Default limits for forward generation gaps and skipped key retention.
pub const DEFAULT_MAX_FORWARD_APP: u32 = 1000;
pub const DEFAULT_MAX_FORWARD_HANDSHAKE: u32 = 64;
pub const DEFAULT_MAX_SKIPPED_KEYS: usize = 16;

/// Limits governing secret-tree ratchet advancement and out-of-order retention.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RatchetLimits {
    pub max_forward_app: u32,
    pub max_forward_handshake: u32,
    pub max_skipped_keys: usize,
}

impl Default for RatchetLimits {
    fn default() -> Self {
        Self {
            max_forward_app: DEFAULT_MAX_FORWARD_APP,
            max_forward_handshake: DEFAULT_MAX_FORWARD_HANDSHAKE,
            max_skipped_keys: DEFAULT_MAX_SKIPPED_KEYS,
        }
    }
}

/// Derived AEAD `(key, nonce)` for a single `(leaf, content_type, generation)`.
/// Nonce is heap-boxed so `Vec` growth in `Ratchet.skipped` never leaves secret copies in freed memory.
#[derive(Clone)]
pub struct GenerationKey {
    pub key: SecretBytes,
    pub nonce: Box<SecretArray<12>>,
}

/// Single sender ratchet (handshake or application) with forward-secure skipped `(gen, key, nonce)`.
#[derive(Clone)]
pub struct Ratchet {
    pub generation: u32,
    pub secret: SecretBytes,
    /// Skipped `(generation, GenerationKey)` pairs — NEVER stores chain secrets!
    pub skipped: Vec<(u32, GenerationKey)>,
}

/// Prepared non-burning outbound ratchet advance for `own_leaf`.
/// Call `commit_send_key` ONLY after AEAD sealing & wire encoding succeed!
#[derive(Clone)]
pub struct PendingSendAdvance {
    pub own_leaf: u32,
    pub is_handshake: bool,
    pub expected_generation: u32,
    pub new_generation: u32,
    pub new_secret: SecretBytes,
}

/// Prepared non-burning ratchet access plan. Call `commit_receive_key` ONLY after AEAD, padding,
/// and signature checks pass. Bound to `expected_base_generation` so stale plans cannot rewind state.
#[derive(Clone)]
pub struct PendingRatchetAdvance {
    pub leaf: u32,
    pub is_handshake: bool,
    pub generation: u32,
    pub expected_base_generation: u32,
    pub from_skipped_index: Option<usize>,
    pub new_generation: u32,
    pub new_secret: Option<SecretBytes>,
    pub newly_skipped: Vec<(u32, GenerationKey)>,
}

/// RFC 9420 §9.1 `DeriveTreeSecret(Secret, Label, Generation, Length)`.
pub fn derive_tree_secret<P: CryptoProvider>(
    suite: CipherSuite,
    secret: &[u8],
    label: &[u8],
    generation: u32,
    length: usize,
) -> Result<SecretBytes> {
    expand_with_label::<P>(suite, secret, label, &generation.to_be_bytes(), length)
}

/// Derive AEAD `(key, nonce)` from a ratchet secret at `generation`.
pub fn ratchet_key_nonce<P: CryptoProvider>(
    suite: CipherSuite,
    secret: &[u8],
    generation: u32,
) -> Result<GenerationKey> {
    let key = derive_tree_secret::<P>(suite, secret, b"key", generation, suite.aead_key_len())?;
    let nonce_bytes = derive_tree_secret::<P>(suite, secret, b"nonce", generation, 12)?;
    let nonce = Box::new(SecretArray::<12>::from_slice(nonce_bytes.as_slice())?);
    Ok(GenerationKey { key, nonce })
}

/// Advance a ratchet secret by one generation (`DeriveTreeSecret(s, "secret", gen, Nh)`).
pub fn ratchet_next_secret<P: CryptoProvider>(
    suite: CipherSuite,
    secret: &[u8],
    generation: u32,
) -> Result<SecretBytes> {
    derive_tree_secret::<P>(suite, secret, b"secret", generation, suite.hash_len())
}

/// Validate `SecretTree::new` parameters across all `u32`/`usize` inputs and return `(width, root)`.
#[inline]
pub(crate) fn validate_secret_tree_params(
    suite: CipherSuite,
    n_leaves: u32,
    secret_len: usize,
) -> Result<(usize, usize)> {
    if n_leaves == 0 || n_leaves > tree_math::MAX_LEAVES {
        return Err(Error::InvalidTreeSize);
    }
    if secret_len != suite.hash_len() {
        return Err(Error::InvalidKeyLength);
    }
    let width = tree_math::node_width(n_leaves)? as usize;
    let root = tree_math::root(n_leaves)? as usize;
    Ok((width, root))
}

/// Validate outbound send leaf bounds and generation increment without overflow.
#[inline]
pub(crate) fn validate_send_generation(
    n_leaves: u32,
    own_leaf: u32,
    generation: u32,
) -> Result<u32> {
    if own_leaf >= n_leaves {
        return Err(Error::NodeOutOfBounds);
    }
    generation
        .checked_add(1)
        .ok_or(Error::GenerationOutOfRange)
}

/// Validate receive-side `(sender_leaf, own_leaf)` bounds against `n_leaves`.
#[inline]
pub(crate) fn validate_receive_sender(
    n_leaves: u32,
    sender_leaf: u32,
    own_leaf: Option<u32>,
) -> Result<()> {
    if sender_leaf >= n_leaves {
        return Err(Error::NodeOutOfBounds);
    }
    if own_leaf == Some(sender_leaf) {
        return Err(Error::OwnRatchetSkippedSlotForbidden);
    }
    Ok(())
}

/// Validate forward receive `generation >= current_generation` against `limits` and return
/// `(next_gen, retain_from)` without overflow or `usize -> u32` truncation.
#[inline]
pub(crate) fn plan_forward_receive(
    current_generation: u32,
    generation: u32,
    is_handshake: bool,
    limits: RatchetLimits,
) -> Result<(u32, u32)> {
    let gap = generation
        .checked_sub(current_generation)
        .ok_or(Error::GenerationAlreadyConsumed)?;
    let max_gap = if is_handshake {
        limits.max_forward_handshake
    } else {
        limits.max_forward_app
    };
    if gap > max_gap {
        return Err(Error::GenerationOutOfRange);
    }
    let next_gen = generation
        .checked_add(1)
        .ok_or(Error::GenerationOutOfRange)?;
    let max_skip_u32 = u32::try_from(limits.max_skipped_keys).unwrap_or(u32::MAX);
    let retain_from = generation.saturating_sub(max_skip_u32);
    Ok((next_gen, retain_from))
}

/// Secret tree storing lazy intermediate node secrets and per-leaf handshake/application ratchets.
#[derive(Clone)]
pub struct SecretTree {
    pub suite: CipherSuite,
    pub n_leaves: u32,
    pub nodes: Vec<Option<SecretBytes>>,
    pub handshake: Vec<Option<Ratchet>>,
    pub application: Vec<Option<Ratchet>>,
    pub limits: RatchetLimits,
}

impl SecretTree {
    /// Create a fresh RFC 9420 §9 SecretTree rooted at `encryption_secret`.
    pub fn new(
        suite: CipherSuite,
        encryption_secret: SecretBytes,
        n_leaves: u32,
        limits: RatchetLimits,
    ) -> Result<Self> {
        let (width, root) =
            validate_secret_tree_params(suite, n_leaves, encryption_secret.len())?;
        let mut nodes = vec![None; width];
        nodes[root] = Some(encryption_secret);
        Ok(Self {
            suite,
            n_leaves,
            nodes,
            handshake: vec![None; n_leaves as usize],
            application: vec![None; n_leaves as usize],
            limits,
        })
    }

    fn derive_leaf_secret_readonly<P: CryptoProvider>(&self, leaf: u32) -> Result<SecretBytes> {
        if leaf >= self.n_leaves {
            return Err(Error::NodeOutOfBounds);
        }
        let leaf_node = tree_math::leaf_to_node(leaf)?;
        if let Some(s) = self.nodes.get(leaf_node as usize).and_then(|o| o.as_ref()) {
            return Ok(s.clone());
        }
        let mut path = tree_math::direct_path(leaf_node, self.n_leaves)?;
        path.insert(0, leaf_node);
        let mut anc_idx = None;
        for (i, &node) in path.iter().enumerate() {
            if self.nodes.get(node as usize).and_then(|o| o.as_ref()).is_some() {
                anc_idx = Some(i);
                break;
            }
        }
        let mut i = anc_idx.ok_or(Error::GenerationAlreadyConsumed)?;
        let mut cur = self.nodes[path[i] as usize]
            .as_ref()
            .ok_or(Error::GenerationAlreadyConsumed)?
            .clone();
        let nh = self.suite.hash_len();
        while i > 0 {
            let parent_node = path[i];
            let child_node = path[i - 1];
            let dir = if child_node < parent_node {
                b"left".as_slice()
            } else {
                b"right".as_slice()
            };
            cur = expand_with_label::<P>(self.suite, cur.as_slice(), b"tree", dir, nh)?;
            i -= 1;
        }
        Ok(cur)
    }

    /// Lazily populate both handshake and application ratchets for `leaf`, erasing consumed
    /// interior node secrets along the way for forward secrecy.
    pub fn ensure_leaf_ratchets<P: CryptoProvider>(&mut self, leaf: u32) -> Result<()> {
        if leaf >= self.n_leaves {
            return Err(Error::NodeOutOfBounds);
        }
        let li = leaf as usize;
        if self.handshake[li].is_some() && self.application[li].is_some() {
            return Ok(());
        }
        if self.handshake[li].is_some() || self.application[li].is_some() {
            return Err(Error::InvalidSnapshot);
        }
        let leaf_node = tree_math::leaf_to_node(leaf)?;
        let mut path = tree_math::direct_path(leaf_node, self.n_leaves)?;
        path.insert(0, leaf_node);

        let mut anc_idx = None;
        for (i, &node) in path.iter().enumerate() {
            if self.nodes[node as usize].is_some() {
                anc_idx = Some(i);
                break;
            }
        }
        let mut i = anc_idx.ok_or(Error::GenerationAlreadyConsumed)?;
        let nh = self.suite.hash_len();
        while i > 0 {
            let parent_node = path[i];
            let left_node = tree_math::left(parent_node)? as usize;
            let right_node = tree_math::right(parent_node, self.n_leaves)? as usize;
            // Derive BOTH child secrets BEFORE `.take()` so a fallible KDF never loses the parent!
            let (left_sec, right_sec) = {
                let parent_secret = self.nodes[parent_node as usize]
                    .as_ref()
                    .ok_or(Error::GenerationAlreadyConsumed)?;
                let l = expand_with_label::<P>(
                    self.suite,
                    parent_secret.as_slice(),
                    b"tree",
                    b"left",
                    nh,
                )?;
                let r = expand_with_label::<P>(
                    self.suite,
                    parent_secret.as_slice(),
                    b"tree",
                    b"right",
                    nh,
                )?;
                (l, r)
            };
            let _erased_parent = self.nodes[parent_node as usize].take();
            self.nodes[left_node] = Some(left_sec);
            self.nodes[right_node] = Some(right_sec);
            i -= 1;
        }
        // Derive BOTH handshake and application root secrets BEFORE `.take()` on the leaf secret!
        let (hs_sec, app_sec) = {
            let leaf_sec = self.nodes[leaf_node as usize]
                .as_ref()
                .ok_or(Error::GenerationAlreadyConsumed)?;
            let hs = expand_with_label::<P>(self.suite, leaf_sec.as_slice(), b"handshake", &[], nh)?;
            let app =
                expand_with_label::<P>(self.suite, leaf_sec.as_slice(), b"application", &[], nh)?;
            (hs, app)
        };
        let _erased_leaf = self.nodes[leaf_node as usize].take();
        self.handshake[li] = Some(Ratchet {
            generation: 0,
            secret: hs_sec,
            skipped: Vec::new(),
        });
        self.application[li] = Some(Ratchet {
            generation: 0,
            secret: app_sec,
            skipped: Vec::new(),
        });
        Ok(())
    }

    /// Peek the next outbound `(generation, GenerationKey, PendingSendAdvance)` for `own_leaf`
    /// WITHOUT cloning the full `SecretTree` or mutating `self`.
    pub fn peek_send_key<P: CryptoProvider>(
        &self,
        own_leaf: u32,
        content_type: ContentType,
    ) -> Result<(u32, GenerationKey, PendingSendAdvance)> {
        if own_leaf >= self.n_leaves {
            return Err(Error::NodeOutOfBounds);
        }
        let is_handshake = !matches!(content_type, ContentType::Application);
        let existing = if is_handshake {
            self.handshake[own_leaf as usize].as_ref()
        } else {
            self.application[own_leaf as usize].as_ref()
        };
        let (generation, cur_secret) = if let Some(r) = existing {
            (r.generation, r.secret.clone())
        } else {
            let leaf_sec = self.derive_leaf_secret_readonly::<P>(own_leaf)?;
            let label = if is_handshake {
                b"handshake".as_slice()
            } else {
                b"application".as_slice()
            };
            let sec = expand_with_label::<P>(
                self.suite,
                leaf_sec.as_slice(),
                label,
                &[],
                self.suite.hash_len(),
            )?;
            (0u32, sec)
        };
        let next_gen = validate_send_generation(self.n_leaves, own_leaf, generation)?;
        let gk = ratchet_key_nonce::<P>(self.suite, cur_secret.as_slice(), generation)?;
        let next_secret = ratchet_next_secret::<P>(self.suite, cur_secret.as_slice(), generation)?;
        let plan = PendingSendAdvance {
            own_leaf,
            is_handshake,
            expected_generation: generation,
            new_generation: next_gen,
            new_secret: next_secret,
        };
        Ok((generation, gk, plan))
    }

    /// Commit a previously peeked outbound send ratchet advance on `own_leaf`.
    pub fn commit_send_key<P: CryptoProvider>(&mut self, plan: PendingSendAdvance) -> Result<()> {
        self.ensure_leaf_ratchets::<P>(plan.own_leaf)?;
        let slot = if plan.is_handshake {
            &mut self.handshake[plan.own_leaf as usize]
        } else {
            &mut self.application[plan.own_leaf as usize]
        };
        let ratchet = slot.as_mut().ok_or(Error::GenerationAlreadyConsumed)?;
        if ratchet.generation != plan.expected_generation
            || plan.expected_generation.checked_add(1) != Some(plan.new_generation)
        {
            return Err(Error::GenerationAlreadyConsumed);
        }
        ratchet.secret = plan.new_secret;
        ratchet.generation = plan.new_generation;
        Ok(())
    }

    /// Take the next outbound `(generation, key, nonce)` for sending on `own_leaf`.
    pub fn next_send_key<P: CryptoProvider>(
        &mut self,
        own_leaf: u32,
        content_type: ContentType,
    ) -> Result<(u32, GenerationKey)> {
        self.ensure_leaf_ratchets::<P>(own_leaf)?;
        let slot = match content_type {
            ContentType::Application => &mut self.application[own_leaf as usize],
            ContentType::Proposal | ContentType::Commit => &mut self.handshake[own_leaf as usize],
        };
        let ratchet = slot.as_mut().ok_or(Error::GenerationAlreadyConsumed)?;
        let generation = ratchet.generation;
        let next_gen = validate_send_generation(self.n_leaves, own_leaf, generation)?;
        let gk = ratchet_key_nonce::<P>(self.suite, ratchet.secret.as_slice(), generation)?;
        let next_secret = ratchet_next_secret::<P>(self.suite, ratchet.secret.as_slice(), generation)?;
        ratchet.secret = next_secret;
        ratchet.generation = next_gen;
        Ok((generation, gk))
    }

    /// Peek decryption `(GenerationKey, PendingRatchetAdvance)` WITHOUT mutating `self`.
    /// Unconditionally refuses `own_leaf` receive attempts (`OwnRatchetSkippedSlotForbidden`).
    pub fn peek_receive_key<P: CryptoProvider>(
        &self,
        sender_leaf: u32,
        own_leaf: Option<u32>,
        content_type: ContentType,
        generation: u32,
    ) -> Result<(GenerationKey, PendingRatchetAdvance)> {
        validate_receive_sender(self.n_leaves, sender_leaf, own_leaf)?;
        let is_handshake = !matches!(content_type, ContentType::Application);

        let base_ratchet_owned;
        let ratchet: &Ratchet = if let Some(r) = if is_handshake {
            self.handshake[sender_leaf as usize].as_ref()
        } else {
            self.application[sender_leaf as usize].as_ref()
        } {
            r
        } else {
            let leaf_sec = self.derive_leaf_secret_readonly::<P>(sender_leaf)?;
            let label = if is_handshake {
                b"handshake".as_slice()
            } else {
                b"application".as_slice()
            };
            let sec = expand_with_label::<P>(
                self.suite,
                leaf_sec.as_slice(),
                label,
                &[],
                self.suite.hash_len(),
            )?;
            base_ratchet_owned = Ratchet {
                generation: 0,
                secret: sec,
                skipped: Vec::new(),
            };
            &base_ratchet_owned
        };

        if generation < ratchet.generation {
            if let Some((idx, (_, gk))) = ratchet
                .skipped
                .iter()
                .enumerate()
                .find(|(_, (g, _))| *g == generation)
            {
                let plan = PendingRatchetAdvance {
                    leaf: sender_leaf,
                    is_handshake,
                    generation,
                    expected_base_generation: ratchet.generation,
                    from_skipped_index: Some(idx),
                    new_generation: ratchet.generation,
                    new_secret: None,
                    newly_skipped: Vec::new(),
                };
                return Ok((gk.clone(), plan));
            }
            return Err(Error::GenerationAlreadyConsumed);
        }

        let (next_gen, retain_from) =
            plan_forward_receive(ratchet.generation, generation, is_handshake, self.limits)?;

        // Derive ONLY `(key, nonce)` for skipped generations (and retain at most tail `max_skipped_keys`)
        let mut cur_gen = ratchet.generation;
        let mut cur_sec = ratchet.secret.clone();
        let mut newly_skipped = Vec::new();
        while cur_gen < generation {
            if self.limits.max_skipped_keys > 0 && cur_gen >= retain_from {
                let skipped_gk = ratchet_key_nonce::<P>(self.suite, cur_sec.as_slice(), cur_gen)?;
                newly_skipped.push((cur_gen, skipped_gk));
            }
            cur_sec = ratchet_next_secret::<P>(self.suite, cur_sec.as_slice(), cur_gen)?;
            cur_gen += 1;
        }
        let gk = ratchet_key_nonce::<P>(self.suite, cur_sec.as_slice(), generation)?;
        let next_sec = ratchet_next_secret::<P>(self.suite, cur_sec.as_slice(), generation)?;

        let plan = PendingRatchetAdvance {
            leaf: sender_leaf,
            is_handshake,
            generation,
            expected_base_generation: ratchet.generation,
            from_skipped_index: None,
            new_generation: next_gen,
            new_secret: Some(next_sec),
            newly_skipped,
        };
        Ok((gk, plan))
    }

    /// Apply a previously peeked `PendingRatchetAdvance` AFTER AEAD, NonzeroPadding,
    /// and signature verification have all succeeded.
    /// Verifies `ratchet.generation == plan.expected_base_generation` so stale plans are rejected.
    pub fn commit_receive_key<P: CryptoProvider>(
        &mut self,
        plan: PendingRatchetAdvance,
    ) -> Result<()> {
        self.ensure_leaf_ratchets::<P>(plan.leaf)?;
        let ratchet = if plan.is_handshake {
            self.handshake[plan.leaf as usize]
                .as_mut()
                .ok_or(Error::GenerationAlreadyConsumed)?
        } else {
            self.application[plan.leaf as usize]
                .as_mut()
                .ok_or(Error::GenerationAlreadyConsumed)?
        };
        if let Some(idx) = plan.from_skipped_index {
            if idx < ratchet.skipped.len() && ratchet.skipped[idx].0 == plan.generation {
                ratchet.skipped.remove(idx);
                return Ok(());
            }
            return Err(Error::GenerationAlreadyConsumed);
        }
        if ratchet.generation != plan.expected_base_generation {
            return Err(Error::GenerationAlreadyConsumed);
        }
        if let Some(new_secret) = plan.new_secret {
            ratchet.skipped.extend(plan.newly_skipped);
            if ratchet.skipped.len() > self.limits.max_skipped_keys {
                let excess = ratchet.skipped.len() - self.limits.max_skipped_keys;
                ratchet.skipped.drain(..excess);
            }
            ratchet.generation = plan.new_generation;
            ratchet.secret = new_secret;
        }
        Ok(())
    }

    /// Compute the deterministic RFC 9420 §9.2 `sender_data` key and nonce from ciphertext sample.
    pub fn sender_data_key_nonce<P: CryptoProvider>(
        suite: CipherSuite,
        sender_data_secret: &[u8],
        ciphertext: &[u8],
    ) -> Result<GenerationKey> {
        let sample_len = suite.hash_len().min(ciphertext.len());
        let sample = &ciphertext[..sample_len];
        let key = expand_with_label::<P>(
            suite,
            sender_data_secret,
            b"key",
            sample,
            suite.aead_key_len(),
        )?;
        let nonce_bytes = expand_with_label::<P>(suite, sender_data_secret, b"nonce", sample, 12)?;
        let nonce = Box::new(SecretArray::<12>::from_slice(nonce_bytes.as_slice())?);
        Ok(GenerationKey { key, nonce })
    }
}

/// Apply the 4-byte `reuse_guard` XOR to the first 4 bytes of a 12-byte AEAD nonce (RFC 9420 §9.1).
#[inline]
pub fn apply_reuse_guard(nonce: &[u8; 12], reuse_guard: &[u8; 4]) -> SecretArray<12> {
    let mut out = *nonce;
    out[0] ^= reuse_guard[0];
    out[1] ^= reuse_guard[1];
    out[2] ^= reuse_guard[2];
    out[3] ^= reuse_guard[3];
    let res = SecretArray::new(out);
    zeroize::Zeroize::zeroize(&mut out);
    res
}
