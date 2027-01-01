//! RFC 9420 §7 Ratchet Tree, Tree Hash, Parent Hash, §12.1.3 Truncation, and TreeKEM.

pub mod codec;
mod hash;
mod validate;
pub use codec::{MAX_TREE_WIRE_BYTES, PrivateTreeKeys};

use std::collections::BTreeSet;
use std::sync::Arc;
use rand_core::CryptoRng;

use crate::codec::{Decode, Encode, Reader};
use crate::crypto::{CryptoProvider, ct_eq, derive_secret, verify_with_label};
use crate::hpke;
use crate::tree_math;
use crate::types::{
    CipherSuite, Error, GroupContext, HpkeCiphertext, LeafNode, LeafNodeSource, Node, ParentNode,
    Result, SecretArray, SecretBytes, UpdatePath, UpdatePathNode,
};

/// Inline stack-sized subtree hash (`<= 48` bytes for SHA-256 / SHA-384), eliminating
/// per-node `Vec<u8>` heap allocations in `RatchetTree.hash_cache`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct CachedHash {
    pub(crate) len: u8,
    pub(crate) bytes: [u8; 48],
}

impl core::fmt::Debug for CachedHash {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        crate::codec::RedactedBytes(self.len as usize).fmt(f)
    }
}

impl CachedHash {
    #[inline]
    pub(crate) fn from_slice(s: &[u8]) -> Self {
        let mut bytes = [0u8; 48];
        let len = s.len().min(48);
        bytes[..len].copy_from_slice(&s[..len]);
        Self {
            len: len as u8,
            bytes,
        }
    }

    #[inline]
    pub(crate) fn as_slice(&self) -> &[u8] {
        &self.bytes[..self.len as usize]
    }
}

/// RFC 9420 left-balanced power-of-two ratchet tree (`nodes.len() == 2^k - 1`)
/// with `Arc<Node>` structural sharing and flat inline `[u8; 48]` `O(log N)` subtree hash caching.
#[derive(Debug, Clone)]
pub struct RatchetTree {
    pub(crate) nodes: Vec<Option<Arc<Node>>>,
    pub(crate) hash_cache: Option<(CipherSuite, Vec<Option<CachedHash>>)>,
}

impl PartialEq for RatchetTree {
    fn eq(&self, other: &Self) -> bool {
        self.nodes == other.nodes
    }
}

impl Eq for RatchetTree {}

/// Output of TreeKEM `encap_path` (`UpdatePath`, `commit_secret`, and boxed private path keys).
pub struct EncapPathResult {
    pub update_path: UpdatePath,
    pub commit_secret: SecretBytes,
    pub path_secrets: Vec<(u32, SecretBytes)>,
    pub new_path_keys: Vec<(u32, Box<SecretArray<32>>)>,
}

impl RatchetTree {
    pub fn new_single(leaf: LeafNode) -> Self {
        Self {
            nodes: vec![Some(Arc::new(Node::Leaf(leaf)))],
            hash_cache: None,
        }
    }

    #[inline]
    pub fn nodes(&self) -> &[Option<Arc<Node>>] {
        &self.nodes
    }

    #[inline]
    pub fn width(&self) -> u32 {
        self.nodes.len() as u32
    }

    #[inline]
    pub fn n_leaves(&self) -> u32 {
        (self.nodes.len() as u32).div_ceil(2)
    }

    pub fn root(&self) -> Result<u32> {
        tree_math::root(self.n_leaves())
    }

    pub fn leaf(&self, leaf_idx: u32) -> Option<&LeafNode> {
        let node_idx = leaf_idx.checked_mul(2)? as usize;
        match self.nodes.get(node_idx)?.as_deref()? {
            Node::Leaf(l) => Some(l),
            Node::Parent(_) => None,
        }
    }

    pub fn parent_node(&self, node_idx: u32) -> Option<&ParentNode> {
        match self.nodes.get(node_idx as usize)?.as_deref()? {
            Node::Parent(p) => Some(p),
            Node::Leaf(_) => None,
        }
    }

    pub fn node_encryption_key(&self, node_idx: u32) -> Option<&[u8]> {
        match self.nodes.get(node_idx as usize)?.as_deref()? {
            Node::Leaf(l) => Some(&l.encryption_key),
            Node::Parent(p) => Some(&p.encryption_key),
        }
    }

    pub fn decode_wire(bytes: &[u8]) -> Result<Self> {
        let mut r = Reader::new(bytes);
        let tree = Self::decode(&mut r)?;
        r.finish()?;
        Ok(tree)
    }

    pub fn encode_wire(&self) -> Result<Vec<u8>> {
        self.to_bytes()
    }

    /// Resolution of node `x` (RFC 9420 §7.4).
    pub fn resolution(&self, x: u32) -> Result<Vec<u32>> {
        if x >= self.width() {
            return Err(Error::NodeOutOfBounds);
        }
        let mut out = Vec::new();
        self.resolve_rec(x, &mut out)?;
        Ok(out)
    }

    fn resolve_rec(&self, x: u32, out: &mut Vec<u32>) -> Result<()> {
        match self.nodes.get(x as usize).and_then(|n| n.as_deref()) {
            Some(Node::Leaf(_)) => {
                out.push(x);
                Ok(())
            }
            Some(Node::Parent(p)) => {
                out.push(x);
                for &u in &p.unmerged_leaves {
                    if u >= self.n_leaves() {
                        return Err(Error::InvalidUnmergedLeaves);
                    }
                    out.push(tree_math::leaf_to_node(u)?);
                }
                Ok(())
            }
            None => {
                if tree_math::is_leaf(x) {
                    Ok(())
                } else {
                    let l = tree_math::left(x)?;
                    let r = tree_math::right(x, self.n_leaves())?;
                    self.resolve_rec(l, out)?;
                    self.resolve_rec(r, out)
                }
            }
        }
    }

    pub fn filtered_direct_path(&self, leaf_idx: u32) -> Result<(Vec<u32>, Vec<u32>)> {
        let leaf_node = tree_math::leaf_to_node(leaf_idx)?;
        let dp = tree_math::direct_path(leaf_node, self.n_leaves())?;
        let cp = tree_math::copath(leaf_node, self.n_leaves())?;
        let mut fdp = Vec::with_capacity(dp.len());
        let mut fcp = Vec::with_capacity(cp.len());
        for (d, c) in dp.into_iter().zip(cp) {
            if !self.resolution(c)?.is_empty() {
                fdp.push(d);
                fcp.push(c);
            }
        }
        Ok((fdp, fcp))
    }

    pub fn blank_path(&mut self, leaf_idx: u32) -> Result<()> {
        let leaf_node = tree_math::leaf_to_node(leaf_idx)?;
        if leaf_node >= self.width() {
            return Err(Error::NodeOutOfBounds);
        }
        for p in tree_math::direct_path(leaf_node, self.n_leaves())? {
            self.nodes[p as usize] = None;
        }
        self.invalidate_path(leaf_node);
        Ok(())
    }

    pub fn add_leaf(&mut self, leaf: LeafNode) -> Result<u32> {
        let mut cursor = 0u32;
        self.add_leaf_from(leaf, &mut cursor)
    }

    /// Insert `leaf` at the first blank leaf slot at or after `*cursor`, advancing `*cursor`
    /// past the chosen slot (avoids `O(N^2)` rescanning from leaf 0 on batched `Add`s, #24).
    pub(crate) fn add_leaf_from(&mut self, leaf: LeafNode, cursor: &mut u32) -> Result<u32> {
        let n_leaves = self.n_leaves();
        let mut free_leaf = None;
        for i in (*cursor).min(n_leaves)..n_leaves {
            if self.nodes[(i * 2) as usize].is_none() {
                free_leaf = Some(i);
                break;
            }
        }
        let mut resized = false;
        let idx = match free_leaf {
            Some(i) => i,
            None => {
                if n_leaves >= tree_math::MAX_LEAVES {
                    return Err(Error::LimitExceeded);
                }
                let new_leaves = n_leaves.checked_mul(2).ok_or(Error::TreeMathOverflow)?;
                let new_width = tree_math::node_width(new_leaves)? as usize;
                self.nodes.resize(new_width, None);
                resized = true;
                n_leaves
            }
        };
        *cursor = idx.saturating_add(1);
        let leaf_node = tree_math::leaf_to_node(idx)?;
        self.nodes[leaf_node as usize] = Some(Arc::new(Node::Leaf(leaf)));
        for p in tree_math::direct_path(leaf_node, self.n_leaves())? {
            if let Some(arc_node) = self.nodes[p as usize].as_mut()
                && let Node::Parent(parent) = Arc::make_mut(arc_node)
                && !parent.unmerged_leaves.contains(&idx)
            {
                parent.unmerged_leaves.push(idx);
                parent.unmerged_leaves.sort_unstable();
            }
        }
        if resized {
            self.invalidate_all_hashes();
        } else {
            self.invalidate_path(leaf_node);
        }
        Ok(idx)
    }

    pub fn update_leaf(&mut self, leaf_idx: u32, leaf: LeafNode) -> Result<()> {
        if leaf_idx >= self.n_leaves() {
            return Err(Error::NodeOutOfBounds);
        }
        let leaf_node = tree_math::leaf_to_node(leaf_idx)?;
        let old_leaf = self.leaf(leaf_idx).ok_or(Error::InvalidLeafNode)?;
        // RFC 9420 §12.1.2: replaced leaf encryption key MUST change
        if ct_eq(&old_leaf.encryption_key, &leaf.encryption_key) {
            return Err(Error::DuplicateKeyInTree);
        }
        self.blank_path(leaf_idx)?;
        self.nodes[leaf_node as usize] = Some(Arc::new(Node::Leaf(leaf)));
        self.invalidate_path(leaf_node);
        Ok(())
    }

    /// Remove `leaf_idx`, blank its path, and truncate empty right halves (§12.1.3).
    pub fn remove_leaf(&mut self, leaf_idx: u32) -> Result<()> {
        self.remove_leaf_raw(leaf_idx)?;
        self.truncate_right_halves()
    }

    /// Remove `leaf_idx` and blank its path without failing if tree is momentarily empty
    /// (used for 1-member External Commit self-resync before adding the joiner leaf).
    pub fn remove_leaf_raw(&mut self, leaf_idx: u32) -> Result<()> {
        if leaf_idx >= self.n_leaves() {
            return Err(Error::NodeOutOfBounds);
        }
        let leaf_node = tree_math::leaf_to_node(leaf_idx)?;
        if self.nodes[leaf_node as usize].is_none() {
            return Err(Error::InvalidLeafNode);
        }
        self.blank_path(leaf_idx)?;
        self.nodes[leaf_node as usize] = None;
        self.invalidate_path(leaf_node);
        Ok(())
    }

    /// RFC 9420 §12.1.3 right-half truncation: shrink to smallest power-of-two holding last leaf.
    pub fn truncate_right_halves(&mut self) -> Result<()> {
        let mut last_leaf = self.n_leaves();
        while last_leaf > 0 && self.nodes[((last_leaf - 1) * 2) as usize].is_none() {
            last_leaf -= 1;
        }
        if last_leaf == 0 {
            return Err(Error::InvalidTreeSize);
        }
        let target_leaves = tree_math::next_pow2(last_leaf)?;
        let target_width = tree_math::node_width(target_leaves)? as usize;
        if target_width != self.nodes.len() {
            self.nodes.truncate(target_width);
            self.invalidate_all_hashes();
        }
        Ok(())
    }

    /// Truncate an empty tree to a single blank leaf slot (used only during 1-member
    /// ExternalCommit self-resync right before adding the joiner leaf) while invalidating hashes.
    pub(crate) fn truncate_to_empty_single(&mut self) {
        self.nodes.truncate(1);
        self.invalidate_all_hashes();
    }

    /// RFC 9420 §7.5 TreeKEM `Encap`.
    #[allow(clippy::too_many_arguments)]
    pub fn encap_path<P: CryptoProvider>(
        &mut self,
        suite: CipherSuite,
        sender_leaf: u32,
        new_leaf: LeafNode,
        leaf_secret: &[u8],
        group_context_template: &GroupContext,
        exclude_leaves: &[u32],
        sig_seed: &[u8; 32],
        rng: &mut impl CryptoRng,
    ) -> Result<EncapPathResult> {
        self.encap_path_cached::<P>(
            suite,
            sender_leaf,
            new_leaf,
            leaf_secret,
            group_context_template,
            exclude_leaves,
            None,
            sig_seed,
            rng,
        )
    }

    /// RFC 9420 §7.5 TreeKEM `Encap`, reusing a cached `ExpandedSigKey` to avoid ML-DSA-44
    /// `from_seed` stack expansion on every Commit.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn encap_path_cached<P: CryptoProvider>(
        &mut self,
        suite: CipherSuite,
        sender_leaf: u32,
        mut new_leaf: LeafNode,
        leaf_secret: &[u8],
        group_context_template: &GroupContext,
        exclude_leaves: &[u32],
        expanded_sig: Option<&crate::crypto::ExpandedSigKey>,
        sig_seed: &[u8; 32],
        rng: &mut impl CryptoRng,
    ) -> Result<EncapPathResult> {
        let leaf_node_idx = tree_math::leaf_to_node(sender_leaf)?;
        let (fdp, fcp) = self.filtered_direct_path(sender_leaf)?;

        let leaf_node_secret = derive_secret::<P>(suite, leaf_secret, b"node")?;
        let (leaf_sk, leaf_pk) = hpke::derive_key_pair::<P>(suite, leaf_node_secret.as_slice())?;
        new_leaf.encryption_key = leaf_pk;

        let mut path_secrets: Vec<(u32, SecretBytes)> = Vec::with_capacity(fdp.len() + 1);
        let mut new_path_keys: Vec<(u32, Box<SecretArray<32>>)> = Vec::with_capacity(fdp.len() + 1);
        new_path_keys.push((leaf_node_idx, Box::new(leaf_sk)));

        let mut cur_secret = SecretBytes::from_slice(leaf_secret);
        let mut parent_pks: Vec<Vec<u8>> = Vec::with_capacity(fdp.len());
        for &pnode in &fdp {
            cur_secret = derive_secret::<P>(suite, cur_secret.as_slice(), b"path")?;
            let node_secret = derive_secret::<P>(suite, cur_secret.as_slice(), b"node")?;
            let (sk, pk) = hpke::derive_key_pair::<P>(suite, node_secret.as_slice())?;
            path_secrets.push((pnode, cur_secret.clone()));
            new_path_keys.push((pnode, Box::new(sk)));
            parent_pks.push(pk);
        }
        let commit_secret = derive_secret::<P>(suite, cur_secret.as_slice(), b"path")?;

        self.blank_path(sender_leaf)?;
        let mut next_ph = Vec::new();
        for i in (0..fdp.len()).rev() {
            let p = ParentNode {
                encryption_key: parent_pks[i].clone(),
                parent_hash: next_ph,
                unmerged_leaves: Vec::new(),
            };
            next_ph = self.compute_parent_hash::<P>(suite, &p, fcp[i])?;
            self.nodes[fdp[i] as usize] = Some(Arc::new(Node::Parent(p)));
        }

        new_leaf.leaf_node_source = LeafNodeSource::Commit(next_ph);
        let tbs = new_leaf.encode_tbs(Some(&group_context_template.group_id), Some(sender_leaf))?;
        new_leaf.signature = crate::crypto::sign_with_label_cached::<P>(
            suite,
            expanded_sig,
            sig_seed,
            b"LeafNodeTBS",
            &tbs,
            rng,
        )?;
        self.nodes[leaf_node_idx as usize] = Some(Arc::new(Node::Leaf(new_leaf.clone())));
        self.invalidate_path(leaf_node_idx);

        let mut ctx_with_new_tree = group_context_template.clone();
        ctx_with_new_tree.tree_hash = self.compute_and_cache_tree_hash::<P>(suite)?;
        let ctx_bytes = ctx_with_new_tree.to_bytes()?;

        let mut up_nodes = Vec::with_capacity(fdp.len());
        for i in 0..fdp.len() {
            let res = self.resolution(fcp[i])?;
            let mut ciphertexts: Vec<HpkeCiphertext> = Vec::with_capacity(res.len());
            for rnode in res {
                if tree_math::is_leaf(rnode) && exclude_leaves.contains(&(rnode / 2)) {
                    continue;
                }
                let pk = self.node_encryption_key(rnode).ok_or(Error::InvalidLeafNode)?;
                let ct = hpke::encrypt_with_label::<P>(
                    suite,
                    pk,
                    b"UpdatePathNode",
                    &ctx_bytes,
                    path_secrets[i].1.as_slice(),
                    rng,
                )?;
                ciphertexts.push(ct);
            }
            up_nodes.push(UpdatePathNode {
                encryption_key: parent_pks[i].clone(),
                encrypted_path_secret: ciphertexts,
            });
        }

        Ok(EncapPathResult {
            update_path: UpdatePath {
                leaf_node: new_leaf,
                nodes: up_nodes,
            },
            commit_secret,
            path_secrets,
            new_path_keys,
        })
    }

    /// Merge an incoming `UpdatePath` from `sender_leaf` into `self` (RFC 9420 §7.5),
    /// verifying filtered path length, EVERY node's ciphertext count, parent hashes,
    /// key uniqueness, changed leaf encryption key, and leaf signature.
    pub fn merge_update_path<P: CryptoProvider>(
        &mut self,
        suite: CipherSuite,
        group_id: &[u8],
        sender_leaf: u32,
        update_path: &UpdatePath,
        exclude_leaves: &[u32],
        is_external: bool,
    ) -> Result<()> {
        let leaf_node_idx = tree_math::leaf_to_node(sender_leaf)?;
        if sender_leaf >= self.n_leaves() {
            return Err(Error::NodeOutOfBounds);
        }
        // For member commits, encryption_key MUST differ from the replaced leaf's key
        if !is_external
            && let Some(old_leaf) = self.leaf(sender_leaf)
            && ct_eq(&old_leaf.encryption_key, &update_path.leaf_node.encryption_key)
        {
            return Err(Error::DuplicateKeyInTree);
        }

        let (fdp, fcp) = self.filtered_direct_path(sender_leaf)?;
        if update_path.nodes.len() != fdp.len() {
            return Err(Error::InvalidParentHash);
        }

        // RFC 9420 §12.4.2: every public encryption key in UpdatePath (leaf + path parents)
        // MUST be unique within UpdatePath and MUST NOT appear anywhere in the pre-merge tree
        // (including the old parent/root keys that are about to be overwritten!).
        // Note: for ExternalCommit, `sender_leaf` already holds a copy of `update_path.leaf_node`
        // added right before `merge_update_path`, so exclude `leaf_node_idx` when `is_external`.
        {
            let mut pre_merge_eks = BTreeSet::<&[u8]>::new();
            for (idx, maybe_node) in self.nodes.iter().enumerate() {
                if is_external && idx == leaf_node_idx as usize {
                    continue;
                }
                match maybe_node.as_deref() {
                    Some(Node::Leaf(l)) => {
                        pre_merge_eks.insert(&l.encryption_key);
                    }
                    Some(Node::Parent(p)) => {
                        pre_merge_eks.insert(&p.encryption_key);
                    }
                    None => {}
                }
            }
            let mut path_eks = BTreeSet::<&[u8]>::new();
            if pre_merge_eks.contains(update_path.leaf_node.encryption_key.as_slice())
                || !path_eks.insert(update_path.leaf_node.encryption_key.as_slice())
            {
                return Err(Error::DuplicateKeyInTree);
            }
            for node in &update_path.nodes {
                if pre_merge_eks.contains(node.encryption_key.as_slice())
                    || !path_eks.insert(node.encryption_key.as_slice())
                {
                    return Err(Error::DuplicateKeyInTree);
                }
            }
        }

        // Verify ciphertext counts for EVERY node along fdp (prevents selective-rejection split!)
        for i in 0..fdp.len() {
            let res = self.resolution(fcp[i])?;
            let expected_cts = res
                .into_iter()
                .filter(|&rnode| !(tree_math::is_leaf(rnode) && exclude_leaves.contains(&(rnode / 2))))
                .count();
            if update_path.nodes[i].encrypted_path_secret.len() != expected_cts {
                return Err(Error::InvalidParentHash);
            }
        }

        let expected_leaf_ph = match &update_path.leaf_node.leaf_node_source {
            LeafNodeSource::Commit(ph) => ph.as_slice(),
            _ => return Err(Error::InvalidLeafNode),
        };

        self.blank_path(sender_leaf)?;
        let mut next_ph = Vec::new();
        for i in (0..fdp.len()).rev() {
            hpke::validate_public_key::<P>(suite, &update_path.nodes[i].encryption_key)?;
            let p = ParentNode {
                encryption_key: update_path.nodes[i].encryption_key.clone(),
                parent_hash: next_ph,
                unmerged_leaves: Vec::new(),
            };
            next_ph = self.compute_parent_hash::<P>(suite, &p, fcp[i])?;
            self.nodes[fdp[i] as usize] = Some(Arc::new(Node::Parent(p)));
        }

        if !ct_eq(expected_leaf_ph, &next_ph) {
            return Err(Error::InvalidParentHash);
        }

        hpke::validate_public_key::<P>(suite, &update_path.leaf_node.encryption_key)?;
        P::validate_sig_key(suite, &update_path.leaf_node.signature_key)?;
        let tbs = update_path
            .leaf_node
            .encode_tbs(Some(group_id), Some(sender_leaf))?;
        verify_with_label::<P>(
            suite,
            &update_path.leaf_node.signature_key,
            b"LeafNodeTBS",
            &tbs,
            &update_path.leaf_node.signature,
        )?;

        self.nodes[leaf_node_idx as usize] =
            Some(Arc::new(Node::Leaf(update_path.leaf_node.clone())));
        self.invalidate_path(leaf_node_idx);
        self.check_unique_keys()?;
        let _ = self.compute_and_cache_tree_hash::<P>(suite)?;
        Ok(())
    }

    /// RFC 9420 §7.5 TreeKEM `Decap`.
    #[allow(clippy::too_many_arguments)]
    pub fn decap_path<P: CryptoProvider>(
        &self,
        suite: CipherSuite,
        sender_leaf: u32,
        own_leaf: u32,
        update_path: &UpdatePath,
        ctx_bytes: &[u8],
        exclude_leaves: &[u32],
        private_keys: &mut PrivateTreeKeys,
    ) -> Result<SecretBytes> {
        let sender_node = tree_math::leaf_to_node(sender_leaf)?;
        let own_node = tree_math::leaf_to_node(own_leaf)?;
        let ancestor = tree_math::common_ancestor(sender_node, own_node)?;
        let (fdp, fcp) = self.filtered_direct_path(sender_leaf)?;
        let anc_pos = fdp
            .iter()
            .position(|&n| n == ancestor)
            .ok_or(Error::InvalidParentHash)?;

        let res = self.resolution(fcp[anc_pos])?;
        let filtered_res: Vec<u32> = res
            .into_iter()
            .filter(|&rnode| !(tree_math::is_leaf(rnode) && exclude_leaves.contains(&(rnode / 2))))
            .collect();
        let up_node = update_path
            .nodes
            .get(anc_pos)
            .ok_or(Error::InvalidParentHash)?;
        if up_node.encrypted_path_secret.len() != filtered_res.len() {
            return Err(Error::InvalidParentHash);
        }

        let mut own_path = tree_math::direct_path(own_node, self.n_leaves())?;
        own_path.insert(0, own_node);
        let mut target = None;
        for (res_idx, &rnode) in filtered_res.iter().enumerate() {
            if own_path.contains(&rnode)
                && let Some(sk) = private_keys.get(rnode)
            {
                target = Some((res_idx, sk.clone()));
                break;
            }
        }
        let (res_idx, sk) = target.ok_or(Error::DecryptionFailed)?;
        let ct = &up_node.encrypted_path_secret[res_idx];
        let mut cur_secret = hpke::decrypt_with_label::<P>(
            suite,
            sk.as_array(),
            b"UpdatePathNode",
            ctx_bytes,
            ct,
        )?;
        if cur_secret.len() != suite.hash_len() {
            return Err(Error::DecryptionFailed);
        }

        let slice = &fdp[anc_pos..];
        let mut derived_keys: Vec<(u32, Box<SecretArray<32>>)> = Vec::with_capacity(slice.len());
        for &pnode in slice {
            let node_secret = derive_secret::<P>(suite, cur_secret.as_slice(), b"node")?;
            let (psk, ppk) = hpke::derive_key_pair::<P>(suite, node_secret.as_slice())?;
            let tree_pk = self
                .node_encryption_key(pnode)
                .ok_or(Error::InvalidParentHash)?;
            if !ct_eq(&ppk, tree_pk) {
                return Err(Error::InvalidParentHash);
            }
            derived_keys.push((pnode, Box::new(psk)));
            cur_secret = derive_secret::<P>(suite, cur_secret.as_slice(), b"path")?;
        }

        for (pnode, psk) in derived_keys {
            private_keys.set_boxed(pnode, psk);
        }
        Ok(cur_secret)
    }

    /// Derive private path keys for a newly-welcomed member given `path_secret`.
    pub fn apply_welcome_path_secret<P: CryptoProvider>(
        &self,
        suite: CipherSuite,
        signer_leaf: u32,
        own_leaf: u32,
        path_secret: &[u8],
        private_keys: &mut PrivateTreeKeys,
    ) -> Result<()> {
        if path_secret.len() != suite.hash_len() {
            return Err(Error::InvalidWelcome);
        }
        let signer_node = tree_math::leaf_to_node(signer_leaf)?;
        let own_node = tree_math::leaf_to_node(own_leaf)?;
        let ancestor = tree_math::common_ancestor(signer_node, own_node)?;
        let (fdp, _) = self.filtered_direct_path(signer_leaf)?;
        let start = fdp
            .iter()
            .position(|&n| n == ancestor)
            .ok_or(Error::InvalidWelcome)?;

        let mut cur_secret = SecretBytes::from_slice(path_secret);
        let slice = &fdp[start..];
        let mut derived: Vec<(u32, Box<SecretArray<32>>)> = Vec::with_capacity(slice.len());
        for &pnode in slice {
            let node_secret = derive_secret::<P>(suite, cur_secret.as_slice(), b"node")?;
            let (psk, ppk) = hpke::derive_key_pair::<P>(suite, node_secret.as_slice())?;
            let tree_pk = self
                .node_encryption_key(pnode)
                .ok_or(Error::InvalidWelcome)?;
            if !ct_eq(&ppk, tree_pk) {
                return Err(Error::InvalidWelcome);
            }
            derived.push((pnode, Box::new(psk)));
            cur_secret = derive_secret::<P>(suite, cur_secret.as_slice(), b"path")?;
        }
        for (pnode, psk) in derived {
            private_keys.set_boxed(pnode, psk);
        }
        Ok(())
    }
}
