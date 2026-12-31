//! RFC 9420 §7 RatchetTree structural, key-uniqueness, parent-hash, unmerged-leaf, and signature validation.

use std::collections::BTreeSet;

use crate::crypto::{CryptoProvider, ct_eq, verify_with_label};
use crate::hpke;
use crate::tree_math;
use crate::types::{CipherSuite, Error, LeafNodeSource, MAX_TREE_NODES, Node, ParentNode, Result};

use super::RatchetTree;

impl RatchetTree {
    /// Fast structural check (size, power-of-two, non-empty right half, node positions, key uniqueness)
    /// without re-running `O(N)` peer leaf signature verifications (used for HMAC-trusted snapshots).
    pub fn validate_structure(&self) -> Result<()> {
        let len = self.nodes.len();
        if len == 0 || len > MAX_TREE_NODES || len.is_multiple_of(2) {
            return Err(Error::InvalidTreeSize);
        }
        let n_leaves = self.n_leaves();
        if !n_leaves.is_power_of_two() {
            return Err(Error::InvalidTreeSize);
        }
        if n_leaves > 1 {
            let half = n_leaves / 2;
            let right_has_leaf = (half..n_leaves).any(|l| self.nodes[(l * 2) as usize].is_some());
            if !right_has_leaf {
                return Err(Error::EmptyRightHalfTree);
            }
        }
        for (idx, maybe_node) in self.nodes.iter().enumerate() {
            let expect_leaf = idx.is_multiple_of(2);
            match maybe_node.as_deref() {
                Some(Node::Leaf(_)) if !expect_leaf => return Err(Error::InvalidLeafNode),
                Some(Node::Parent(_)) if expect_leaf => return Err(Error::InvalidLeafNode),
                Some(Node::Parent(p))
                    if p.unmerged_leaves.windows(2).any(|w| w[1] <= w[0]) =>
                {
                    return Err(Error::InvalidUnmergedLeaves);
                }
                _ => {}
            }
        }
        self.check_unique_keys()
    }

    /// Fast structural check plus suite-specific HPKE/signature key-length validation (F-40).
    pub fn validate_structure_for_suite(&self, suite: CipherSuite) -> Result<()> {
        self.validate_structure()?;
        let hpke_len = suite.hpke_pk_len();
        let sig_len = suite.sig_pk_len();
        for node in self.nodes.iter().flatten() {
            match node.as_ref() {
                Node::Leaf(l) => {
                    if l.encryption_key.len() != hpke_len || l.signature_key.len() != sig_len {
                        return Err(Error::InvalidKeyLength);
                    }
                }
                Node::Parent(p) => {
                    if p.encryption_key.len() != hpke_len {
                        return Err(Error::InvalidKeyLength);
                    }
                }
            }
        }
        Ok(())
    }

    /// Verify tree-wide encryption-key (leaves + parents) and signature-key (leaves) uniqueness.
    pub fn check_unique_keys(&self) -> Result<()> {
        let mut enc_keys = BTreeSet::<&[u8]>::new();
        let mut sig_keys = BTreeSet::<&[u8]>::new();
        for node in self.nodes.iter().flatten() {
            match node.as_ref() {
                Node::Leaf(l) => {
                    if !enc_keys.insert(&l.encryption_key) || !sig_keys.insert(&l.signature_key) {
                        return Err(Error::DuplicateKeyInTree);
                    }
                }
                Node::Parent(p) => {
                    if !enc_keys.insert(&p.encryption_key) {
                        return Err(Error::DuplicateKeyInTree);
                    }
                }
            }
        }
        Ok(())
    }

    /// Validate structural integrity, parent hashes, unmerged leaves, key uniqueness, and signatures.
    pub fn validate<P: CryptoProvider>(&self, suite: CipherSuite, group_id: &[u8]) -> Result<()> {
        let len = self.nodes.len();
        if len == 0 || len > MAX_TREE_NODES || len.is_multiple_of(2) {
            return Err(Error::InvalidTreeSize);
        }
        let n_leaves = self.n_leaves();
        if !n_leaves.is_power_of_two() {
            return Err(Error::InvalidTreeSize);
        }
        if n_leaves > 1 {
            let half = n_leaves / 2;
            let right_has_leaf = (half..n_leaves).any(|l| self.nodes[(l * 2) as usize].is_some());
            if !right_has_leaf {
                return Err(Error::EmptyRightHalfTree);
            }
        }

        self.check_unique_keys()?;
        let root_idx = self.root()?;

        for (idx, maybe_node) in self.nodes.iter().enumerate() {
            let idx_u32 = idx as u32;
            let Some(node) = maybe_node.as_deref() else {
                continue;
            };
            match node {
                Node::Leaf(leaf) => {
                    if !tree_math::is_leaf(idx_u32) {
                        return Err(Error::InvalidLeafNode);
                    }
                    crate::extensions::validate_extensions(
                        &leaf.extensions,
                        crate::extensions::ExtensionSite::LeafNode,
                    )?;
                    hpke::validate_public_key::<P>(suite, &leaf.encryption_key)?;
                    P::validate_sig_key(suite, &leaf.signature_key)?;
                    if let LeafNodeSource::KeyPackage(lt) = leaf.leaf_node_source
                        && lt.not_after <= lt.not_before
                    {
                        return Err(Error::ExpiredLifetime);
                    }
                    if let LeafNodeSource::Commit(ref ph) = leaf.leaf_node_source
                        && !ph.is_empty()
                        && ph.len() != suite.hash_len()
                    {
                        return Err(Error::InvalidParentHash);
                    }
                    let leaf_idx = idx_u32 / 2;
                    let tbs = leaf.encode_tbs(Some(group_id), Some(leaf_idx))?;
                    verify_with_label::<P>(
                        suite,
                        &leaf.signature_key,
                        b"LeafNodeTBS",
                        &tbs,
                        &leaf.signature,
                    )?;
                }
                Node::Parent(parent) => {
                    if tree_math::is_leaf(idx_u32) {
                        return Err(Error::InvalidLeafNode);
                    }
                    hpke::validate_public_key::<P>(suite, &parent.encryption_key)?;
                    if !parent.parent_hash.is_empty()
                        && (idx_u32 == root_idx || parent.parent_hash.len() != suite.hash_len())
                    {
                        return Err(Error::InvalidParentHash);
                    }
                    self.validate_parent_node::<P>(suite, idx_u32, parent)?;
                }
            }
        }
        Ok(())
    }

    fn validate_parent_node<P: CryptoProvider>(
        &self,
        suite: CipherSuite,
        node_idx: u32,
        parent: &ParentNode,
    ) -> Result<()> {
        let n_leaves = self.n_leaves();
        let mut prev: Option<u32> = None;
        for &u in &parent.unmerged_leaves {
            if let Some(p) = prev
                && u <= p
            {
                return Err(Error::InvalidUnmergedLeaves);
            }
            prev = Some(u);
            if u >= n_leaves || self.leaf(u).is_none() || !tree_math::leaf_in_subtree(u, node_idx)?
            {
                return Err(Error::InvalidUnmergedLeaves);
            }
            let mut cur = tree_math::parent(tree_math::leaf_to_node(u)?, n_leaves)?;
            while cur != node_idx {
                if let Some(Node::Parent(mid)) = self.nodes[cur as usize].as_deref()
                    && !mid.unmerged_leaves.contains(&u)
                {
                    return Err(Error::InvalidUnmergedLeaves);
                }
                cur = tree_math::parent(cur, n_leaves)?;
            }
        }

        let left_child = tree_math::left(node_idx)?;
        let right_child = tree_math::right(node_idx, n_leaves)?;
        let mut matches = 0usize;
        for (child, sib) in [(left_child, right_child), (right_child, left_child)] {
            let res = self.resolution(child)?;
            let mut candidate: Option<u32> = None;
            let mut ambiguous = false;
            for rnode in res {
                if tree_math::is_leaf(rnode) && parent.unmerged_leaves.contains(&(rnode / 2)) {
                    continue;
                }
                if candidate.is_some() {
                    ambiguous = true;
                    break;
                }
                candidate = Some(rnode);
            }
            if ambiguous {
                continue;
            }
            let Some(cand) = candidate else {
                continue;
            };
            let expected = self.compute_parent_hash::<P>(suite, parent, sib)?;
            let cand_ph = match self.nodes[cand as usize].as_deref() {
                Some(Node::Leaf(l)) => match &l.leaf_node_source {
                    LeafNodeSource::Commit(ph) => ph.as_slice(),
                    _ => &[],
                },
                Some(Node::Parent(p)) => p.parent_hash.as_slice(),
                None => &[],
            };
            if ct_eq(cand_ph, &expected) {
                matches += 1;
            }
        }
        if matches != 1 {
            return Err(Error::InvalidParentHash);
        }
        Ok(())
    }
}
