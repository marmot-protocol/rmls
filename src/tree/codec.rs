//! RatchetTree wire codec (`Encode`/`Decode` with §12.1.3 ghost-parent rejection) & `PrivateTreeKeys`.

use std::sync::Arc;

use crate::codec::{Decode, Encode, Reader, Writer};
use crate::tree::RatchetTree;
use crate::tree_math;
use crate::types::{Error, MAX_TREE_NODES, Node, Result, SecretArray};

/// Maximum ratchet-tree wire size (64 MiB — supports 4096 PQ leaves).
pub const MAX_TREE_WIRE_BYTES: usize = 64 * 1024 * 1024;

/// Private HPKE keys owned by the local member along its leaf and direct path.
/// Each key is heap-boxed so `Vec` growth moves only a pointer and never copies secret bytes.
#[derive(Clone, Default)]
pub struct PrivateTreeKeys {
    /// `(node_index, Box<hpke_sk_32>)` pairs sorted strictly ascending by `node_index`.
    pub keys: Vec<(u32, Box<SecretArray<32>>)>,
}

impl PrivateTreeKeys {
    pub fn new() -> Self {
        Self { keys: Vec::new() }
    }

    pub fn set(&mut self, node: u32, sk: SecretArray<32>) {
        if let Some(entry) = self.keys.iter_mut().find(|(n, _)| *n == node) {
            *entry.1 = sk;
        } else {
            self.keys.push((node, Box::new(sk)));
            self.keys.sort_by_key(|(n, _)| *n);
        }
    }

    /// Insert or replace a heap-boxed key without moving `SecretArray<32>` out of its `Box`
    /// (prevents freeing an unwiped heap copy, F-31).
    pub fn set_boxed(&mut self, node: u32, sk: Box<SecretArray<32>>) {
        if let Some(entry) = self.keys.iter_mut().find(|(n, _)| *n == node) {
            entry.1 = sk;
        } else {
            self.keys.push((node, sk));
            self.keys.sort_by_key(|(n, _)| *n);
        }
    }

    pub fn get(&self, node: u32) -> Option<&SecretArray<32>> {
        self.keys
            .iter()
            .find(|(n, _)| *n == node)
            .map(|(_, sk)| sk.as_ref())
    }

    pub fn remove(&mut self, node: u32) {
        self.keys.retain(|(n, _)| *n != node);
    }

    pub fn retain_nodes(&mut self, tree: &RatchetTree) {
        let len = tree.nodes.len() as u32;
        self.keys
            .retain(|(n, _)| *n < len && tree.nodes[*n as usize].is_some());
    }
}

impl Encode for RatchetTree {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        let mut end = self.nodes.len();
        while end > 0 && self.nodes[end - 1].is_none() {
            end -= 1;
        }
        w.write_sub(|sub| {
            for maybe_node in &self.nodes[..end] {
                sub.write_option(maybe_node, |n, w2| n.encode(w2))?;
            }
            Ok(())
        })
    }
}

impl Decode for RatchetTree {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        let mut sub = r.read_sub_reader_bounded(MAX_TREE_WIRE_BYTES)?;
        let mut nodes: Vec<Option<Arc<Node>>> = Vec::new();
        while !sub.is_empty() {
            if nodes.len() >= MAX_TREE_NODES {
                return Err(Error::LimitExceeded);
            }
            let idx = nodes.len();
            let maybe = sub.read_option(|sr| {
                let node = Node::decode(sr)?;
                let expect_leaf = idx.is_multiple_of(2);
                match (&node, expect_leaf) {
                    (Node::Leaf(_), true) | (Node::Parent(_), false) => Ok(Arc::new(node)),
                    _ => Err(Error::InvalidLeafNode),
                }
            })?;
            nodes.push(maybe);
        }
        let len = nodes.len();
        if len == 0 || nodes[len - 1].is_none() {
            return Err(Error::InvalidTreeTruncation);
        }
        // RFC 9420 §12.1.3 ghost-parent / empty-right-half rejection:
        // len == 2^k (k >= 1) ends at root 2^k - 1 leaving the entire right half empty.
        if len > 1 && len.is_power_of_two() {
            return Err(Error::EmptyRightHalfTree);
        }
        let full_nodes = (len + 1)
            .checked_next_power_of_two()
            .ok_or(Error::TreeMathOverflow)?
            - 1;
        if full_nodes > MAX_TREE_NODES {
            return Err(Error::LimitExceeded);
        }
        nodes.resize(full_nodes, None);
        let tree = Self {
            nodes,
            hash_cache: None,
        };
        let n_leaves = tree.n_leaves();
        if n_leaves > 1 {
            let half = n_leaves / 2;
            let right_has_leaf = (half..n_leaves).any(|l| tree.nodes[(l * 2) as usize].is_some());
            if !right_has_leaf {
                return Err(Error::EmptyRightHalfTree);
            }
        }
        // Reject out-of-subtree, non-ascending, or blank unmerged_leaves at wire decode before
        // resolution/subtree_hash ever run (bounds tree-wide unmerged entries to <= N log2 N).
        for (idx, maybe_node) in tree.nodes.iter().enumerate() {
            if let Some(Node::Parent(p)) = maybe_node.as_deref() {
                let mut prev: Option<u32> = None;
                for &u in &p.unmerged_leaves {
                    if prev.is_some_and(|pr| u <= pr)
                        || u >= n_leaves
                        || tree.leaf(u).is_none()
                        || !tree_math::leaf_in_subtree(u, idx as u32)?
                    {
                        return Err(Error::InvalidUnmergedLeaves);
                    }
                    prev = Some(u);
                }
            }
        }
        Ok(tree)
    }
}
