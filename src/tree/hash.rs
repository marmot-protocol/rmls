//! RFC 9420 §7.8–7.9 Subtree hash, cached `O(log N)` incremental `tree_hash` using flat inline
//! `[u8; 48]` `CachedHash` slots (zero per-node `Vec` heap allocations), and `parent_hash`.

use crate::codec::{Encode, Writer};
use crate::crypto::CryptoProvider;
use crate::tree_math;
use crate::types::{CipherSuite, Error, Node, ParentNode, Result};

use super::{CachedHash, RatchetTree};

impl RatchetTree {
    /// Invalidate cached hashes for `node_idx` and its `O(log N)` ancestor path.
    pub(crate) fn invalidate_path(&mut self, node_idx: u32) {
        let n_leaves = self.n_leaves();
        let Some((_, ref mut hashes)) = self.hash_cache else {
            return;
        };
        if hashes.len() != self.nodes.len() {
            self.hash_cache = None;
            return;
        }
        if let Some(slot) = hashes.get_mut(node_idx as usize) {
            *slot = None;
        }
        if let Ok(dp) = tree_math::direct_path(node_idx, n_leaves) {
            for p in dp {
                if let Some(slot) = hashes.get_mut(p as usize) {
                    *slot = None;
                }
            }
        } else {
            self.hash_cache = None;
        }
    }

    /// Clear the entire subtree hash cache (called on tree resize or truncation).
    pub(crate) fn invalidate_all_hashes(&mut self) {
        self.hash_cache = None;
    }

    /// Return the RFC 9420 §7.8 root tree hash, using cached subtree hashes when available.
    pub fn tree_hash<P: CryptoProvider>(&self, suite: CipherSuite) -> Result<Vec<u8>> {
        let r = self.root()?;
        self.subtree_hash::<P>(suite, r, &[])
    }

    /// Compute and cache all dirty subtree hashes along `O(log N)` mutated paths,
    /// returning the root `tree_hash`. Subsequent `tree_hash()` calls are `O(1)`!
    pub fn compute_and_cache_tree_hash<P: CryptoProvider>(
        &mut self,
        suite: CipherSuite,
    ) -> Result<Vec<u8>> {
        let width = self.nodes.len();
        let need_reset = match &self.hash_cache {
            Some((s, v)) => *s != suite || v.len() != width,
            None => true,
        };
        let mut cache = if need_reset {
            vec![None; width]
        } else {
            self.hash_cache.take().map(|(_, v)| v).unwrap_or_default()
        };
        let r = self.root()?;
        let root_hash = self.fill_hash_cache::<P>(suite, r, &mut cache)?;
        self.hash_cache = Some((suite, cache));
        Ok(root_hash.as_slice().to_vec())
    }

    fn fill_hash_cache<P: CryptoProvider>(
        &self,
        suite: CipherSuite,
        x: u32,
        cache: &mut [Option<CachedHash>],
    ) -> Result<CachedHash> {
        if x >= self.width() {
            return Err(Error::NodeOutOfBounds);
        }
        if let Some(h) = cache[x as usize] {
            return Ok(h);
        }
        let h_vec = if tree_math::is_leaf(x) {
            let leaf_idx = x / 2;
            let mut w = Writer::new();
            w.write_u8(1);
            w.write_u32(leaf_idx);
            match self.nodes[x as usize].as_deref() {
                Some(Node::Leaf(l)) => {
                    w.write_u8(1);
                    l.encode(&mut w)?;
                }
                _ => w.write_u8(0),
            }
            P::hash(suite, w.as_slice())
        } else {
            let left_hash = self.fill_hash_cache::<P>(suite, tree_math::left(x)?, cache)?;
            let right_hash =
                self.fill_hash_cache::<P>(suite, tree_math::right(x, self.n_leaves())?, cache)?;
            let mut w = Writer::new();
            w.write_u8(2);
            match self.nodes[x as usize].as_deref() {
                Some(Node::Parent(p)) => {
                    w.write_u8(1);
                    p.encode(&mut w)?;
                }
                _ => w.write_u8(0),
            }
            w.write_opaque(left_hash.as_slice())?;
            w.write_opaque(right_hash.as_slice())?;
            P::hash(suite, w.as_slice())
        };
        let cached = CachedHash::from_slice(&h_vec);
        cache[x as usize] = Some(cached);
        Ok(cached)
    }

    /// RFC 9420 §7.8 subtree hash, automatically reusing cached subtree hashes whenever
    /// no leaf in `excluded_leaves` falls inside subtree `x`.
    pub fn subtree_hash<P: CryptoProvider>(
        &self,
        suite: CipherSuite,
        x: u32,
        excluded_leaves: &[u32],
    ) -> Result<Vec<u8>> {
        if excluded_leaves.windows(2).all(|w| w[0] < w[1]) {
            self.subtree_hash_sorted::<P>(suite, x, excluded_leaves)
        } else {
            let mut sorted = excluded_leaves.to_vec();
            sorted.sort_unstable();
            sorted.dedup();
            self.subtree_hash_sorted::<P>(suite, x, &sorted)
        }
    }

    fn subtree_hash_sorted<P: CryptoProvider>(
        &self,
        suite: CipherSuite,
        x: u32,
        excluded_leaves: &[u32],
    ) -> Result<Vec<u8>> {
        if x >= self.width() {
            return Err(Error::NodeOutOfBounds);
        }
        if let Some((cached_suite, ref hashes)) = self.hash_cache
            && cached_suite == suite
            && hashes.len() == self.nodes.len()
            && let Some(Some(h)) = hashes.get(x as usize)
        {
            let any_excluded_here = if excluded_leaves.is_empty() {
                false
            } else {
                let (lo, hi) = tree_math::subtree_leaf_range(x, self.n_leaves())?;
                let pos = excluded_leaves.partition_point(|&l| l < lo);
                pos < excluded_leaves.len() && excluded_leaves[pos] <= hi
            };
            if !any_excluded_here {
                return Ok(h.as_slice().to_vec());
            }
        }
        if tree_math::is_leaf(x) {
            let leaf_idx = x / 2;
            let mut w = Writer::new();
            w.write_u8(1);
            w.write_u32(leaf_idx);
            let is_excluded = excluded_leaves.binary_search(&leaf_idx).is_ok();
            match self.nodes[x as usize].as_deref() {
                Some(Node::Leaf(l)) if !is_excluded => {
                    w.write_u8(1);
                    l.encode(&mut w)?;
                }
                _ => w.write_u8(0),
            }
            Ok(P::hash(suite, w.as_slice()))
        } else {
            let left_hash =
                self.subtree_hash_sorted::<P>(suite, tree_math::left(x)?, excluded_leaves)?;
            let right_hash = self.subtree_hash_sorted::<P>(
                suite,
                tree_math::right(x, self.n_leaves())?,
                excluded_leaves,
            )?;
            let mut w = Writer::new();
            w.write_u8(2);
            match self.nodes[x as usize].as_deref() {
                Some(Node::Parent(p)) => {
                    w.write_u8(1);
                    if excluded_leaves.is_empty() || p.unmerged_leaves.is_empty() {
                        p.encode(&mut w)?;
                    } else {
                        // Both `p.unmerged_leaves` and `excluded_leaves` are strictly ascending:
                        // linear O(|U| + |E|) two-pointer set difference.
                        let mut filtered = Vec::with_capacity(p.unmerged_leaves.len());
                        let mut ei = 0usize;
                        for &u in &p.unmerged_leaves {
                            while ei < excluded_leaves.len() && excluded_leaves[ei] < u {
                                ei += 1;
                            }
                            if ei >= excluded_leaves.len() || excluded_leaves[ei] != u {
                                filtered.push(u);
                            }
                        }
                        w.write_opaque(&p.encryption_key)?;
                        w.write_opaque(&p.parent_hash)?;
                        w.write_u32_vec(&filtered)?;
                    }
                }
                _ => w.write_u8(0),
            }
            w.write_opaque(&left_hash)?;
            w.write_opaque(&right_hash)?;
            Ok(P::hash(suite, w.as_slice()))
        }
    }

    pub fn compute_parent_hash<P: CryptoProvider>(
        &self,
        suite: CipherSuite,
        parent: &ParentNode,
        sibling: u32,
    ) -> Result<Vec<u8>> {
        let sibling_hash = self.subtree_hash_sorted::<P>(suite, sibling, &parent.unmerged_leaves)?;
        let mut w = Writer::new();
        w.write_opaque(&parent.encryption_key)?;
        w.write_opaque(&parent.parent_hash)?;
        w.write_opaque(&sibling_hash)?;
        Ok(P::hash(suite, w.as_slice()))
    }
}
