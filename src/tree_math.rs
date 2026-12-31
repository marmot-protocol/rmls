//! RFC 9420 Appendix C left-balanced binary tree math.
//! Pure, overflow-safe, panic-free operations formally proved in `formal/lean/TreeMath.lean`.

use crate::types::{Error, Result};

/// Maximum supported leaf count (4096 leaves => 8191 nodes).
pub const MAX_LEAVES: u32 = 4096;

/// Number of nodes needed to represent a tree with `n` leaves (`0` if `n == 0`, else `2*n - 1`).
#[inline]
pub fn node_width(n_leaves: u32) -> Result<u32> {
    if n_leaves == 0 {
        return Ok(0);
    }
    n_leaves
        .checked_mul(2)
        .and_then(|v| v.checked_sub(1))
        .ok_or(Error::TreeMathOverflow)
}

/// Number of leaves in a tree with `n_nodes` nodes (requires odd `n_nodes` or `0`).
#[inline]
pub fn leaf_count(n_nodes: u32) -> Result<u32> {
    if n_nodes == 0 {
        return Ok(0);
    }
    if n_nodes.is_multiple_of(2) {
        return Err(Error::InvalidTreeSize);
    }
    Ok(n_nodes / 2 + 1)
}

/// Level of node `x` in the left-balanced binary tree (`0` for leaves).
#[inline]
pub fn level(x: u32) -> u32 {
    x.trailing_ones()
}

/// Whether node index `x` is a leaf (even index).
#[inline]
pub fn is_leaf(x: u32) -> bool {
    x & 1 == 0
}

/// Convert a leaf index `l` to its node index `2*l`.
#[inline]
pub fn leaf_to_node(leaf: u32) -> Result<u32> {
    leaf.checked_mul(2).ok_or(Error::TreeMathOverflow)
}

/// Convert a leaf node index `x` to its leaf index `x / 2`.
#[inline]
pub fn node_to_leaf(x: u32) -> Result<u32> {
    if !is_leaf(x) {
        return Err(Error::NotALeaf);
    }
    Ok(x / 2)
}

/// Largest power of 2 strictly less than `x` (returns `0` when `x <= 1`).
#[inline]
pub fn log2(x: u32) -> u32 {
    if x == 0 {
        0
    } else {
        31 - x.leading_zeros()
    }
}

/// Left child of an interior node `x`.
pub fn left(x: u32) -> Result<u32> {
    let k = level(x);
    if k == 0 {
        return Err(Error::LeafHasNoChildren);
    }
    let delta = 1u32.checked_shl(k - 1).ok_or(Error::TreeMathOverflow)?;
    x.checked_sub(delta).ok_or(Error::TreeMathOverflow)
}

/// Right child of an interior node `x` within a tree of `n` leaves.
pub fn right(x: u32, n_leaves: u32) -> Result<u32> {
    let k = level(x);
    if k == 0 {
        return Err(Error::LeafHasNoChildren);
    }
    let width = node_width(n_leaves)?;
    if x >= width {
        return Err(Error::NodeOutOfBounds);
    }
    let mut r = x
        .checked_add(1u32.checked_shl(k - 1).ok_or(Error::TreeMathOverflow)?)
        .ok_or(Error::TreeMathOverflow)?;
    while r >= width {
        r = left(r)?;
    }
    Ok(r)
}

/// Root node of a tree with `n_leaves` leaves.
pub fn root(n_leaves: u32) -> Result<u32> {
    let w = node_width(n_leaves)?;
    if w == 0 {
        return Err(Error::InvalidTreeSize);
    }
    let shift = log2(w);
    let r = (1u32.checked_shl(shift).ok_or(Error::TreeMathOverflow)?) - 1;
    Ok(r)
}

fn parent_step(x: u32) -> Result<u32> {
    let k = level(x);
    let b = (x.checked_shr(k + 1).unwrap_or(0)) & 1;
    let lo = 1u32.checked_shl(k).ok_or(Error::TreeMathOverflow)?;
    let step = b.checked_shl(k + 1).ok_or(Error::TreeMathOverflow)?;
    (x | lo).checked_sub(step).ok_or(Error::TreeMathOverflow)
}

/// Parent of node `x` within a tree of `n_leaves` leaves.
pub fn parent(x: u32, n_leaves: u32) -> Result<u32> {
    let w = node_width(n_leaves)?;
    if x >= w {
        return Err(Error::NodeOutOfBounds);
    }
    if x == root(n_leaves)? {
        return Err(Error::RootHasNoParent);
    }
    let mut p = parent_step(x)?;
    while p >= w {
        p = parent_step(p)?;
    }
    Ok(p)
}

/// Sibling of node `x` within a tree of `n_leaves` leaves.
pub fn sibling(x: u32, n_leaves: u32) -> Result<u32> {
    let p = parent(x, n_leaves)?;
    if x < p {
        right(p, n_leaves)
    } else {
        left(p)
    }
}

/// Direct path from node `x` (exclusive) to root (inclusive).
pub fn direct_path(mut x: u32, n_leaves: u32) -> Result<Vec<u32>> {
    let w = node_width(n_leaves)?;
    if x >= w {
        return Err(Error::NodeOutOfBounds);
    }
    let r = root(n_leaves)?;
    let mut path = Vec::new();
    while x != r {
        x = parent(x, n_leaves)?;
        path.push(x);
    }
    Ok(path)
}

/// Copath of node `x`: sibling of each node along `[x] ++ direct_path(x)[..-1]`.
pub fn copath(x: u32, n_leaves: u32) -> Result<Vec<u32>> {
    let mut path = direct_path(x, n_leaves)?;
    if path.is_empty() {
        return Ok(Vec::new());
    }
    path.insert(0, x);
    path.pop();
    let mut out = Vec::with_capacity(path.len());
    for node in path {
        out.push(sibling(node, n_leaves)?);
    }
    Ok(out)
}

/// Lowest common ancestor of two distinct nodes `x` and `y`.
pub fn common_ancestor(x: u32, y: u32) -> Result<u32> {
    let (lx, ly) = (level(x) + 1, level(y) + 1);
    if lx <= ly && x.checked_shr(ly).unwrap_or(0) == y.checked_shr(ly).unwrap_or(0) {
        return Ok(y);
    }
    if ly <= lx && x.checked_shr(lx).unwrap_or(0) == y.checked_shr(lx).unwrap_or(0) {
        return Ok(x);
    }
    let (mut xn, mut yn) = (x, y);
    let mut k = 0u32;
    while xn != yn {
        xn >>= 1;
        yn >>= 1;
        k += 1;
    }
    let prefix = xn.checked_shl(k).ok_or(Error::TreeMathOverflow)?;
    let suffix = (1u32.checked_shl(k - 1).ok_or(Error::TreeMathOverflow)?) - 1;
    Ok(prefix + suffix)
}

/// Whether `leaf` (leaf index) lies within the subtree rooted at node `node`.
pub fn leaf_in_subtree(leaf: u32, node: u32) -> Result<bool> {
    let x = leaf_to_node(leaf)?;
    let k = level(node);
    if k == 0 {
        return Ok(x == node);
    }
    let shift = k + 1;
    if shift >= 32 {
        return Ok(true);
    }
    Ok((x >> shift) == (node >> shift))
}

/// Inclusive range of leaf indices `(first_leaf, last_leaf)` in the subtree of `node`
/// within a tree of `n_leaves` leaves.
pub fn subtree_leaf_range(node: u32, n_leaves: u32) -> Result<(u32, u32)> {
    let w = node_width(n_leaves)?;
    if node >= w {
        return Err(Error::NodeOutOfBounds);
    }
    let k = level(node);
    if k == 0 {
        let l = node / 2;
        return Ok((l, l));
    }
    let span = 1u32.checked_shl(k).ok_or(Error::TreeMathOverflow)?;
    let left_most = node.checked_sub(span - 1).ok_or(Error::TreeMathOverflow)?;
    let right_most = node
        .checked_add(span - 1)
        .unwrap_or(w - 1)
        .min(w - 1);
    Ok((left_most / 2, right_most / 2))
}

/// Smallest power of 2 greater than or equal to `n` (returns `0` for `0`).
#[inline]
pub fn next_pow2(n: u32) -> Result<u32> {
    if n == 0 {
        return Ok(0);
    }
    n.checked_next_power_of_two().ok_or(Error::TreeMathOverflow)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn basic_tree_math_invariants() {
        for n in 1u32..=32 {
            let w = node_width(n).unwrap();
            assert_eq!(leaf_count(w).unwrap(), n);
            let r = root(n).unwrap();
            assert!(r < w);
            assert!(parent(r, n).is_err());
            for x in 0..w {
                if x != r {
                    let p = parent(x, n).unwrap();
                    let s = sibling(x, n).unwrap();
                    assert_ne!(x, s);
                    assert_eq!(parent(s, n).unwrap(), p);
                    if x < p {
                        assert_eq!(left(p).unwrap(), x);
                        assert_eq!(right(p, n).unwrap(), s);
                    } else {
                        assert_eq!(right(p, n).unwrap(), x);
                        assert_eq!(left(p).unwrap(), s);
                    }
                }
                let dp = direct_path(x, n).unwrap();
                let cp = copath(x, n).unwrap();
                assert_eq!(dp.len(), cp.len());
                for node in &dp {
                    assert!(!cp.contains(node));
                }
            }
        }
    }
}
