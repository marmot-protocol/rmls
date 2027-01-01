//! Shared fuzzing utilities for `rmls`:
//! - `FastMockCryptoProvider` (fuzz-only fast deterministic `CryptoProvider` for high-throughput stateful fuzzing)
//! - Generic stateful protocol driver shared by `fuzz_stateful_group` (real crypto) and
//!   `fuzz_stateful_protocol_fast` (mock crypto) with a shared byte-stream format
//! - Structure-aware semantic wire mutator (`structured_wire`)

pub mod mock_crypto;
pub mod stateful;
pub mod structured_wire;

use rand_core::{TryCryptoRng, TryRng};

/// Deterministic LCG RNG used across fuzz harnesses for reproducible corpus replay.
pub struct FuzzRng(pub u64);

impl TryRng for FuzzRng {
    type Error = core::convert::Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        Ok(self.try_next_u64()? as u32)
    }

    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        Ok(self.0)
    }

    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), Self::Error> {
        for c in dest.chunks_mut(8) {
            let b = self.try_next_u64()?.to_le_bytes();
            c.copy_from_slice(&b[..c.len()]);
        }
        Ok(())
    }
}

impl TryCryptoRng for FuzzRng {}
