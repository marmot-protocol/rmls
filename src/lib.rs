#![forbid(unsafe_code)]
#![cfg_attr(not(test), deny(clippy::unwrap_used, clippy::expect_used, clippy::panic))]

pub mod codec;
pub mod commit;
pub mod crypto;
pub mod extensions;
pub mod framing;
pub mod group;
pub mod hpke;
pub mod key_schedule;
pub mod proposals;
pub mod secret_tree;
pub mod snapshot;
pub mod tree;
pub mod tree_math;
pub mod types;

#[cfg(kani)]
mod kani_proofs;

pub use crypto::{CryptoProvider, RustCryptoProvider};
#[cfg(feature = "libcrux-pq")]
pub use crypto::LibcruxPqProvider;
pub use framing::peek_wire_header;
pub use types::{CipherSuite, Error, ProtocolVersion, Result, SecretBytes, WireFormat, WireHeader};
