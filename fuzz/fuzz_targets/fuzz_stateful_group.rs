#![no_main]

use libfuzzer_sys::fuzz_target;
use rmls_fuzz::stateful::{StatefulLimits, run_stateful_fuzz};

#[cfg(feature = "libcrux-pq")]
type ActiveProvider = rmls::crypto::LibcruxPqProvider;
#[cfg(not(feature = "libcrux-pq"))]
type ActiveProvider = rmls::crypto::RustCryptoProvider;

fuzz_target!(|data: &[u8]| {
    run_stateful_fuzz::<ActiveProvider>(data, StatefulLimits::REAL_CRYPTO);
});
