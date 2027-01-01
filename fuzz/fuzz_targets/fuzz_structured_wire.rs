#![no_main]

use libfuzzer_sys::fuzz_target;
use rmls_fuzz::structured_wire::run_structured_wire_fuzz;

#[cfg(feature = "libcrux-pq")]
type ActiveProvider = rmls::crypto::LibcruxPqProvider;
#[cfg(not(feature = "libcrux-pq"))]
type ActiveProvider = rmls::crypto::RustCryptoProvider;

fuzz_target!(|data: &[u8]| {
    run_structured_wire_fuzz::<ActiveProvider>(data);
});
