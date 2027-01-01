#![no_main]

use libfuzzer_sys::fuzz_target;
use rmls_fuzz::mock_crypto::FastMockCryptoProvider;
use rmls_fuzz::stateful::{StatefulLimits, run_stateful_fuzz};

fuzz_target!(|data: &[u8]| {
    run_stateful_fuzz::<FastMockCryptoProvider>(data, StatefulLimits::FAST_MOCK);
});
