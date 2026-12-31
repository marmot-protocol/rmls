#![no_main]

use std::sync::OnceLock;

use libfuzzer_sys::fuzz_target;
use rand_core::{Rng, TryCryptoRng, TryRng};
use rmls::codec::{Decode, Encode};
use rmls::commit::KeyPackageSecrets;
use rmls::extensions::{
    ExtensionSite, decode_app_ack, decode_dictionary, decode_safe_aad, encode_app_ack,
    encode_dictionary, encode_safe_aad, validate_media_type_list,
};
use rmls::framing::{MlsMessage, peek_wire_header, peek_wire_header_exact};
use rmls::group::{Group, GroupConfig};
use rmls::proposals::{Commit, Proposal};
use rmls::tree::RatchetTree;
use rmls::types::{
    Capabilities, CipherSuite, Credential, GroupContext, GroupInfo, GroupSecrets, KeyPackage,
    LeafNode, Lifetime, ParentNode, UpdatePath, Welcome,
};

#[cfg(feature = "libcrux-pq")]
type ActiveProvider = rmls::crypto::LibcruxPqProvider;
#[cfg(not(feature = "libcrux-pq"))]
type ActiveProvider = rmls::crypto::RustCryptoProvider;

struct FixRng(u64);
impl TryRng for FixRng {
    type Error = core::convert::Infallible;
    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        Ok(self.try_next_u64()? as u32)
    }
    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1);
        Ok(self.0)
    }
    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), Self::Error> {
        for b in dest.iter_mut() {
            *b = (self.try_next_u64()? >> 32) as u8;
        }
        Ok(())
    }
}
impl TryCryptoRng for FixRng {}

struct WireFixture {
    suite: CipherSuite,
    group: Group<ActiveProvider>,
    kp: KeyPackage,
    kp_sec: KeyPackageSecrets,
    seed: [u8; 32],
}

fn build_fixture(suite: CipherSuite, seed_tag: u64) -> WireFixture {
    let mut rng = FixRng(0xCAFE_BABE ^ seed_tag);
    let mut seed = [0u8; 32];
    let mut bseed = [0u8; 32];
    rng.fill_bytes(&mut seed);
    rng.fill_bytes(&mut bseed);
    let caps = Capabilities::default_for_suite(suite);
    let lt = Lifetime {
        not_before: 0,
        not_after: 10_000_000,
    };
    let group = Group::<ActiveProvider>::create(
        suite,
        b"fuzz-wire-gid".to_vec(),
        Credential::Basic(b"alice".to_vec()),
        &seed,
        caps.clone(),
        lt,
        vec![],
        vec![],
        GroupConfig::default(),
        &mut rng,
    )
    .expect("fixture group");
    let (kp, kp_sec) = Group::<ActiveProvider>::create_key_package(
        suite,
        Credential::Basic(b"bob".to_vec()),
        &bseed,
        caps,
        lt,
        vec![],
        vec![],
        &mut rng,
    )
    .expect("fixture kp");
    WireFixture {
        suite,
        group,
        kp,
        kp_sec,
        seed: bseed,
    }
}

fn fixtures() -> &'static [WireFixture; 4] {
    static FIX: OnceLock<[WireFixture; 4]> = OnceLock::new();
    FIX.get_or_init(|| {
        [
            build_fixture(CipherSuite::ALL[0], 0x0001),
            build_fixture(CipherSuite::ALL[1], 0x0003),
            build_fixture(CipherSuite::ALL[2], 0x0010),
            build_fixture(CipherSuite::ALL[3], 0x0020),
        ]
    })
}

fuzz_target!(|data: &[u8]| {
    let suite_idx = (data.first().copied().unwrap_or(0) as usize) % 4;
    let fix = &fixtures()[suite_idx];

    let _ = peek_wire_header(data);
    let _ = peek_wire_header_exact(data);

    if let Ok(msg) = MlsMessage::from_bytes(data) {
        let reencoded = msg.to_bytes().expect("valid decoded MlsMessage must re-encode");
        assert_eq!(reencoded, data);
        let hdr = peek_wire_header_exact(&reencoded).expect("valid MlsMessage must peek exact");
        assert_eq!(hdr.wire_format, msg.wire_format());
    }

    if let Ok(tree) = RatchetTree::decode_wire(data) {
        let reencoded = tree.encode_wire().expect("decoded tree must re-encode");
        assert_eq!(reencoded, data);
        let _ = tree.validate::<ActiveProvider>(fix.suite, b"fuzz-wire-gid");
    }

    // Standalone struct roundtrip & invariant assertions (F-41)
    if let Ok(ln) = LeafNode::from_bytes(data) {
        assert_eq!(ln.to_bytes().expect("leaf_node re-encode"), data);
    }
    if let Ok(pn) = ParentNode::from_bytes(data) {
        assert!(!pn.unmerged_leaves.windows(2).any(|w| w[1] <= w[0]));
        assert_eq!(pn.to_bytes().expect("parent_node re-encode"), data);
    }
    if let Ok(gc) = GroupContext::from_bytes(data) {
        assert_eq!(gc.to_bytes().expect("group_context re-encode"), data);
    }
    if let Ok(up) = UpdatePath::from_bytes(data) {
        assert_eq!(up.to_bytes().expect("update_path re-encode"), data);
    }

    if let Ok(prop) = Proposal::from_bytes(data) {
        let reencoded = prop.to_bytes().expect("decoded proposal must re-encode");
        assert_eq!(reencoded, data);
        let _ = prop.validate_syntax();
    }

    if let Ok(commit) = Commit::from_bytes(data) {
        let reencoded = commit.to_bytes().expect("decoded commit must re-encode");
        assert_eq!(reencoded, data);
    }

    if let Ok(w) = Welcome::from_bytes(data) {
        assert_eq!(w.to_bytes().expect("welcome re-encode"), data);
    }
    if let Ok(gi) = GroupInfo::from_bytes(data) {
        assert_eq!(gi.to_bytes().expect("group_info re-encode"), data);
    }
    if let Ok(kp) = KeyPackage::from_bytes(data) {
        assert_eq!(kp.to_bytes().expect("key_package re-encode"), data);
    }
    if let Ok(gs) = GroupSecrets::from_bytes(data) {
        assert_eq!(gs.to_bytes().expect("group_secrets re-encode"), data);
    }
    if let Ok(aad) = decode_safe_aad(data) {
        assert_eq!(encode_safe_aad(&aad).expect("safe_aad re-encode"), data);
    }
    if let Ok(ack) = decode_app_ack(data) {
        assert_eq!(encode_app_ack(&ack).expect("app_ack re-encode"), data);
    }
    let _ = validate_media_type_list(data);
    for site in [
        ExtensionSite::LeafNode,
        ExtensionSite::GroupContext,
        ExtensionSite::KeyPackage,
        ExtensionSite::GroupInfo,
    ] {
        if let Ok(dict) = decode_dictionary(data, site) {
            assert_eq!(encode_dictionary(&dict).expect("dict re-encode"), data);
        }
    }

    // Exercise real untrusted-wire Group entrypoints across all 4 suites (must never panic!)
    let mut g = fix.group.clone();
    let _ = g.process_message(data, Some(100), &|_| None);
    let _ = Group::<ActiveProvider>::join_from_welcome(
        data,
        &fix.kp,
        &fix.kp_sec,
        None,
        GroupConfig::default(),
        &|_| None,
    );
    let mut ext_rng = FixRng(0x1234 ^ u64::from(fix.suite.id()));
    let _ = Group::<ActiveProvider>::join_by_external_commit(
        data,
        None,
        Credential::Basic(b"ext".to_vec()),
        &fix.seed,
        Capabilities::default_for_suite(fix.suite),
        vec![],
        vec![],
        vec![],
        GroupConfig::default(),
        &|_| None,
        &mut ext_rng,
    );
});
