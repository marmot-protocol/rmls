#![no_main]

use libfuzzer_sys::fuzz_target;
use rand_core::{Rng, TryCryptoRng, TryRng};
use rmls::codec::{Encode, Writer};
use rmls::crypto::CryptoProvider;
use rmls::framing::{
    FramedContentAuthData, FramedContentBody, MlsMessage, MlsMessageBody, PrivateMessage,
    SenderData,
};
use rmls::group::{Group, GroupConfig, ProcessedMessage, StagedCommit};
use rmls::proposals::Proposal;
use rmls::secret_tree::{SecretTree, apply_reuse_guard};
use rmls::snapshot::decode_snapshot;
use rmls::types::{
    Capabilities, CipherSuite, ContentType, Credential, Error, Lifetime, ProtocolVersion,
};

#[cfg(feature = "libcrux-pq")]
type ActiveProvider = rmls::crypto::LibcruxPqProvider;
#[cfg(not(feature = "libcrux-pq"))]
type ActiveProvider = rmls::crypto::RustCryptoProvider;

struct FuzzRng(u64);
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

fuzz_target!(|data: &[u8]| {
    let mac_key = [0x42u8; 32];

    // 1a. Untrusted raw Snapshot v2 restore (and strict restore_verified) & StagedCommit::import (F-41)
    if let Ok(restored) = Group::<ActiveProvider>::restore(data, &mac_key, None, 0, 0) {
        let re = restored.snapshot(&mac_key).expect("re-snapshot");
        assert_eq!(re.as_slice(), data);
        let _ = Group::<ActiveProvider>::restore_verified(data, &mac_key, None, 0, 0);
        return;
    }
    let _ = StagedCommit::<ActiveProvider>::import(data, &mac_key, &[], 0);
    let _ = StagedCommit::<ActiveProvider>::import_verified(data, &mac_key, &[], 0);

    // 1b. Bypass Snapshot v2 / StagedCommit domain-separated HMAC wall (up to 2 MiB, F-41) so
    //     libFuzzer mutates directly into TLV decoding, decode_secret_tree, past_epochs, and StagedCommit!
    if !data.is_empty() && data.len() <= 2 * 1024 * 1024 {
        let payload = if data.len() > 36 && (&data[..4] == b"RMLS" || &data[..4] == b"RMSC") {
            &data[..data.len() - 32]
        } else {
            data
        };
        let mac = ActiveProvider::hmac_sha256_chunks(&mac_key, &[payload, &0u64.to_be_bytes()])
            .expect("hmac");
        let mut signed = Vec::with_capacity(payload.len() + 32);
        signed.extend_from_slice(payload);
        signed.extend_from_slice(&mac);
        if let Ok(restored) = Group::<ActiveProvider>::restore(&signed, &mac_key, None, 0, 0) {
            let re = restored.snapshot(&mac_key).expect("re-snapshot signed");
            assert_eq!(re.as_slice(), signed.as_slice());
        }
        let _ = Group::<ActiveProvider>::restore_verified(&signed, &mac_key, None, 0, 0);
        let _ = StagedCommit::<ActiveProvider>::import(&signed, &mac_key, &[], 0);
        let _ = StagedCommit::<ActiveProvider>::import_verified(&signed, &mac_key, &[], 0);
        if data.len() > 64 && (&data[..4] == b"RMLS" || &data[..4] == b"RMSC") {
            return;
        }
    }

    if data.len() < 4 {
        return;
    }

    // 2. Structured snapshot + messaging + out-of-order + NonzeroPadding no-burn + tamper check
    let suite = CipherSuite::ALL[(data[0] as usize) % 4];
    let seed = u64::from_le_bytes([
        data[0],
        data[1],
        data[2],
        data[3],
        data.get(4).copied().unwrap_or(1),
        data.get(5).copied().unwrap_or(2),
        data.get(6).copied().unwrap_or(3),
        data.get(7).copied().unwrap_or(4),
    ]);
    let mut rng = FuzzRng(seed);
    let mut a_seed = [0u8; 32];
    let mut b_seed = [0u8; 32];
    rng.fill_bytes(&mut a_seed);
    rng.fill_bytes(&mut b_seed);

    let caps = Capabilities::default_for_suite(suite);
    let lt = Lifetime {
        not_before: 1,
        not_after: 10_000_000,
    };
    let mut alice = Group::<ActiveProvider>::create(
        suite,
        b"fuzz-snap".to_vec(),
        Credential::Basic(b"a".to_vec()),
        &a_seed,
        caps.clone(),
        lt,
        vec![],
        vec![],
        GroupConfig::default(),
        &mut rng,
    )
    .expect("create");
    let (b_kp, b_sec) = Group::<ActiveProvider>::create_key_package(
        suite,
        Credential::Basic(b"b".to_vec()),
        &b_seed,
        caps,
        lt,
        vec![],
        vec![],
        &mut rng,
    )
    .expect("kp");
    let st = alice
        .create_commit(
            vec![Proposal::Add(Box::new(b_kp.clone()))],
            false,
            vec![],
            false,
            Some(100),
            &|_| None,
            &mut rng,
        )
        .expect("add");
    let w = st.welcome.clone().expect("w");
    alice.merge_staged_commit(st).expect("merge");
    let mut bob = Group::<ActiveProvider>::join_from_welcome(
        &w,
        &b_kp,
        &b_sec,
        None,
        GroupConfig::default(),
        &|_| None,
    )
    .expect("join");

    // NonzeroPadding attack at gen 0 before genuine messages (verifies zero ratchet burn)
    if (data[1] & 1) != 0 {
        let a_snap = alice.snapshot(&mac_key).expect("snap");
        let mut parsed = decode_snapshot::<ActiveProvider>(&a_snap, &mac_key, None, 0).expect("dec");
        let (_, gk) = parsed
            .secret_tree
            .next_send_key::<ActiveProvider>(0, ContentType::Application)
            .expect("key");
        let rg = [9, 8, 7, 6];
        let nonce = apply_reuse_guard(gk.nonce.as_array(), &rg);
        let mut pt = Writer::new();
        FramedContentBody::Application(b"bad".to_vec())
            .encode_body(&mut pt)
            .unwrap();
        FramedContentAuthData {
            signature: vec![0xAA; suite.sig_len()],
            confirmation_tag: None,
        }
        .encode_for(ContentType::Application, &mut pt)
        .unwrap();
        pt.write_bytes(&[0, 1]);
        let mut aad = Writer::new();
        aad.write_opaque(alice.group_id()).unwrap();
        aad.write_u64(alice.epoch());
        ContentType::Application.encode(&mut aad).unwrap();
        aad.write_opaque(&[]).unwrap();
        let ct = ActiveProvider::aead_seal(
            suite,
            gk.key.as_slice(),
            nonce.as_slice(),
            aad.as_slice(),
            pt.as_slice(),
        )
        .unwrap();
        let sd_gk = SecretTree::sender_data_key_nonce::<ActiveProvider>(
            suite,
            parsed.epoch_secrets.sender_data_secret.as_slice(),
            &ct,
        )
        .unwrap();
        let mut sd_aad = Writer::new();
        sd_aad.write_opaque(alice.group_id()).unwrap();
        sd_aad.write_u64(alice.epoch());
        ContentType::Application.encode(&mut sd_aad).unwrap();
        let enc_sd = ActiveProvider::aead_seal(
            suite,
            sd_gk.key.as_slice(),
            sd_gk.nonce.as_slice(),
            sd_aad.as_slice(),
            &SenderData {
                leaf_index: 0,
                generation: 0,
                reuse_guard: rg,
            }
            .to_bytes()
            .unwrap(),
        )
        .unwrap();
        let bad_wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::PrivateMessage(Box::new(PrivateMessage {
                group_id: alice.group_id().to_vec(),
                epoch: alice.epoch(),
                content_type: ContentType::Application,
                authenticated_data: vec![],
                encrypted_sender_data: enc_sd,
                ciphertext: ct,
            })),
        }
        .to_bytes()
        .unwrap();
        assert!(matches!(
            bob.process_message(&bad_wire, Some(100), &|_| None),
            Err(Error::NonzeroPadding)
        ));
    }

    // Encrypt 2 messages, deliver out-of-order with snapshot/restore_verified in between
    let m0 = alice
        .create_application_message(&data[..data.len().min(64)], vec![], &mut rng)
        .expect("enc0");
    let m1 = alice
        .create_application_message(&data[1..data.len().min(64)], vec![], &mut rng)
        .expect("enc1");

    // Tamper check on m1 (must always fail!)
    let mut bad_m1 = m1.clone();
    let flip = (data[2] as usize) % bad_m1.len();
    bad_m1[flip] ^= 0x01;
    assert!(bob.process_message(&bad_m1, Some(100), &|_| None).is_err());

    // Out-of-order decrypt m1 -> snapshot -> restore_verified -> decrypt m0
    let ProcessedMessage::Application { plaintext: p1, .. } = bob
        .process_message(&m1, Some(100), &|_| None)
        .expect("dec1")
    else {
        panic!("expected app");
    };
    assert_eq!(p1, &data[1..data.len().min(64)]);

    let b_snap = bob.snapshot(&mac_key).expect("bob snap");
    // Tampered snapshot rejected
    let mut bad_snap = b_snap.as_slice().to_vec();
    let bad_idx = flip % bad_snap.len();
    bad_snap[bad_idx] ^= 0x80;
    assert!(Group::<ActiveProvider>::restore(&bad_snap, &mac_key, None, 0, 0).is_err());

    let mut bob2 =
        Group::<ActiveProvider>::restore_verified(&b_snap, &mac_key, Some(alice.group_id()), 0, 0)
            .expect("restore_verified");
    let ProcessedMessage::Application { plaintext: p0, .. } = bob2
        .process_message(&m0, Some(100), &|_| None)
        .expect("dec0 after restore")
    else {
        panic!("expected app");
    };
    assert_eq!(p0, &data[..data.len().min(64)]);
});
