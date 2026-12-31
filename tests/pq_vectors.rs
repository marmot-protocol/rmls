//! Official Published Post-Quantum & Classical Known-Answer Tests (KATs)
//! verified identically on BOTH `RustCryptoProvider` and `LibcruxPqProvider`:
//! 1. Official IETF `draft-connolly-cfrg-xwing-kem` JSON vectors (`fixtures/pq/xwing-test-vectors.json`)
//!    testing byte-for-byte X-Wing (`0x647a`) KeyGen, Encap, Decap, and HPKE Base Seal/Open.
//! 2. Official NIST FIPS 203 `ML-KEM-768` deterministic KeyGen, Encaps, Decaps, §7.3 implicit
//!    rejection, and §7.2 non-canonical modulus (`>= 3329`) encapsulation-key rejection.
//! 3. Official NIST FIPS 204 / RFC 9881 `ML-DSA-44` KeyGen, deterministic Sign, Verify, and tamper rejection.
//! 4. RFC 8032 Ed25519 weak/small-order key rejection and RFC 7748 X25519 small-order rejection.

use rand_core::{TryCryptoRng, TryRng};
use serde_json::Value;

use rmls::crypto::{CryptoProvider, RustCryptoProvider};
#[cfg(feature = "libcrux-pq")]
use rmls::crypto::LibcruxPqProvider;
use rmls::hpke;
use rmls::types::{CipherSuite, Error};

fn unhex(s: &str) -> Vec<u8> {
    hex::decode(s).expect("valid hex")
}

/// Deterministic RNG feeding exact KAT bytes (`eseed` for X-Wing, `[0u8; 32]` for ML-DSA-44).
struct SliceRng<'a> {
    bytes: &'a [u8],
    pos: usize,
}
impl<'a> SliceRng<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }
}
impl TryRng for SliceRng<'_> {
    type Error = core::convert::Infallible;
    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        let mut b = [0u8; 4];
        self.try_fill_bytes(&mut b)?;
        Ok(u32::from_le_bytes(b))
    }
    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        let mut b = [0u8; 8];
        self.try_fill_bytes(&mut b)?;
        Ok(u64::from_le_bytes(b))
    }
    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), Self::Error> {
        let end = self.pos + dest.len();
        assert!(end <= self.bytes.len(), "SliceRng exhausted");
        dest.copy_from_slice(&self.bytes[self.pos..end]);
        self.pos = end;
        Ok(())
    }
}
impl TryCryptoRng for SliceRng<'_> {}

fn run_pq_kats<P: CryptoProvider>() {
    let s_0010 = CipherSuite::Mls128XwingAes128GcmSha256Ed25519;
    let s_0020 = CipherSuite::Mls256XwingChacha20Poly1305Sha384MlDsa44;
    let s_0001 = CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519;

    // 1. Official IETF `draft-connolly-cfrg-xwing-kem` JSON test vectors (all 3 vectors)
    let raw = std::fs::read_to_string("fixtures/pq/xwing-test-vectors.json")
        .expect("read fixtures/pq/xwing-test-vectors.json");
    let vecs: Vec<Value> = serde_json::from_str(&raw).expect("valid xwing json");
    assert_eq!(vecs.len(), 3);

    for (i, v) in vecs.iter().enumerate() {
        let seed: [u8; 32] = unhex(v["seed"].as_str().unwrap()).try_into().unwrap();
        let sk_want: [u8; 32] = unhex(v["sk"].as_str().unwrap()).try_into().unwrap();
        let eseed = unhex(v["eseed"].as_str().unwrap());
        let ss_want = unhex(v["ss"].as_str().unwrap());
        let pk_want = unhex(v["pk"].as_str().unwrap());
        let ct_want = unhex(v["ct"].as_str().unwrap());
        assert_eq!(seed, sk_want);

        for suite in [s_0010, s_0020] {
            // Raw X-Wing KeyGen from 32-byte private seed matches published `pk` byte-for-byte
            let pk_got = hpke::public_from_private::<P>(suite, &seed).expect("xwing pub_from_priv");
            assert_eq!(pk_got, pk_want, "vec {i} pk mismatch");
            // HPKE DeriveKeyPair(ikm) roundtrips deterministically with public_from_private
            let (dkp_sk, dkp_pk) = hpke::derive_key_pair::<P>(suite, &seed).expect("hpke dkp");
            assert_eq!(
                hpke::public_from_private::<P>(suite, dkp_sk.as_array()).expect("dkp pub"),
                dkp_pk
            );

            // Deterministic Encap using exact 64-byte `eseed` = (m_MLKEM[32] || ek_X25519[32])
            let mut rng = SliceRng::new(&eseed);
            let (ct_got, ss_got) = hpke::encap::<P>(suite, &pk_want, &mut rng)
                .expect("xwing encap");
            assert_eq!(ct_got, ct_want, "vec {i} ct mismatch");
            assert_eq!(ss_got.as_slice(), ss_want.as_slice(), "vec {i} encap ss mismatch");

            // Decap matches exact published shared secret
            let ss_dec = hpke::decap::<P>(suite, &seed, &ct_want).expect("xwing decap");
            assert_eq!(ss_dec.as_slice(), ss_want.as_slice(), "vec {i} decap ss mismatch");

            // Full HPKE Base Seal/Open roundtrip on this X-Wing keypair
            let mut rng2 = SliceRng::new(&eseed);
            let ct_hpke = hpke::seal_base::<P>(
                suite,
                &pk_want,
                b"hpke-pq-kat-info",
                b"hpke-pq-kat-aad",
                b"post-quantum mls kat payload",
                &mut rng2,
            )
            .expect("hpke seal");
            assert_eq!(ct_hpke.kem_output, ct_want);
            let pt = hpke::open_base::<P>(
                suite,
                &seed,
                &ct_hpke,
                b"hpke-pq-kat-info",
                b"hpke-pq-kat-aad",
            )
            .expect("hpke open");
            assert_eq!(pt.as_slice(), b"post-quantum mls kat payload");
        }
    }

    // 2. Official NIST FIPS 203 `ML-KEM-768` deterministic KAT + implicit rejection + modulus check
    let mut seed64 = [0u8; 64];
    for (i, b) in seed64.iter_mut().enumerate() {
        *b = (i + 1) as u8;
    }
    let ek = P::mlkem768_pk_from_seed(&seed64);
    assert_eq!(ek.len(), 1184);
    assert_eq!(
        P::hash(s_0001, &ek),
        unhex("db4782927013b79c13111f87949d9c9d39ca8c25dd52155d98d6e7f2bad55087")
    );

    let mut m32 = [0u8; 32];
    for (i, b) in m32.iter_mut().enumerate() {
        *b = (0xa0 + i) as u8;
    }
    let (ct, ss) = P::mlkem768_encaps(&ek, &m32).expect("mlkem768 encap");
    assert_eq!(
        P::hash(s_0001, &ct),
        unhex("4e64f9db7d00627a785861ec2254c7cfb9ae755254f955f4f1f443238aef7fbd")
    );
    assert_eq!(
        ss.as_slice(),
        unhex("ff5ae4b37999cac26ae37ae95f0d09c598ae187839b2140bfc81909667d3b61e").as_slice()
    );
    let ss_dec = P::mlkem768_decaps(&seed64, &ct).expect("mlkem768 decap");
    assert_eq!(ss_dec.as_slice(), ss.as_slice());

    // FIPS 203 §7.3 implicit rejection on corrupted ciphertext (must match exact published secret!)
    let mut bad_ct = ct.clone();
    bad_ct[0] ^= 0xff;
    let implicit_rej = P::mlkem768_decaps(&seed64, &bad_ct).expect("implicit rej");
    assert_eq!(
        implicit_rej.as_slice(),
        unhex("b75651f2b18082292d736357d4a2d6c58d5095a9817cc246d9a7434e02ffcff0").as_slice()
    );

    // FIPS 203 §7.2 non-canonical ML-KEM-768 encapsulation key (12-bit coeff = 0xfff >= 3329) MUST fail!
    let mut bad_ek = ek.clone();
    bad_ek[0] = 0xff;
    bad_ek[1] |= 0x0f;
    assert!(matches!(P::mlkem768_encaps(&bad_ek, &m32), Err(Error::InvalidPublicKey)));
    assert!(matches!(P::mlkem768_validate_pk(&bad_ek), Err(Error::InvalidPublicKey)));
    let mut bad_xwing_pk = vec![0u8; 1216];
    bad_xwing_pk[..1184].copy_from_slice(&bad_ek);
    bad_xwing_pk[1184..].copy_from_slice(&[9u8; 32]);
    assert!(matches!(
        hpke::validate_public_key::<P>(s_0020, &bad_xwing_pk),
        Err(Error::InvalidPublicKey)
    ));

    // 3. Official NIST FIPS 204 / RFC 9881 `ML-DSA-44` deterministic KAT
    let mut dsa_seed = [0u8; 32];
    for (i, b) in dsa_seed.iter_mut().enumerate() {
        *b = i as u8;
    }
    let dsa_pk = P::sig_public_key(s_0020, &dsa_seed);
    assert_eq!(dsa_pk.len(), 1312);
    assert_eq!(
        &dsa_pk[..32],
        unhex("d7b2b47254aae0db45e7930d4a98d2c97d8f1397d1789dafa17024b316e9bec9").as_slice()
    );
    assert_eq!(
        &dsa_pk[1280..1312],
        unhex("2202766151f16a965f9f81ece76cc070b55869e4db9784cf05c830b3242c8312").as_slice()
    );
    assert_eq!(
        P::hash(s_0001, &dsa_pk),
        unhex("9f107644c1084526af3bc8098680b05499a2325a644e388fb4f970e058d19d46")
    );
    P::validate_sig_key(s_0020, &dsa_pk).expect("valid mldsa44 pk");

    let dsa_msg = b"FIPS 204 ML-DSA-44 KAT message";
    let zero_rnd = [0u8; 32];
    let mut zero_rng = SliceRng::new(&zero_rnd);
    let dsa_sig = P::sign_raw(s_0020, &dsa_seed, dsa_msg, &mut zero_rng).expect("mldsa44 sign");
    assert_eq!(dsa_sig.len(), 2420);
    assert_eq!(
        &dsa_sig[..32],
        unhex("1ce78dbfc80f5425dfdaa111555c7ae8d9c5e902a7fc912719b7c8d62a34be10").as_slice()
    );
    assert_eq!(
        &dsa_sig[2388..2420],
        unhex("22273949868f9bb7b9c5cdd0dc00000000000000000000000000000014203041").as_slice()
    );
    assert_eq!(
        P::hash(s_0001, &dsa_sig),
        unhex("7a53a4c36aa01bfef1457f455a2d68ba8d1fd90beb27741151e06a3a32dc4033")
    );
    P::verify_raw(s_0020, &dsa_pk, dsa_msg, &dsa_sig).expect("mldsa44 verify");
    assert!(P::verify_raw(s_0020, &dsa_pk, b"tampered", &dsa_sig).is_err());

    // 4. Classical small-order key rejections (Ed25519 weak keys + X25519 low-order points)
    let ed_weak_points: [[u8; 32]; 3] = [
        [0u8; 32],
        {
            let mut p = [0u8; 32];
            p[0] = 1; // identity point
            p
        },
        {
            let mut p = [0xffu8; 32];
            p[31] = 0x7f; // non-canonical y >= p
            p
        },
    ];
    for wp in &ed_weak_points {
        assert!(P::validate_sig_key(s_0001, wp).is_err(), "weak Ed25519 pk must be rejected");
    }
    let sk_test = [0x42u8; 32];
    let x25519_low_order: [[u8; 32]; 2] = [
        [0u8; 32],
        {
            let mut p = [0u8; 32];
            p[0] = 1;
            p
        },
    ];
    for lo in &x25519_low_order {
        assert!(P::x25519_dh(&sk_test, lo).is_err(), "low-order X25519 pk must fail");
    }
}

#[test]
fn pq_and_classical_kats_rustcrypto() {
    run_pq_kats::<RustCryptoProvider>();
}

#[cfg(feature = "libcrux-pq")]
#[test]
fn pq_and_classical_kats_libcrux_pq() {
    run_pq_kats::<LibcruxPqProvider>();
}
