//! Full official IETF RFC 9420 MLS test vector suite (460/460 applicable vectors)
//! verified identically on both `RustCryptoProvider` and `LibcruxPqProvider`.

use serde_json::Value;
use std::collections::HashMap;
use std::fs;

use rmls::codec::{Decode, Encode, Reader, Writer};
use rmls::commit::KeyPackageSecrets;
use rmls::crypto::{
    CryptoProvider, RustCryptoProvider, derive_secret, expand_with_label, ref_hash,
    verify_with_label,
};
#[cfg(feature = "libcrux-pq")]
use rmls::crypto::LibcruxPqProvider;
use rmls::framing::{
    AuthenticatedContent, FramedContentBody, MlsMessage, MlsMessageBody,
    unprotect_private_message_peek, unprotect_public_message,
};
use rmls::group::{Group, GroupConfig, ProcessedMessage};
use rmls::hpke;
use rmls::key_schedule::{
    EpochSecrets, compute_confirmed_transcript_hash_raw, compute_interim_transcript_hash,
    compute_psk_secret, verify_confirmation_tag,
};
use rmls::proposals::{Commit, Proposal, make_key_package_ref};
use rmls::secret_tree::{RatchetLimits, SecretTree, derive_tree_secret};
use rmls::tree::{PrivateTreeKeys, RatchetTree};
use rmls::tree_math;
use rmls::types::{
    Capabilities, CipherSuite, ContentType, Credential, GroupContext, GroupInfo, GroupSecrets,
    HpkeCiphertext, LeafNode, LeafNodeSource, Lifetime, PreSharedKeyId, ProtocolVersion, Psk,
    ResumptionPskUsage, SecretArray, SecretBytes, UpdatePath,
};

fn load_json(name: &str) -> Vec<Value> {
    let path = format!("fixtures/ietf/{name}");
    let raw = fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {path} (run ./scripts/fetch-vectors.sh): {e}"));
    serde_json::from_str(&raw).expect("valid json")
}

fn unhex(s: &str) -> Vec<u8> {
    hex::decode(s).expect("valid hex")
}

fn parse_suite(v: &Value) -> Option<CipherSuite> {
    let id = v.get("cipher_suite")?.as_u64()? as u16;
    CipherSuite::from_u16(id).ok()
}

fn run_all_460_vectors<P: CryptoProvider>() {
    let mut total = 0usize;

    // 1. deserialization.json (14)
    for v in load_json("deserialization.json") {
        let hdr = unhex(v["vlbytes_header"].as_str().unwrap());
        let expected_len = v["length"].as_u64().unwrap() as u32;
        let mut r = Reader::new(&hdr);
        let got = r.read_varint().expect("decode varint");
        r.finish().expect("no trailing");
        assert_eq!(got, expected_len);
        let mut w = Writer::new();
        w.write_varint(expected_len as usize).expect("encode varint");
        assert_eq!(w.as_slice(), hdr.as_slice());
        total += 1;
    }

    // 2. tree-math.json (10)
    for v in load_json("tree-math.json") {
        let n_leaves = v["n_leaves"].as_u64().unwrap() as u32;
        let n_nodes = v["n_nodes"].as_u64().unwrap() as u32;
        assert_eq!(tree_math::node_width(n_leaves).unwrap(), n_nodes);
        assert_eq!(tree_math::leaf_count(n_nodes).unwrap(), n_leaves);
        assert_eq!(tree_math::root(n_leaves).unwrap(), v["root"].as_u64().unwrap() as u32);
        let left = v["left"].as_array().unwrap();
        let right = v["right"].as_array().unwrap();
        let parent = v["parent"].as_array().unwrap();
        let sibling = v["sibling"].as_array().unwrap();
        for x in 0..n_nodes {
            let xi = x as usize;
            match left[xi].as_u64() {
                Some(exp) => assert_eq!(tree_math::left(x).unwrap(), exp as u32),
                None => assert!(tree_math::left(x).is_err()),
            }
            match right[xi].as_u64() {
                Some(exp) => assert_eq!(tree_math::right(x, n_leaves).unwrap(), exp as u32),
                None => assert!(tree_math::right(x, n_leaves).is_err()),
            }
            match parent[xi].as_u64() {
                Some(exp) => assert_eq!(tree_math::parent(x, n_leaves).unwrap(), exp as u32),
                None => assert!(tree_math::parent(x, n_leaves).is_err()),
            }
            match sibling[xi].as_u64() {
                Some(exp) => assert_eq!(tree_math::sibling(x, n_leaves).unwrap(), exp as u32),
                None => assert!(tree_math::sibling(x, n_leaves).is_err()),
            }
        }
        total += 1;
    }

    // 3. crypto-basics.json (2)
    for v in load_json("crypto-basics.json") {
        let Some(suite) = parse_suite(&v) else { continue };
        let rh = &v["ref_hash"];
        assert_eq!(
            ref_hash::<P>(suite, rh["label"].as_str().unwrap().as_bytes(), &unhex(rh["value"].as_str().unwrap())).unwrap(),
            unhex(rh["out"].as_str().unwrap())
        );
        let ewl = &v["expand_with_label"];
        assert_eq!(
            expand_with_label::<P>(
                suite,
                &unhex(ewl["secret"].as_str().unwrap()),
                ewl["label"].as_str().unwrap().as_bytes(),
                &unhex(ewl["context"].as_str().unwrap()),
                ewl["length"].as_u64().unwrap() as usize
            ).unwrap().as_slice(),
            unhex(ewl["out"].as_str().unwrap()).as_slice()
        );
        let ds = &v["derive_secret"];
        assert_eq!(
            derive_secret::<P>(suite, &unhex(ds["secret"].as_str().unwrap()), ds["label"].as_str().unwrap().as_bytes()).unwrap().as_slice(),
            unhex(ds["out"].as_str().unwrap()).as_slice()
        );
        let dts = &v["derive_tree_secret"];
        assert_eq!(
            derive_tree_secret::<P>(
                suite,
                &unhex(dts["secret"].as_str().unwrap()),
                dts["label"].as_str().unwrap().as_bytes(),
                dts["generation"].as_u64().unwrap() as u32,
                dts["length"].as_u64().unwrap() as usize,
            ).unwrap().as_slice(),
            unhex(dts["out"].as_str().unwrap()).as_slice()
        );
        let swl = &v["sign_with_label"];
        verify_with_label::<P>(
            suite,
            &unhex(swl["pub"].as_str().unwrap()),
            swl["label"].as_str().unwrap().as_bytes(),
            &unhex(swl["content"].as_str().unwrap()),
            &unhex(swl["signature"].as_str().unwrap()),
        ).expect("sign_with_label verify");
        let enc = &v["encrypt_with_label"];
        let sk: [u8; 32] = unhex(enc["priv"].as_str().unwrap()).try_into().unwrap();
        let ct = HpkeCiphertext {
            kem_output: unhex(enc["kem_output"].as_str().unwrap()),
            ciphertext: unhex(enc["ciphertext"].as_str().unwrap()),
        };
        let pt = hpke::decrypt_with_label::<P>(
            suite,
            &sk,
            enc["label"].as_str().unwrap().as_bytes(),
            &unhex(enc["context"].as_str().unwrap()),
            &ct,
        ).expect("decrypt_with_label");
        assert_eq!(pt.as_slice(), unhex(enc["plaintext"].as_str().unwrap()).as_slice());

        // Also test forward sign_with_label + encrypt_with_label roundtrip & negative tamper rejection
        struct DetRng(u64);
        impl rand_core::TryRng for DetRng {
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
        impl rand_core::TryCryptoRng for DetRng {}
        let mut rng = DetRng(0x51a7_0001 + u64::from(suite.id()));
        let sig_priv: [u8; 32] = unhex(swl["priv"].as_str().unwrap())[..32].try_into().unwrap();
        let sig_label = swl["label"].as_str().unwrap().as_bytes();
        let sig_content = unhex(swl["content"].as_str().unwrap());
        let fresh_sig = rmls::crypto::sign_with_label::<P>(suite, &sig_priv, sig_label, &sig_content, &mut rng).unwrap();
        verify_with_label::<P>(suite, &unhex(swl["pub"].as_str().unwrap()), sig_label, &sig_content, &fresh_sig).unwrap();
        let mut bad_sig = fresh_sig.clone();
        bad_sig[0] ^= 0x01;
        assert!(verify_with_label::<P>(suite, &unhex(swl["pub"].as_str().unwrap()), sig_label, &sig_content, &bad_sig).is_err());

        let enc_pub = unhex(enc["pub"].as_str().unwrap());
        let enc_label = enc["label"].as_str().unwrap().as_bytes();
        let enc_ctx = unhex(enc["context"].as_str().unwrap());
        let enc_pt = unhex(enc["plaintext"].as_str().unwrap());
        let fresh_ct = hpke::encrypt_with_label::<P>(suite, &enc_pub, enc_label, &enc_ctx, &enc_pt, &mut rng).unwrap();
        let dec_pt = hpke::decrypt_with_label::<P>(suite, &sk, enc_label, &enc_ctx, &fresh_ct).unwrap();
        assert_eq!(dec_pt.as_slice(), enc_pt.as_slice());
        let mut bad_ct = fresh_ct;
        bad_ct.ciphertext[0] ^= 0x80;
        assert!(hpke::decrypt_with_label::<P>(suite, &sk, enc_label, &enc_ctx, &bad_ct).is_err());
        total += 1;
    }

    // 4. key-schedule.json (2)
    for v in load_json("key-schedule.json") {
        let Some(suite) = parse_suite(&v) else { continue };
        let mut init_secret = unhex(v["initial_init_secret"].as_str().unwrap());
        for ep in v["epochs"].as_array().unwrap() {
            let gc = unhex(ep["group_context"].as_str().unwrap());
            let cs = unhex(ep["commit_secret"].as_str().unwrap());
            let psk = unhex(ep["psk_secret"].as_str().unwrap());
            let es = EpochSecrets::derive::<P>(suite, &init_secret, &cs, &psk, &gc).unwrap();
            assert_eq!(es.joiner_secret.as_slice(), unhex(ep["joiner_secret"].as_str().unwrap()).as_slice());
            assert_eq!(es.welcome_secret.as_slice(), unhex(ep["welcome_secret"].as_str().unwrap()).as_slice());
            assert_eq!(es.sender_data_secret.as_slice(), unhex(ep["sender_data_secret"].as_str().unwrap()).as_slice());
            assert_eq!(es.encryption_secret.as_slice(), unhex(ep["encryption_secret"].as_str().unwrap()).as_slice());
            assert_eq!(es.exporter_secret.as_slice(), unhex(ep["exporter_secret"].as_str().unwrap()).as_slice());
            assert_eq!(es.epoch_authenticator.as_slice(), unhex(ep["epoch_authenticator"].as_str().unwrap()).as_slice());
            assert_eq!(es.external_secret.as_slice(), unhex(ep["external_secret"].as_str().unwrap()).as_slice());
            assert_eq!(es.confirmation_key.as_slice(), unhex(ep["confirmation_key"].as_str().unwrap()).as_slice());
            assert_eq!(es.membership_key.as_slice(), unhex(ep["membership_key"].as_str().unwrap()).as_slice());
            assert_eq!(es.resumption_psk.as_slice(), unhex(ep["resumption_psk"].as_str().unwrap()).as_slice());
            assert_eq!(es.init_secret.as_slice(), unhex(ep["init_secret"].as_str().unwrap()).as_slice());
            let (_, ext_pub) = es.external_key_pair::<P>(suite).unwrap();
            assert_eq!(ext_pub, unhex(ep["external_pub"].as_str().unwrap()));
            let exp = &ep["exporter"];
            let exported = es.export_secret::<P>(
                suite,
                exp["label"].as_str().unwrap().as_bytes(),
                &unhex(exp["context"].as_str().unwrap()),
                exp["length"].as_u64().unwrap() as usize,
            ).unwrap();
            assert_eq!(exported.as_slice(), unhex(exp["secret"].as_str().unwrap()).as_slice());
            init_secret = es.init_secret.as_slice().to_vec();
        }
        total += 1;
    }

    // 5. psk_secret.json (22)
    for v in load_json("psk_secret.json") {
        let Some(suite) = parse_suite(&v) else { continue };
        let mut psks = Vec::new();
        for p in v["psks"].as_array().unwrap() {
            let pid = PreSharedKeyId {
                psk: Psk::External(unhex(p["psk_id"].as_str().unwrap())),
                psk_nonce: unhex(p["psk_nonce"].as_str().unwrap()),
            };
            psks.push((pid, SecretBytes::new(unhex(p["psk"].as_str().unwrap()))));
        }
        let got = compute_psk_secret::<P>(suite, &psks).unwrap();
        assert_eq!(got.as_slice(), unhex(v["psk_secret"].as_str().unwrap()).as_slice());
        total += 1;
    }

    // 6. transcript-hashes.json (2)
    for v in load_json("transcript-hashes.json") {
        let Some(suite) = parse_suite(&v) else { continue };
        let ac = AuthenticatedContent::from_bytes(&unhex(v["authenticated_content"].as_str().unwrap())).unwrap();
        let interim_before = unhex(v["interim_transcript_hash_before"].as_str().unwrap());
        let fc_bytes = ac.content.to_bytes().unwrap();
        let confirmed = compute_confirmed_transcript_hash_raw::<P>(
            suite,
            &interim_before,
            ac.wire_format,
            &fc_bytes,
            &ac.auth.signature,
        ).unwrap();
        assert_eq!(confirmed, unhex(v["confirmed_transcript_hash_after"].as_str().unwrap()));
        verify_confirmation_tag::<P>(
            suite,
            &unhex(v["confirmation_key"].as_str().unwrap()),
            &confirmed,
            ac.auth.confirmation_tag.as_deref().unwrap(),
        ).unwrap();
        let interim_after = compute_interim_transcript_hash::<P>(
            suite,
            &confirmed,
            ac.auth.confirmation_tag.as_deref().unwrap(),
        ).unwrap();
        assert_eq!(interim_after, unhex(v["interim_transcript_hash_after"].as_str().unwrap()));
        total += 1;
    }

    // 7. secret-tree.json (6)
    for v in load_json("secret-tree.json") {
        let Some(suite) = parse_suite(&v) else { continue };
        let leaves = v["leaves"].as_array().unwrap();
        let n_leaves = leaves.len() as u32;
        let enc_sec = SecretBytes::new(unhex(v["encryption_secret"].as_str().unwrap()));
        let limits = RatchetLimits {
            max_forward_app: 100_000,
            max_forward_handshake: 100_000,
            max_skipped_keys: 16,
        };
        let mut st = SecretTree::new(suite, enc_sec, n_leaves, limits).unwrap();
        let sd = &v["sender_data"];
        let sd_gk = SecretTree::sender_data_key_nonce::<P>(
            suite,
            &unhex(sd["sender_data_secret"].as_str().unwrap()),
            &unhex(sd["ciphertext"].as_str().unwrap()),
        ).unwrap();
        assert_eq!(sd_gk.key.as_slice(), unhex(sd["key"].as_str().unwrap()).as_slice());
        assert_eq!(sd_gk.nonce.as_slice(), unhex(sd["nonce"].as_str().unwrap()).as_slice());

        for (li, gens) in leaves.iter().enumerate() {
            for entry in gens.as_array().unwrap() {
                let g = entry["generation"].as_u64().unwrap() as u32;
                let (app_gk, app_plan) = st.peek_receive_key::<P>(li as u32, None, ContentType::Application, g).unwrap();
                st.commit_receive_key::<P>(app_plan).unwrap();
                assert_eq!(app_gk.key.as_slice(), unhex(entry["application_key"].as_str().unwrap()).as_slice());
                assert_eq!(app_gk.nonce.as_slice(), unhex(entry["application_nonce"].as_str().unwrap()).as_slice());
                let (hs_gk, hs_plan) = st.peek_receive_key::<P>(li as u32, None, ContentType::Proposal, g).unwrap();
                st.commit_receive_key::<P>(hs_plan).unwrap();
                assert_eq!(hs_gk.key.as_slice(), unhex(entry["handshake_key"].as_str().unwrap()).as_slice());
                assert_eq!(hs_gk.nonce.as_slice(), unhex(entry["handshake_nonce"].as_str().unwrap()).as_slice());
            }
        }
        total += 1;
    }

    // 8. tree-operations.json (5)
    for v in load_json("tree-operations.json") {
        let Some(suite) = parse_suite(&v) else { continue };
        let mut tree = RatchetTree::decode_wire(&unhex(v["tree_before"].as_str().unwrap())).unwrap();
        assert_eq!(tree.tree_hash::<P>(suite).unwrap(), unhex(v["tree_hash_before"].as_str().unwrap()));
        let prop = Proposal::from_bytes(&unhex(v["proposal"].as_str().unwrap())).unwrap();
        let sender = v["proposal_sender"].as_u64().unwrap() as u32;
        match prop {
            Proposal::Add(kp) => {
                tree.add_leaf(kp.leaf_node).unwrap();
            }
            Proposal::Update(leaf) => {
                tree.update_leaf(sender, *leaf).unwrap();
            }
            Proposal::Remove(idx) => {
                tree.remove_leaf(idx).unwrap();
            }
            _ => panic!("unexpected proposal in tree-operations"),
        }
        assert_eq!(tree.encode_wire().unwrap(), unhex(v["tree_after"].as_str().unwrap()));
        assert_eq!(tree.tree_hash::<P>(suite).unwrap(), unhex(v["tree_hash_after"].as_str().unwrap()));
        total += 1;
    }

    // 9. tree-validation.json (28)
    for v in load_json("tree-validation.json") {
        let Some(suite) = parse_suite(&v) else { continue };
        let tree = RatchetTree::decode_wire(&unhex(v["tree"].as_str().unwrap())).unwrap();
        let gid = unhex(v["group_id"].as_str().unwrap());
        tree.validate::<P>(suite, &gid).expect("tree validation");
        let hashes = v["tree_hashes"].as_array().unwrap();
        let resolutions = v["resolutions"].as_array().unwrap();
        for x in 0..tree.width() {
            assert_eq!(
                tree.subtree_hash::<P>(suite, x, &[]).unwrap(),
                unhex(hashes[x as usize].as_str().unwrap())
            );
            let exp_res: Vec<u32> = resolutions[x as usize]
                .as_array()
                .unwrap()
                .iter()
                .map(|n| n.as_u64().unwrap() as u32)
                .collect();
            assert_eq!(tree.resolution(x).unwrap(), exp_res);
        }
        total += 1;
    }

    // 10. treekem.json (22)
    for v in load_json("treekem.json") {
        let Some(suite) = parse_suite(&v) else { continue };
        let base_tree = RatchetTree::decode_wire(&unhex(v["ratchet_tree"].as_str().unwrap())).unwrap();
        let gid = unhex(v["group_id"].as_str().unwrap());
        let epoch = v["epoch"].as_u64().unwrap();
        let cth = unhex(v["confirmed_transcript_hash"].as_str().unwrap());

        let mut leaf_privs: HashMap<u32, PrivateTreeKeys> = HashMap::new();
        for lp in v["leaves_private"].as_array().unwrap() {
            let idx = lp["index"].as_u64().unwrap() as u32;
            let mut pks = PrivateTreeKeys::new();
            let enc_priv: [u8; 32] = unhex(lp["encryption_priv"].as_str().unwrap()).try_into().unwrap();
            pks.set(tree_math::leaf_to_node(idx).unwrap(), SecretArray::new(enc_priv));
            for ps in lp["path_secrets"].as_array().unwrap() {
                let node = ps["node"].as_u64().unwrap() as u32;
                let secret = unhex(ps["path_secret"].as_str().unwrap());
                let node_sec = derive_secret::<P>(suite, &secret, b"node").unwrap();
                let (sk, _) = hpke::derive_key_pair::<P>(suite, node_sec.as_slice()).unwrap();
                pks.set(node, sk);
            }
            leaf_privs.insert(idx, pks);
        }

        for up_entry in v["update_paths"].as_array().unwrap() {
            let sender = up_entry["sender"].as_u64().unwrap() as u32;
            let up = UpdatePath::from_bytes(&unhex(up_entry["update_path"].as_str().unwrap())).unwrap();
            let expected_cs = unhex(up_entry["commit_secret"].as_str().unwrap());
            let expected_th = unhex(up_entry["tree_hash_after"].as_str().unwrap());

            let mut merged = base_tree.clone();
            merged.merge_update_path::<P>(suite, &gid, sender, &up, &[], false).unwrap();
            let th = merged.tree_hash::<P>(suite).unwrap();
            assert_eq!(th, expected_th);

            let gc = GroupContext {
                version: ProtocolVersion::Mls10,
                cipher_suite: suite,
                group_id: gid.clone(),
                epoch,
                tree_hash: th,
                confirmed_transcript_hash: cth.clone(),
                extensions: Vec::new(),
            };
            let gc_bytes = gc.to_bytes().unwrap();
            let ps_by_leaf = up_entry.get("path_secrets").and_then(|v| v.as_array());

            for (&own_leaf, pks) in &leaf_privs {
                if own_leaf == sender {
                    continue;
                }
                let mut pk_copy = pks.clone();
                let cs = merged.decap_path::<P>(suite, sender, own_leaf, &up, &gc_bytes, &[], &mut pk_copy).unwrap();
                assert_eq!(cs.as_slice(), expected_cs.as_slice());
                // Also verify the decrypted common-ancestor node key matches vector's path_secrets[own_leaf]
                if let Some(ps_hex) = ps_by_leaf.and_then(|a| a.get(own_leaf as usize)).and_then(|v| v.as_str()) {
                    let ps_bytes = unhex(ps_hex);
                    let node_sec = derive_secret::<P>(suite, &ps_bytes, b"node").unwrap();
                    let (exp_sk, _) = hpke::derive_key_pair::<P>(suite, node_sec.as_slice()).unwrap();
                    let anc = tree_math::common_ancestor(
                        tree_math::leaf_to_node(sender).unwrap(),
                        tree_math::leaf_to_node(own_leaf).unwrap(),
                    ).unwrap();
                    assert_eq!(pk_copy.get(anc).unwrap().as_slice(), exp_sk.as_slice());
                }
            }
        }
        total += 1;
    }

    // 11. messages.json (300) — strict codec roundtrip with explicit allowed-unsupported matching
    //     and exact decoded + skipped assertions across all 7 message fields, ratchet_tree, and all 7 proposals!
    let mut msg_decoded_counts = HashMap::<&str, usize>::new();
    let mut msg_skipped_counts = HashMap::<&str, usize>::new();
    let mut prop_decoded_counts = HashMap::<&str, usize>::new();
    let mut prop_skipped_counts = HashMap::<&str, usize>::new();
    let mut ratchet_tree_roundtrips = 0usize;
    let is_allowed_unsupported = |err: &rmls::types::Error| {
        matches!(
            err,
            rmls::types::Error::UnsupportedCipherSuite(_)
                | rmls::types::Error::UnsupportedProtocolVersion(_)
                | rmls::types::Error::UnsupportedProposalType(_)
                | rmls::types::Error::UnsupportedCredentialType(_)
        )
    };
    for v in load_json("messages.json") {
        let mut roundtrip_msg = |key: &'static str| {
            let raw = unhex(v[key].as_str().unwrap());
            match MlsMessage::from_bytes(&raw) {
                Ok(m) => {
                    assert_eq!(m.to_bytes().unwrap(), raw, "MlsMessage roundtrip mismatch on {key}");
                    *msg_decoded_counts.entry(key).or_default() += 1;
                }
                Err(e) if is_allowed_unsupported(&e) => {
                    *msg_skipped_counts.entry(key).or_default() += 1;
                }
                Err(e) => panic!("unexpected decode error on messages.json {key}: {e:?}"),
            }
        };
        roundtrip_msg("mls_welcome");
        roundtrip_msg("mls_group_info");
        roundtrip_msg("mls_key_package");
        roundtrip_msg("public_message_application");
        roundtrip_msg("public_message_proposal");
        roundtrip_msg("public_message_commit");
        roundtrip_msg("private_message");

        // Roundtrip ratchet_tree (300 entries)
        let rt_raw = unhex(v["ratchet_tree"].as_str().unwrap());
        match RatchetTree::decode_wire(&rt_raw) {
            Ok(rt) => {
                assert_eq!(rt.encode_wire().unwrap(), rt_raw);
                ratchet_tree_roundtrips += 1;
            }
            Err(e) if is_allowed_unsupported(&e) => {}
            Err(e) => panic!("unexpected ratchet_tree decode error: {e:?}"),
        }

        let gs_raw = unhex(v["group_secrets"].as_str().unwrap());
        assert_eq!(GroupSecrets::from_bytes(&gs_raw).unwrap().to_bytes().unwrap(), gs_raw);
        let c_raw = unhex(v["commit"].as_str().unwrap());
        match Commit::from_bytes(&c_raw) {
            Ok(c) => assert_eq!(c.to_bytes().unwrap(), c_raw),
            Err(e) if is_allowed_unsupported(&e) => {}
            Err(e) => panic!("unexpected commit decode error: {e:?}"),
        }
        // RFC 9420 messages.json stores standalone proposal payloads without the 2-byte ProposalType tag;
        // prepend the 2-byte ProposalType so all 1,900 applicable proposals roundtrip (200 skipped for unsupported suites).
        for (pk, ptype) in [
            ("add_proposal", 1u16),
            ("update_proposal", 2u16),
            ("remove_proposal", 3u16),
            ("pre_shared_key_proposal", 4u16),
            ("re_init_proposal", 5u16),
            ("external_init_proposal", 6u16),
            ("group_context_extensions_proposal", 7u16),
        ] {
            let payload = unhex(v[pk].as_str().unwrap());
            let mut framed = Vec::with_capacity(2 + payload.len());
            framed.extend_from_slice(&ptype.to_be_bytes());
            framed.extend_from_slice(&payload);
            match Proposal::from_bytes(&framed) {
                Ok(p) => {
                    assert_eq!(p.to_bytes().unwrap(), framed, "proposal roundtrip mismatch on {pk}");
                    *prop_decoded_counts.entry(pk).or_default() += 1;
                }
                Err(e) if is_allowed_unsupported(&e) => {
                    *prop_skipped_counts.entry(pk).or_default() += 1;
                }
                Err(e) => panic!("unexpected proposal decode error on {pk}: {e:?}"),
            }
        }
        total += 1;
    }
    assert_eq!(ratchet_tree_roundtrips, 300, "all 300 ratchet_tree entries must roundtrip");
    for (key, exp_ok, exp_skip) in [
        ("mls_welcome", 200usize, 100usize),
        ("mls_group_info", 200, 100),
        ("mls_key_package", 200, 100),
        ("public_message_proposal", 200, 100),
        ("public_message_application", 300, 0),
        ("public_message_commit", 300, 0),
        ("private_message", 300, 0),
    ] {
        assert_eq!(
            *msg_decoded_counts.get(key).unwrap_or(&0),
            exp_ok,
            "unexpected decoded count for messages.json.{key}"
        );
        assert_eq!(
            *msg_skipped_counts.get(key).unwrap_or(&0),
            exp_skip,
            "unexpected allowed-skip count for messages.json.{key}"
        );
    }
    for (key, exp_ok, exp_skip) in [
        ("add_proposal", 200usize, 100usize),
        ("update_proposal", 300, 0),
        ("remove_proposal", 300, 0),
        ("pre_shared_key_proposal", 300, 0),
        ("re_init_proposal", 200, 100),
        ("external_init_proposal", 300, 0),
        ("group_context_extensions_proposal", 300, 0),
    ] {
        assert_eq!(
            *prop_decoded_counts.get(key).unwrap_or(&0),
            exp_ok,
            "unexpected decoded count for messages.json.{key}"
        );
        assert_eq!(
            *prop_skipped_counts.get(key).unwrap_or(&0),
            exp_skip,
            "unexpected allowed-skip count for messages.json.{key}"
        );
    }

    // 12. message-protection.json (2)
    for v in load_json("message-protection.json") {
        let Some(suite) = parse_suite(&v) else { continue };
        let gc = GroupContext {
            version: ProtocolVersion::Mls10,
            cipher_suite: suite,
            group_id: unhex(v["group_id"].as_str().unwrap()),
            epoch: v["epoch"].as_u64().unwrap(),
            tree_hash: unhex(v["tree_hash"].as_str().unwrap()),
            confirmed_transcript_hash: unhex(v["confirmed_transcript_hash"].as_str().unwrap()),
            extensions: Vec::new(),
        };
        let sig_pub = unhex(v["signature_pub"].as_str().unwrap());
        let mk = unhex(v["membership_key"].as_str().unwrap());
        let enc_sec = SecretBytes::new(unhex(v["encryption_secret"].as_str().unwrap()));
        let sds = unhex(v["sender_data_secret"].as_str().unwrap());

        // Dummy tree with leaf 0 & leaf 1 holding sig_pub so private message verify succeeds
        let leaf = LeafNode {
            encryption_key: vec![1; 32],
            signature_key: sig_pub.clone(),
            credential: Credential::Basic(b"tester".to_vec()),
            capabilities: Capabilities::default_for_suite(suite),
            leaf_node_source: LeafNodeSource::KeyPackage(Lifetime { not_before: 0, not_after: 100 }),
            extensions: vec![],
            signature: vec![0; 64],
        };
        let mut tree = RatchetTree::new_single(leaf.clone());
        tree.add_leaf(leaf).unwrap();

        // Public proposal & commit
        for (field, expected_body_hex, expected_ct) in [
            ("proposal_pub", v["proposal"].as_str().unwrap(), ContentType::Proposal),
            ("commit_pub", v["commit"].as_str().unwrap(), ContentType::Commit),
        ] {
            let msg = MlsMessage::from_bytes(&unhex(v[field].as_str().unwrap())).unwrap();
            let MlsMessageBody::PublicMessage(pm) = msg.body else { panic!("expected public") };
            let ac = unprotect_public_message::<P>(suite, &pm, &gc, &mk, &sig_pub).unwrap();
            assert_eq!(ac.content.content_type(), expected_ct);
            let mut w = Writer::new();
            ac.content.body.encode_body(&mut w).unwrap();
            assert_eq!(w.as_slice(), unhex(expected_body_hex).as_slice());
        }

        // Private proposal, commit, application
        for (field, expected_body_hex, expected_ct) in [
            ("proposal_priv", v["proposal"].as_str().unwrap(), ContentType::Proposal),
            ("commit_priv", v["commit"].as_str().unwrap(), ContentType::Commit),
            ("application_priv", v["application"].as_str().unwrap(), ContentType::Application),
        ] {
            let st = SecretTree::new(suite, enc_sec.clone(), 2, RatchetLimits::default()).unwrap();
            let msg = MlsMessage::from_bytes(&unhex(v[field].as_str().unwrap())).unwrap();
            let MlsMessageBody::PrivateMessage(pm) = msg.body else { panic!("expected private") };
            let unprot = unprotect_private_message_peek::<P>(suite, &pm, &gc, &tree, &st, &sds, None).unwrap();
            assert_eq!(unprot.auth_content.content.content_type(), expected_ct);
            match unprot.auth_content.content.body {
                FramedContentBody::Application(data) => assert_eq!(data, unhex(expected_body_hex)),
                other => {
                    let mut w = Writer::new();
                    other.encode_body(&mut w).unwrap();
                    assert_eq!(w.as_slice(), unhex(expected_body_hex).as_slice());
                }
            }
        }
        // Negative check: RFC 9420 §6.2 forbids PublicMessage carrying Application data
        let mut fake_pub_app = MlsMessage::from_bytes(&unhex(v["proposal_pub"].as_str().unwrap())).unwrap();
        if let MlsMessageBody::PublicMessage(ref mut pm) = fake_pub_app.body {
            pm.content.body = FramedContentBody::Application(b"forbidden-public-app".to_vec());
            assert!(unprotect_public_message::<P>(suite, pm, &gc, &mk, &sig_pub).is_err());
        }
        // Negative check: flipping a byte in membership_tag or ciphertext MUST fail
        if let MlsMessageBody::PublicMessage(mut pm) =
            MlsMessage::from_bytes(&unhex(v["proposal_pub"].as_str().unwrap())).unwrap().body
        {
            if let Some(ref mut tag) = pm.membership_tag {
                tag[0] ^= 0x01;
            }
            assert!(unprotect_public_message::<P>(suite, &pm, &gc, &mk, &sig_pub).is_err());
        }
        if let MlsMessageBody::PrivateMessage(mut pm) =
            MlsMessage::from_bytes(&unhex(v["application_priv"].as_str().unwrap())).unwrap().body
        {
            pm.ciphertext[0] ^= 0x01;
            let st = SecretTree::new(suite, enc_sec.clone(), 2, RatchetLimits::default()).unwrap();
            assert!(unprotect_private_message_peek::<P>(suite, &pm, &gc, &tree, &st, &sds, None).is_err());
        }
        total += 1;
    }

    // 13. welcome.json (2)
    for v in load_json("welcome.json") {
        let Some(suite) = parse_suite(&v) else { continue };
        let kp_msg = MlsMessage::from_bytes(&unhex(v["key_package"].as_str().unwrap())).unwrap();
        let MlsMessageBody::KeyPackage(kp) = kp_msg.body else { panic!("expected kp") };
        let w_msg = MlsMessage::from_bytes(&unhex(v["welcome"].as_str().unwrap())).unwrap();
        let MlsMessageBody::Welcome(welcome) = w_msg.body else { panic!("expected welcome") };
        let init_priv: [u8; 32] = unhex(v["init_priv"].as_str().unwrap()).try_into().unwrap();
        let signer_pub = unhex(v["signer_pub"].as_str().unwrap());

        let kp_ref = make_key_package_ref::<P>(suite, &kp.to_bytes().unwrap()).unwrap();
        let enc = welcome.secrets.iter().find(|s| s.new_member == kp_ref).unwrap();
        let gs_bytes = hpke::decrypt_with_label::<P>(
            suite,
            &init_priv,
            b"Welcome",
            &welcome.encrypted_group_info,
            &enc.encrypted_group_secrets,
        ).unwrap();
        let gs = GroupSecrets::from_bytes(gs_bytes.as_slice()).unwrap();
        let psk_secret = vec![0u8; suite.hash_len()];
        let member_secret = P::hkdf_extract(suite, gs.joiner_secret.as_slice(), &psk_secret);
        let welcome_secret = derive_secret::<P>(suite, member_secret.as_slice(), b"welcome").unwrap();
        let (wk, wn) = EpochSecrets::welcome_key_nonce::<P>(suite, welcome_secret.as_slice()).unwrap();
        let gi_bytes = P::aead_open(suite, wk.as_slice(), wn.as_slice(), &[], &welcome.encrypted_group_info).unwrap();
        let gi = GroupInfo::from_bytes(&gi_bytes).unwrap();
        verify_with_label::<P>(suite, &signer_pub, b"GroupInfoTBS", &gi.encode_tbs().unwrap(), &gi.signature).unwrap();
        let es = EpochSecrets::from_joiner_secret::<P>(suite, gs.joiner_secret.as_slice(), &psk_secret, &gi.group_context.to_bytes().unwrap()).unwrap();
        verify_confirmation_tag::<P>(suite, es.confirmation_key.as_slice(), &gi.group_context.confirmed_transcript_hash, &gi.confirmation_tag).unwrap();
        total += 1;
    }

    // 14–16. passive-client-welcome.json (16), passive-client-handling-commit.json (26), passive-client-random.json (1)
    for file in [
        "passive-client-welcome.json",
        "passive-client-handling-commit.json",
        "passive-client-random.json",
    ] {
        for (vi, v) in load_json(file).into_iter().enumerate() {
            let Some(suite) = parse_suite(&v) else { continue };
            let kp_msg = MlsMessage::from_bytes(&unhex(v["key_package"].as_str().unwrap())).unwrap();
            let MlsMessageBody::KeyPackage(kp) = kp_msg.body else { panic!("expected kp") };
            let init_priv: [u8; 32] = unhex(v["init_priv"].as_str().unwrap()).try_into().unwrap();
            let enc_priv: [u8; 32] = unhex(v["encryption_priv"].as_str().unwrap()).try_into().unwrap();
            let sig_priv: [u8; 32] = unhex(v["signature_priv"].as_str().unwrap()).try_into().unwrap();
            let kp_ref = make_key_package_ref::<P>(suite, &kp.to_bytes().unwrap()).unwrap();
            let kp_sec = KeyPackageSecrets {
                init_sk: SecretArray::new(init_priv),
                leaf_sk: SecretArray::new(enc_priv),
                sig_seed: SecretArray::new(sig_priv),
                key_package_ref: kp_ref,
            };

            let mut ext_psks: HashMap<Vec<u8>, SecretBytes> = HashMap::new();
            for p in v["external_psks"].as_array().unwrap() {
                ext_psks.insert(
                    unhex(p["psk_id"].as_str().unwrap()),
                    SecretBytes::new(unhex(p["psk"].as_str().unwrap())),
                );
            }
            let ext_tree = v["ratchet_tree"]
                .as_str()
                .map(|s| RatchetTree::decode_wire(&unhex(s)).unwrap());
            let welcome_bytes = unhex(v["welcome"].as_str().unwrap());

            let mut resumptions: HashMap<(Vec<u8>, u64), SecretBytes> = HashMap::new();
            let mut group = Group::<P>::join_from_welcome(
                &welcome_bytes,
                &kp,
                &kp_sec,
                ext_tree,
                GroupConfig::default(),
                &|pid| match &pid.psk {
                    Psk::External(id) => ext_psks.get(id).cloned(),
                    Psk::Resumption {
                        usage: ResumptionPskUsage::Application,
                        psk_group_id,
                        psk_epoch,
                    } => resumptions.get(&(psk_group_id.clone(), *psk_epoch)).cloned(),
                    _ => None,
                },
            )
            .unwrap_or_else(|e| panic!("{file}[{vi}] join_from_welcome failed: {e:?}"));

            assert_eq!(
                group.epoch_authenticator().unwrap(),
                unhex(v["initial_epoch_authenticator"].as_str().unwrap()).as_slice(),
                "{file}[{vi}] initial_epoch_authenticator mismatch"
            );
            resumptions.insert(
                (group.group_id().to_vec(), group.epoch()),
                group.resumption_psk().unwrap(),
            );

            for (ei, ep) in v["epochs"].as_array().unwrap().iter().enumerate() {
                for prop_hex in ep["proposals"].as_array().unwrap() {
                    let res = group
                        .process_message(&unhex(prop_hex.as_str().unwrap()), None, &|_| None)
                        .unwrap_or_else(|e| panic!("{file}[{vi}] ep {ei} proposal failed: {e:?}"));
                    assert!(matches!(res, ProcessedMessage::Proposal { .. }));
                }
                let commit_bytes = unhex(ep["commit"].as_str().unwrap());
                let res = group
                    .process_message(&commit_bytes, None, &|pid| match &pid.psk {
                        Psk::External(id) => ext_psks.get(id).cloned(),
                        Psk::Resumption {
                            psk_group_id,
                            psk_epoch,
                            ..
                        } => resumptions.get(&(psk_group_id.clone(), *psk_epoch)).cloned(),
                    })
                    .unwrap_or_else(|e| panic!("{file}[{vi}] ep {ei} commit failed: {e:?}"));
                let ProcessedMessage::StagedCommit(staged) = res else {
                    panic!("{file}[{vi}] ep {ei} expected StagedCommit");
                };
                group.merge_staged_commit(*staged).unwrap();
                assert_eq!(
                    group.epoch_authenticator().unwrap(),
                    unhex(ep["epoch_authenticator"].as_str().unwrap()).as_slice(),
                    "{file}[{vi}] ep {ei} epoch_authenticator mismatch"
                );
                resumptions.insert(
                    (group.group_id().to_vec(), group.epoch()),
                    group.resumption_psk().unwrap(),
                );
            }
            total += 1;
        }
    }

    assert_eq!(total, 460, "expected all 460 applicable IETF RFC 9420 vectors");
}

#[test]
fn ietf_460_vectors_rustcrypto() {
    run_all_460_vectors::<RustCryptoProvider>();
}

#[cfg(feature = "libcrux-pq")]
#[test]
fn ietf_460_vectors_libcrux_pq() {
    run_all_460_vectors::<LibcruxPqProvider>();
}
