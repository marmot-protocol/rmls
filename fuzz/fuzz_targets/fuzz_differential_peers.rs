#![no_main]

//! Cross-implementation differential fuzzer: `rmls` (`RustCryptoProvider` OR `LibcruxPqProvider`)
//! <-> `OpenMLS` across all 4 cipher suites (0x0001, 0x0003, 0x0010, 0x0020).

use libfuzzer_sys::fuzz_target;
use openmls::prelude::{
    BasicCredential, Capabilities as OmlsCaps, Ciphersuite as OmlsSuite, CredentialType,
    CredentialWithKey, ExtensionType, GroupId, KeyPackage as OmlsKp, LeafNodeParameters,
    MIXED_PLAINTEXT_WIRE_FORMAT_POLICY, MlsGroup, MlsGroupCreateConfig, MlsGroupJoinConfig,
    MlsMessageBodyIn, MlsMessageIn, MlsMessageOut, ProcessedMessageContent, ProposalType,
    ProtocolVersion as OmlsVersion, StagedWelcome,
};
use openmls_basic_credential::SignatureKeyPair;
use openmls_libcrux_crypto::Provider as OmlsProvider;
use openmls_traits::OpenMlsProvider as _;
use rand_core::{Rng, TryCryptoRng, TryRng};
use rmls::codec::{Decode, Encode};
use rmls::framing::{MlsMessage, MlsMessageBody};
use rmls::group::{Group, GroupConfig, ProcessedMessage};
use rmls::proposals::Proposal;
use rmls::types::{
    Capabilities, CipherSuite, Credential, Extension, Lifetime, ProtocolVersion,
};
use tls_codec::{DeserializeBytes as _, Serialize as _};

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

fn omls_enc(m: MlsMessageOut) -> Vec<u8> {
    m.tls_serialize_detached().expect("omls enc")
}
fn omls_dec(b: &[u8]) -> MlsMessageIn {
    MlsMessageIn::tls_deserialize_exact_bytes(b).expect("omls dec")
}

fn rmls_caps() -> Capabilities {
    Capabilities {
        versions: vec![ProtocolVersion::Mls10 as u16],
        cipher_suites: vec![0x0001, 0x0003, 0x0010, 0x0020],
        extensions: vec![
            Extension::APP_DATA_DICTIONARY,
            Extension::LAST_RESORT_LEGACY,
            0xff01,
        ],
        proposals: vec![8, 9, 10],
        credentials: vec![Credential::BASIC_TYPE],
    }
}

fn omls_caps() -> OmlsCaps {
    OmlsCaps::new(
        None,
        Some(&[
            OmlsSuite::try_from(0x0001u16).unwrap(),
            OmlsSuite::try_from(0x0003u16).unwrap(),
            OmlsSuite::try_from(0x0010u16).unwrap(),
            OmlsSuite::try_from(0x0020u16).unwrap(),
        ]),
        Some(&[
            ExtensionType::Unknown(0xff01),
            ExtensionType::LastResort,
            ExtensionType::AppDataDictionary,
        ]),
        Some(&[
            ProposalType::AppDataUpdate,
            ProposalType::AppEphemeral,
            ProposalType::SelfRemove,
        ]),
        Some(&[CredentialType::Basic]),
    )
}

fn now_lt() -> Lifetime {
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs();
    Lifetime {
        not_before: now.saturating_sub(3600),
        not_after: now + 604_800,
    }
}

fn assert_converged(a: &Group<ActiveProvider>, b: &MlsGroup, bp: &OmlsProvider) {
    assert_eq!(a.epoch(), b.epoch().as_u64());
    assert_eq!(
        a.tree_hash(),
        b.public_group().group_context().tree_hash()
    );
    assert_eq!(a.epoch_authenticator().unwrap(), b.epoch_authenticator().as_slice());
    let ea = a.export_secret(b"fuzz", b"ctx", 32).unwrap();
    let eb = b.export_secret(bp.crypto(), "fuzz", b"ctx", 32).unwrap();
    assert_eq!(ea.as_slice(), eb.as_slice());
}

fuzz_target!(|data: &[u8]| {
    if data.len() < 4 {
        return;
    }
    let suite = CipherSuite::ALL[(data[0] as usize) % 4];
    let osuite = OmlsSuite::try_from(suite.id()).unwrap();
    let seed = u64::from_le_bytes([data[0], data[1], data[2], data[3], 9, 8, 7, 6]);
    let mut rng = FuzzRng(seed);
    let mac_key = [0x33u8; 32];

    let mut sa = [0u8; 32];
    rng.fill_bytes(&mut sa);

    let mut a = Group::<ActiveProvider>::create(
        suite,
        b"diff-omls".to_vec(),
        Credential::Basic(b"alice-rmls".to_vec()),
        &sa,
        rmls_caps(),
        now_lt(),
        vec![],
        vec![],
        GroupConfig::default(),
        &mut rng,
    )
    .expect("rmls create");

    let bp = OmlsProvider::new().expect("omls provider");
    let bsk = SignatureKeyPair::new(osuite.signature_algorithm()).expect("omls sig");
    let bcred = CredentialWithKey {
        credential: BasicCredential::new(b"bob-omls".to_vec()).into(),
        signature_key: bsk.to_public_vec().into(),
    };
    let b_kpb = OmlsKp::builder()
        .leaf_node_capabilities(omls_caps())
        .build(osuite, &bp, &bsk, bcred.clone())
        .expect("omls kp");
    let b_kp_wire = omls_enc(b_kpb.key_package().clone().into());
    let MlsMessage {
        body: MlsMessageBody::KeyPackage(b_kp),
        ..
    } = MlsMessage::from_bytes(&b_kp_wire).expect("decode omls kp")
    else {
        panic!("expected kp");
    };

    let st = a
        .create_commit(
            vec![Proposal::Add(b_kp)],
            false,
            vec![],
            false,
            None,
            &|_| None,
            &mut rng,
        )
        .expect("rmls add omls");
    let w_wire = st.welcome.clone().unwrap();
    a.merge_staged_commit(st).unwrap();

    let MlsMessageBodyIn::Welcome(w_in) = omls_dec(&w_wire).extract() else {
        panic!("expected welcome");
    };
    let jcfg = MlsGroupJoinConfig::builder()
        .wire_format_policy(MIXED_PLAINTEXT_WIRE_FORMAT_POLICY)
        .use_ratchet_tree_extension(true)
        .build();
    let mut b = StagedWelcome::new_from_welcome(&bp, &jcfg, w_in, None)
        .expect("omls staged welcome")
        .into_group(&bp)
        .expect("omls into_group");

    assert_converged(&a, &b, &bp);

    for &op in data.iter().skip(4).take(6) {
        match op % 7 {
            0 => {
                // rmls -> OpenMLS application message
                let ct = a.create_application_message(&[op; 12], vec![], &mut rng).unwrap();
                let pm = omls_dec(&ct).try_into_protocol_message().unwrap();
                let ProcessedMessageContent::ApplicationMessage(app) =
                    b.process_message(&bp, pm).unwrap().into_content()
                else {
                    panic!("expected app");
                };
                assert_eq!(app.into_bytes(), &[op; 12]);
            }
            1 => {
                // OpenMLS -> rmls application message
                let ct = omls_enc(b.create_message(&bp, &bsk, &[op; 12]).unwrap());
                let ProcessedMessage::Application { plaintext, .. } =
                    a.process_message(&ct, None, &|_| None).unwrap()
                else {
                    panic!("expected app");
                };
                assert_eq!(plaintext, &[op; 12]);
            }
            2 => {
                // rmls public or private update commit -> OpenMLS
                let st = a
                    .create_commit(vec![], false, vec![], (op & 8) != 0, None, &|_| None, &mut rng)
                    .unwrap();
                let cw = st.commit_message.clone().unwrap();
                a.merge_staged_commit(st).unwrap();
                let pm = omls_dec(&cw).try_into_protocol_message().unwrap();
                let ProcessedMessageContent::StagedCommitMessage(sc) =
                    b.process_message(&bp, pm).unwrap().into_content()
                else {
                    panic!("expected commit");
                };
                b.merge_staged_commit(&bp, *sc).unwrap();
            }
            3 => {
                // OpenMLS update commit -> rmls
                let c = b
                    .self_update(&bp, &bsk, LeafNodeParameters::default())
                    .unwrap();
                let cw = omls_enc(c.commit().clone());
                b.merge_pending_commit(&bp).unwrap();
                let ProcessedMessage::StagedCommit(ast) =
                    a.process_message(&cw, None, &|_| None).unwrap()
                else {
                    panic!("expected commit");
                };
                a.merge_staged_commit(*ast).unwrap();
            }
            4 => {
                // rmls propose_update -> OpenMLS commits -> rmls follows
                let (uw, _) = a
                    .propose_update(None, None, None, vec![], false, &mut rng)
                    .unwrap();
                let pm = omls_dec(&uw).try_into_protocol_message().unwrap();
                let ProcessedMessageContent::ProposalMessage(prop) =
                    b.process_message(&bp, pm).unwrap().into_content()
                else {
                    panic!("expected proposal");
                };
                b.store_pending_proposal(bp.storage(), *prop).unwrap();
                let (c, _, _) = b.commit_to_pending_proposals(&bp, &bsk).unwrap();
                let cw = omls_enc(c);
                b.merge_pending_commit(&bp).unwrap();
                let ProcessedMessage::StagedCommit(ast) =
                    a.process_message(&cw, None, &|_| None).unwrap()
                else {
                    panic!("expected commit");
                };
                a.merge_staged_commit(*ast).unwrap();
            }
            5 => {
                // rmls GCE commit (RequiredCapabilities + 0xff01 with UpdatePath) -> OpenMLS accepts
                let req_caps = rmls::types::RequiredCapabilities {
                    extension_types: vec![0xff01],
                    proposal_types: vec![],
                    credential_types: vec![Credential::BASIC_TYPE],
                }
                .to_bytes()
                .unwrap();
                let st = a
                    .create_commit(
                        vec![Proposal::GroupContextExtensions(vec![
                            Extension {
                                extension_type: Extension::REQUIRED_CAPABILITIES,
                                extension_data: req_caps,
                            },
                            Extension {
                                extension_type: 0xff01,
                                extension_data: vec![op, 0x42],
                            },
                        ])],
                        false,
                        vec![],
                        false,
                        None,
                        &|_| None,
                        &mut rng,
                    )
                    .unwrap();
                let cw = st.commit_message.clone().unwrap();
                a.merge_staged_commit(st).unwrap();
                let pm = omls_dec(&cw).try_into_protocol_message().unwrap();
                let ProcessedMessageContent::StagedCommitMessage(sc) =
                    b.process_message(&bp, pm).unwrap().into_content()
                else {
                    panic!("expected commit");
                };
                b.merge_staged_commit(&bp, *sc).unwrap();
            }
            _ => {
                // ExternalCommit by Carol (OpenMLS exports GroupInfo, rmls joins) + rmls SelfRemove
                let gi = omls_enc(b.export_group_info(bp.crypto(), &bsk, true).unwrap());
                let mut sc = [0u8; 32];
                rng.fill_bytes(&mut sc);
                let (mut carol, ext_c) = Group::<ActiveProvider>::join_by_external_commit(
                    &gi,
                    None,
                    Credential::Basic(b"carol-rmls".to_vec()),
                    &sc,
                    rmls_caps(),
                    vec![],
                    vec![],
                    vec![],
                    GroupConfig::default(),
                    &|_| None,
                    &mut rng,
                )
                .unwrap();
                let ProcessedMessage::StagedCommit(sa_ext) =
                    a.process_message(&ext_c, None, &|_| None).unwrap()
                else {
                    panic!()
                };
                a.merge_staged_commit(*sa_ext).unwrap();
                let pm = omls_dec(&ext_c).try_into_protocol_message().unwrap();
                let ProcessedMessageContent::StagedCommitMessage(sb_ext) =
                    b.process_message(&bp, pm).unwrap().into_content()
                else {
                    panic!()
                };
                b.merge_staged_commit(&bp, *sb_ext).unwrap();
                assert_converged(&carol, &b, &bp);

                // Carol proposes SelfRemove -> OpenMLS commits it
                let (sr, _) = carol.propose_self_remove(vec![], &mut rng).unwrap();
                assert!(matches!(
                    a.process_message(&sr, None, &|_| None).unwrap(),
                    ProcessedMessage::Proposal { .. }
                ));
                let pm_sr = omls_dec(&sr).try_into_protocol_message().unwrap();
                let ProcessedMessageContent::ProposalMessage(prop) =
                    b.process_message(&bp, pm_sr).unwrap().into_content()
                else {
                    panic!()
                };
                b.store_pending_proposal(bp.storage(), *prop).unwrap();
                let (c_sr, _, _) = b.commit_to_pending_proposals(&bp, &bsk).unwrap();
                let cw_sr = omls_enc(c_sr);
                b.merge_pending_commit(&bp).unwrap();
                let ProcessedMessage::StagedCommit(sa_sr) =
                    a.process_message(&cw_sr, None, &|_| None).unwrap()
                else {
                    panic!()
                };
                a.merge_staged_commit(*sa_sr).unwrap();

                // Snapshot v2 roundtrip on Alice
                let snap = a.snapshot(&mac_key).unwrap();
                a = Group::<ActiveProvider>::restore_verified(
                    &snap,
                    &mac_key,
                    Some(a.group_id()),
                    a.revision(),
                    0,
                )
                .unwrap();
            }
        }
        assert_converged(&a, &b, &bp);
    }

    // Silence unused imports if OpenMLS helper types change
    let _ = (MlsGroupCreateConfig::builder, GroupId::from_slice, OmlsVersion::Mls10);
});
