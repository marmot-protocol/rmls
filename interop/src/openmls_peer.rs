//! OpenMLS adapter across all 4 cipher suites (0x0001, 0x0003, 0x0010, 0x0020).

use openmls::prelude::*;
use openmls_basic_credential::SignatureKeyPair;
use openmls_libcrux_crypto::Provider;
use tls_codec::Serialize as _;

use crate::peer::{CommitBundle, GroupSnapshotState, ImplKind, InteropPeer};

fn encode(m: MlsMessageOut) -> Vec<u8> {
    m.tls_serialize_detached().expect("openmls serialize")
}

fn decode(b: &[u8]) -> MlsMessageIn {
    MlsMessageIn::tls_deserialize_exact_bytes(b).expect("openmls deserialize")
}

fn caps() -> Capabilities {
    Capabilities::new(
        None,
        Some(&[
            Ciphersuite::try_from(0x0001u16).unwrap(),
            Ciphersuite::try_from(0x0003u16).unwrap(),
            Ciphersuite::try_from(0x0010u16).unwrap(),
            Ciphersuite::try_from(0x0020u16).unwrap(),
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

pub struct OpenMlsPeer {
    pub p: Provider,
    pub sk: SignatureKeyPair,
    pub cred: CredentialWithKey,
    pub suite: Ciphersuite,
    pub group: Option<MlsGroup>,
    wire_policy: WireFormatPolicy,
}

impl OpenMlsPeer {
    pub fn new(suite: u16, id: &[u8]) -> Self {
        Self::with_policy(suite, id, MIXED_PLAINTEXT_WIRE_FORMAT_POLICY)
    }

    pub fn new_private(suite: u16, id: &[u8]) -> Self {
        Self::with_policy(suite, id, PURE_CIPHERTEXT_WIRE_FORMAT_POLICY)
    }

    fn with_policy(suite: u16, id: &[u8], wire_policy: WireFormatPolicy) -> Self {
        let suite = Ciphersuite::try_from(suite).expect("openmls suite");
        let p = Provider::new().expect("openmls provider");
        let sk = SignatureKeyPair::new(suite.signature_algorithm()).expect("sig keypair");
        let cred = CredentialWithKey {
            credential: BasicCredential::new(id.to_vec()).into(),
            signature_key: sk.to_public_vec().into(),
        };
        Self {
            p,
            sk,
            cred,
            suite,
            group: None,
            wire_policy,
        }
    }

    pub fn store_external_psk(&self, psk_id: &[u8], secret: &[u8]) {
        let id = PreSharedKeyId::external(psk_id.to_vec(), vec![]);
        id.store(&self.p, secret).expect("store external psk");
    }

    fn g(&mut self) -> &mut MlsGroup {
        self.group.as_mut().expect("openmls active group")
    }
}

impl InteropPeer for OpenMlsPeer {
    fn kind(&self) -> ImplKind {
        ImplKind::OpenMls
    }

    fn create_key_package(&mut self) -> Vec<u8> {
        let bundle = KeyPackage::builder()
            .leaf_node_capabilities(caps())
            .build(self.suite, &self.p, &self.sk, self.cred.clone())
            .expect("openmls kp");
        encode(bundle.key_package().clone().into())
    }

    fn create_group(&mut self, group_id: &[u8]) {
        let cfg = MlsGroupCreateConfig::builder()
            .wire_format_policy(self.wire_policy)
            .ciphersuite(self.suite)
            .capabilities(caps())
            .use_ratchet_tree_extension(true)
            .build();
        self.group = Some(
            MlsGroup::new_with_group_id(
                &self.p,
                &self.sk,
                &cfg,
                GroupId::from_slice(group_id),
                self.cred.clone(),
            )
            .expect("openmls create_group"),
        );
    }

    fn join_welcome(&mut self, welcome_wire: &[u8]) {
        let MlsMessageBodyIn::Welcome(w) = decode(welcome_wire).extract() else {
            panic!("expected Welcome");
        };
        let cfg = MlsGroupJoinConfig::builder()
            .wire_format_policy(self.wire_policy)
            .use_ratchet_tree_extension(true)
            .build();
        self.group = Some(
            StagedWelcome::new_from_welcome(&self.p, &cfg, w, None)
                .expect("openmls staged welcome")
                .into_group(&self.p)
                .expect("openmls into_group"),
        );
    }

    fn export_group_info(&mut self) -> Vec<u8> {
        let p = &self.p;
        let sk = &self.sk;
        let g = self.group.as_mut().expect("active");
        encode(g.export_group_info(p.crypto(), sk, true).expect("export_group_info"))
    }

    fn external_join(&mut self, group_info_wire: &[u8]) -> Vec<u8> {
        let MlsMessageBodyIn::GroupInfo(info) = decode(group_info_wire).extract() else {
            panic!("expected GroupInfo");
        };
        let cfg = MlsGroupJoinConfig::builder()
            .wire_format_policy(self.wire_policy)
            .use_ratchet_tree_extension(true)
            .build();
        let (group, bundle) = MlsGroup::external_commit_builder()
            .with_config(cfg)
            .build_group(&self.p, info, self.cred.clone())
            .expect("build_group")
            .leaf_node_parameters(
                LeafNodeParameters::builder()
                    .with_capabilities(caps())
                    .build(),
            )
            .load_psks(self.p.storage())
            .expect("load_psks")
            .build(self.p.crypto(), &self.sk, |_| true)
            .expect("build")
            .finalize(&self.p)
            .expect("finalize");
        self.group = Some(group);
        encode(bundle.into_contents().0)
    }

    fn commit_add(&mut self, kp_wire: &[u8], _private: bool) -> CommitBundle {
        let MlsMessageBodyIn::KeyPackage(kp) = decode(kp_wire).extract() else {
            panic!("expected KP");
        };
        let kp = kp
            .validate(self.p.crypto(), ProtocolVersion::Mls10)
            .expect("validate kp");
        let g = self.group.as_mut().expect("active");
        let (c, w, _) = g
            .add_members(&self.p, &self.sk, &[kp])
            .expect("openmls add_members");
        g.merge_pending_commit(&self.p).expect("merge");
        CommitBundle {
            commit_wire: encode(c),
            welcome_wire: Some(encode(w)),
        }
    }

    fn commit_remove(&mut self, leaf_idx: u32, _private: bool) -> CommitBundle {
        let g = self.group.as_mut().expect("active");
        let (c, w, _) = g
            .remove_members(&self.p, &self.sk, &[LeafNodeIndex::new(leaf_idx)])
            .expect("openmls remove_members");
        g.merge_pending_commit(&self.p).expect("merge");
        CommitBundle {
            commit_wire: encode(c),
            welcome_wire: w.map(encode),
        }
    }

    fn commit_update(&mut self, _private: bool) -> CommitBundle {
        let g = self.group.as_mut().expect("active");
        let c = g
            .self_update(&self.p, &self.sk, LeafNodeParameters::default())
            .expect("openmls self_update");
        g.merge_pending_commit(&self.p).expect("merge");
        CommitBundle {
            commit_wire: encode(c.commit().clone()),
            welcome_wire: None,
        }
    }

    fn commit_pending(&mut self, _private: bool) -> CommitBundle {
        let g = self.group.as_mut().expect("active");
        let (c, w, _) = g
            .commit_to_pending_proposals(&self.p, &self.sk)
            .expect("openmls commit_pending");
        g.merge_pending_commit(&self.p).expect("merge");
        CommitBundle {
            commit_wire: encode(c),
            welcome_wire: w.map(encode),
        }
    }

    fn propose_self_remove(&mut self) -> Vec<u8> {
        let g = self.group.as_mut().expect("active");
        encode(
            g.leave_group_via_self_remove(&self.p, &self.sk)
                .expect("openmls self_remove"),
        )
    }

    fn process_proposal(&mut self, wire: &[u8]) {
        let g = self.group.as_mut().expect("active");
        let pm = decode(wire).try_into_protocol_message().expect("proto msg");
        let processed = g.process_message(&self.p, pm).expect("process proposal");
        let (ProcessedMessageContent::ProposalMessage(prop)
        | ProcessedMessageContent::ExternalJoinProposalMessage(prop)) = processed.into_content()
        else {
            panic!("expected proposal");
        };
        g.store_pending_proposal(self.p.storage(), *prop)
            .expect("store proposal");
    }

    fn process_commit(&mut self, wire: &[u8], expect_removed: bool) {
        let g = self.group.as_mut().expect("active");
        let pm = decode(wire).try_into_protocol_message().expect("proto msg");
        let processed = g.process_message(&self.p, pm).expect("process commit");
        let ProcessedMessageContent::StagedCommitMessage(sc) = processed.into_content() else {
            panic!("expected commit");
        };
        if expect_removed {
            assert!(sc.self_removed());
        }
        g.merge_staged_commit(&self.p, *sc).expect("merge staged");
        if expect_removed {
            self.group = None;
        }
    }

    fn try_process_commit_expect_err(&mut self, wire: &[u8]) {
        let g = self.group.as_mut().expect("active");
        let pm = decode(wire).try_into_protocol_message().expect("proto msg");
        assert!(g.process_message(&self.p, pm).is_err());
    }

    fn try_process_message(&mut self, wire: &[u8]) -> Result<(), String> {
        let msg = MlsMessageIn::tls_deserialize_exact_bytes(wire).map_err(|e| format!("{e:?}"))?;
        let pm = msg
            .try_into_protocol_message()
            .map_err(|e| format!("{e:?}"))?;
        let g = self.group.as_mut().ok_or_else(|| "no group".to_string())?;
        let processed = g
            .process_message(&self.p, pm)
            .map_err(|e| format!("{e:?}"))?;
        match processed.into_content() {
            ProcessedMessageContent::ApplicationMessage(_) => Ok(()),
            ProcessedMessageContent::ProposalMessage(prop)
            | ProcessedMessageContent::ExternalJoinProposalMessage(prop) => g
                .store_pending_proposal(self.p.storage(), *prop)
                .map_err(|e| format!("{e:?}")),
            ProcessedMessageContent::StagedCommitMessage(sc) => g
                .merge_staged_commit(&self.p, *sc)
                .map_err(|e| format!("{e:?}")),
            _ => Ok(()),
        }
    }

    fn try_join_welcome(&mut self, welcome_wire: &[u8]) -> Result<(), String> {
        let msg = MlsMessageIn::tls_deserialize_exact_bytes(welcome_wire)
            .map_err(|e| format!("{e:?}"))?;
        let MlsMessageBodyIn::Welcome(w) = msg.extract() else {
            return Err("not a Welcome".to_string());
        };
        let cfg = MlsGroupJoinConfig::builder()
            .wire_format_policy(self.wire_policy)
            .use_ratchet_tree_extension(true)
            .build();
        let staged = StagedWelcome::new_from_welcome(&self.p, &cfg, w, None)
            .map_err(|e| format!("{e:?}"))?;
        let g = staged
            .into_group(&self.p)
            .map_err(|e| format!("{e:?}"))?;
        self.group = Some(g);
        Ok(())
    }

    fn try_external_join(&mut self, group_info_wire: &[u8]) -> Result<(), String> {
        let msg = MlsMessageIn::tls_deserialize_exact_bytes(group_info_wire)
            .map_err(|e| format!("{e:?}"))?;
        let MlsMessageBodyIn::GroupInfo(info) = msg.extract() else {
            return Err("not a GroupInfo".to_string());
        };
        let cfg = MlsGroupJoinConfig::builder()
            .wire_format_policy(self.wire_policy)
            .use_ratchet_tree_extension(true)
            .build();
        let (group, _bundle) = MlsGroup::external_commit_builder()
            .with_config(cfg)
            .build_group(&self.p, info, self.cred.clone())
            .map_err(|e| format!("{e:?}"))?
            .leaf_node_parameters(
                LeafNodeParameters::builder()
                    .with_capabilities(caps())
                    .build(),
            )
            .load_psks(self.p.storage())
            .map_err(|e| format!("{e:?}"))?
            .build(self.p.crypto(), &self.sk, |_| true)
            .map_err(|e| format!("{e:?}"))?
            .finalize(&self.p)
            .map_err(|e| format!("{e:?}"))?;
        self.group = Some(group);
        Ok(())
    }

    fn try_commit_add(&mut self, kp_wire: &[u8]) -> Result<(), String> {
        let msg = MlsMessageIn::tls_deserialize_exact_bytes(kp_wire)
            .map_err(|e| format!("{e:?}"))?;
        let MlsMessageBodyIn::KeyPackage(kp) = msg.extract() else {
            return Err("not a KeyPackage".to_string());
        };
        let kp = kp
            .validate(self.p.crypto(), ProtocolVersion::Mls10)
            .map_err(|e| format!("{e:?}"))?;
        let g = self.group.as_mut().ok_or_else(|| "no group".to_string())?;
        g.add_members(&self.p, &self.sk, &[kp])
            .map_err(|e| format!("{e:?}"))?;
        g.merge_pending_commit(&self.p)
            .map_err(|e| format!("{e:?}"))?;
        Ok(())
    }

    fn encrypt_app(&mut self, plaintext: &[u8]) -> Vec<u8> {
        let g = self.group.as_mut().expect("active");
        encode(
            g.create_message(&self.p, &self.sk, plaintext)
                .expect("openmls create_message"),
        )
    }

    fn decrypt_app(&mut self, wire: &[u8]) -> Vec<u8> {
        let g = self.group.as_mut().expect("active");
        let pm = decode(wire).try_into_protocol_message().expect("proto msg");
        let processed = g.process_message(&self.p, pm).expect("process app");
        let ProcessedMessageContent::ApplicationMessage(app) = processed.into_content() else {
            panic!("expected app");
        };
        app.into_bytes()
    }

    fn state(&mut self) -> GroupSnapshotState {
        let p = &self.p;
        let g = self.group.as_mut().expect("active");
        GroupSnapshotState {
            epoch: g.epoch().as_u64(),
            tree_hash: g.public_group().group_context().tree_hash().to_vec(),
            epoch_authenticator: g.epoch_authenticator().as_slice().to_vec(),
            exported_secret: g
                .export_secret(p.crypto(), "interop", b"ctx", 32)
                .expect("export_secret")
                .as_slice()
                .to_vec(),
        }
    }

    fn own_leaf(&mut self) -> u32 {
        self.g().own_leaf_index().u32()
    }
}
