//! AWS `mls-rs` (`0.58.2`) adapter for classical cipher suites (`0x0001`, `0x0003`).

use mls_rs::{
    CipherSuite, CipherSuiteProvider, Client, CryptoProvider, ExtensionList, Group, MlsMessage,
    client_builder::{MlsConfig, PaddingMode},
    crypto::SignatureSecretKey,
    extension::{ExtensionType, MlsCodecExtension, recommended::LastResortKeyPackageExt},
    group::ReceivedMessage,
    identity::{
        SigningIdentity,
        basic::{BasicCredential, BasicIdentityProvider},
    },
    mls_rules::{CommitOptions, DefaultMlsRules, EncryptionOptions},
    storage_provider::in_memory::InMemoryPreSharedKeyStorage,
};
use mls_rs_crypto_rustcrypto::RustCryptoProvider;

use crate::peer::{CommitBundle, GroupSnapshotState, ImplKind, InteropPeer};

pub struct MlsRsPeer<C: MlsConfig> {
    client: Client<C>,
    group: Option<Group<C>>,
}

fn identity(suite: CipherSuite, id: &[u8]) -> (SigningIdentity, SignatureSecretKey) {
    let (secret, pk) = RustCryptoProvider::default()
        .cipher_suite_provider(suite)
        .unwrap()
        .signature_key_generate()
        .unwrap();
    (
        SigningIdentity::new(BasicCredential::new(id.to_vec()).into_credential(), pk),
        secret,
    )
}

pub fn new_mlsrs_peer(suite: u16, id: &[u8]) -> Box<dyn InteropPeer> {
    new_mlsrs_peer_with_opts(suite, id, false, None)
}

pub fn new_mlsrs_private_peer(suite: u16, id: &[u8]) -> Box<dyn InteropPeer> {
    new_mlsrs_peer_with_opts(suite, id, true, None)
}

pub fn new_mlsrs_peer_with_psk(
    suite: u16,
    id: &[u8],
    psk_id: Vec<u8>,
    psk_secret: Vec<u8>,
) -> Box<dyn InteropPeer> {
    new_mlsrs_peer_with_opts(suite, id, false, Some((psk_id, psk_secret)))
}

fn new_mlsrs_peer_with_opts(
    suite: u16,
    id: &[u8],
    encrypt_control: bool,
    ext_psk: Option<(Vec<u8>, Vec<u8>)>,
) -> Box<dyn InteropPeer> {
    let cs = CipherSuite::new(suite);
    let (ident, secret) = identity(cs, id);
    let mut psks = InMemoryPreSharedKeyStorage::default();
    if let Some((pid, psec)) = ext_psk {
        psks.insert(
            mls_rs::psk::ExternalPskId::new(pid),
            mls_rs::psk::PreSharedKey::new(psec),
        );
    }
    let client = Client::builder()
        .crypto_provider(RustCryptoProvider::default())
        .identity_provider(BasicIdentityProvider)
        .psk_store(psks)
        .key_package_lifetime(std::time::Duration::from_secs(604_800))
        .extension_type(ExtensionType::new(0xff01))
        .extension_type(LastResortKeyPackageExt::extension_type())
        .mls_rules(
            DefaultMlsRules::new()
                .with_encryption_options(EncryptionOptions::new(encrypt_control, PaddingMode::None))
                .with_commit_options(CommitOptions::new().with_ratchet_tree_extension(true)),
        )
        .signing_identity(ident, secret, cs)
        .build();
    Box::new(MlsRsPeer {
        client,
        group: None,
    })
}

impl<C: MlsConfig> MlsRsPeer<C> {
    fn g(&mut self) -> &mut Group<C> {
        self.group.as_mut().expect("mls-rs active group")
    }
}

impl<C: MlsConfig> InteropPeer for MlsRsPeer<C> {
    fn kind(&self) -> ImplKind {
        ImplKind::MlsRs
    }

    fn create_key_package(&mut self) -> Vec<u8> {
        self.client
            .generate_key_package_message(ExtensionList::default(), ExtensionList::default(), None)
            .expect("mls-rs kp")
            .to_bytes()
            .expect("encode")
    }

    fn create_group(&mut self, group_id: &[u8]) {
        self.group = Some(
            self.client
                .create_group_with_id(group_id.to_vec(), ExtensionList::default(), ExtensionList::default(), None)
                .expect("mls-rs create_group"),
        );
    }

    fn join_welcome(&mut self, welcome_wire: &[u8]) {
        let msg = MlsMessage::from_bytes(welcome_wire).expect("decode welcome");
        let (g, _) = self
            .client
            .join_group(None, &msg, None)
            .expect("mls-rs join_group");
        self.group = Some(g);
    }

    fn export_group_info(&mut self) -> Vec<u8> {
        self.g()
            .group_info_message_allowing_ext_commit(true)
            .expect("mls-rs group_info")
            .to_bytes()
            .expect("encode")
    }

    fn external_join(&mut self, group_info_wire: &[u8]) -> Vec<u8> {
        let gi = MlsMessage::from_bytes(group_info_wire).expect("decode gi");
        let (g, commit) = self
            .client
            .commit_external(gi)
            .expect("mls-rs external commit");
        self.group = Some(g);
        commit.to_bytes().expect("encode")
    }

    fn commit_add(&mut self, kp_wire: &[u8], _private: bool) -> CommitBundle {
        let kp = MlsMessage::from_bytes(kp_wire).expect("decode kp");
        let out = self
            .g()
            .commit_builder()
            .add_member(kp)
            .expect("add_member")
            .build()
            .expect("build commit");
        self.g().apply_pending_commit().expect("apply commit");
        CommitBundle {
            commit_wire: out.commit_message.to_bytes().expect("encode commit"),
            welcome_wire: out
                .welcome_messages
                .first()
                .map(|w| w.to_bytes().expect("encode welcome")),
        }
    }

    fn commit_remove(&mut self, leaf_idx: u32, _private: bool) -> CommitBundle {
        let out = self
            .g()
            .commit_builder()
            .remove_member(leaf_idx)
            .expect("remove_member")
            .build()
            .expect("build commit");
        self.g().apply_pending_commit().expect("apply commit");
        CommitBundle {
            commit_wire: out.commit_message.to_bytes().expect("encode commit"),
            welcome_wire: out
                .welcome_messages
                .first()
                .map(|w| w.to_bytes().expect("encode welcome")),
        }
    }

    fn commit_update(&mut self, _private: bool) -> CommitBundle {
        let out = self.g().commit(vec![]).expect("mls-rs update commit");
        self.g().apply_pending_commit().expect("apply commit");
        CommitBundle {
            commit_wire: out.commit_message.to_bytes().expect("encode commit"),
            welcome_wire: None,
        }
    }

    fn commit_pending(&mut self, _private: bool) -> CommitBundle {
        let out = self.g().commit(vec![]).expect("mls-rs commit pending");
        self.g().apply_pending_commit().expect("apply commit");
        CommitBundle {
            commit_wire: out.commit_message.to_bytes().expect("encode commit"),
            welcome_wire: out
                .welcome_messages
                .first()
                .map(|w| w.to_bytes().expect("encode welcome")),
        }
    }

    fn propose_self_remove(&mut self) -> Vec<u8> {
        panic!("mls-rs 0.58 does not implement draft-11 SelfRemove")
    }

    fn process_proposal(&mut self, wire: &[u8]) {
        let msg = MlsMessage::from_bytes(wire).expect("decode proposal");
        let res = self.g().process_incoming_message(msg).expect("process proposal");
        assert!(matches!(res, ReceivedMessage::Proposal(_)));
    }

    fn process_commit(&mut self, wire: &[u8], expect_removed: bool) {
        let msg = MlsMessage::from_bytes(wire).expect("decode commit");
        let res = self.g().process_incoming_message(msg).expect("process commit");
        assert!(matches!(res, ReceivedMessage::Commit(_)));
        if expect_removed {
            self.group = None;
        }
    }

    fn try_process_commit_expect_err(&mut self, wire: &[u8]) {
        let msg = MlsMessage::from_bytes(wire).expect("decode commit");
        assert!(self.g().process_incoming_message(msg).is_err());
    }

    fn try_process_message(&mut self, wire: &[u8]) -> Result<(), String> {
        let msg = MlsMessage::from_bytes(wire).map_err(|e| format!("{e:?}"))?;
        self.g()
            .process_incoming_message(msg)
            .map(|_| ())
            .map_err(|e| format!("{e:?}"))
    }

    fn try_join_welcome(&mut self, welcome_wire: &[u8]) -> Result<(), String> {
        let msg = MlsMessage::from_bytes(welcome_wire).map_err(|e| format!("{e:?}"))?;
        let (g, _) = self
            .client
            .join_group(None, &msg, None)
            .map_err(|e| format!("{e:?}"))?;
        self.group = Some(g);
        Ok(())
    }

    fn try_external_join(&mut self, group_info_wire: &[u8]) -> Result<(), String> {
        let gi = MlsMessage::from_bytes(group_info_wire).map_err(|e| format!("{e:?}"))?;
        let (g, _) = self
            .client
            .commit_external(gi)
            .map_err(|e| format!("{e:?}"))?;
        self.group = Some(g);
        Ok(())
    }

    fn try_commit_add(&mut self, kp_wire: &[u8]) -> Result<(), String> {
        let kp = MlsMessage::from_bytes(kp_wire).map_err(|e| format!("{e:?}"))?;
        let _ = self
            .g()
            .commit_builder()
            .add_member(kp)
            .map_err(|e| format!("{e:?}"))?
            .build()
            .map_err(|e| format!("{e:?}"))?;
        self.g()
            .apply_pending_commit()
            .map_err(|e| format!("{e:?}"))?;
        Ok(())
    }

    fn encrypt_app(&mut self, plaintext: &[u8]) -> Vec<u8> {
        self.g()
            .encrypt_application_message(plaintext, vec![])
            .expect("mls-rs encrypt")
            .to_bytes()
            .expect("encode")
    }

    fn decrypt_app(&mut self, wire: &[u8]) -> Vec<u8> {
        let msg = MlsMessage::from_bytes(wire).expect("decode app");
        let ReceivedMessage::ApplicationMessage(app) =
            self.g().process_incoming_message(msg).expect("decrypt")
        else {
            panic!("expected app");
        };
        app.data().to_vec()
    }

    fn state(&mut self) -> GroupSnapshotState {
        let g = self.g();
        let ctx = g.context();
        GroupSnapshotState {
            epoch: ctx.epoch,
            tree_hash: ctx.tree_hash.clone(),
            epoch_authenticator: g.epoch_authenticator().expect("auth").to_vec(),
            exported_secret: g
                .export_secret(b"interop", b"ctx", 32)
                .expect("export")
                .to_vec(),
        }
    }

    fn own_leaf(&mut self) -> u32 {
        self.g().current_member_index()
    }
}
