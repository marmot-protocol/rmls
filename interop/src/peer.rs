//! Unified wire-only peer trait for 4-way differential interop:
//! `rmls (RustCrypto)` <-> `rmls (LibcruxPq)` <-> `OpenMLS` <-> `mls-rs` <-> `zmls`.

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GroupSnapshotState {
    pub epoch: u64,
    pub tree_hash: Vec<u8>,
    pub epoch_authenticator: Vec<u8>,
    pub exported_secret: Vec<u8>,
}

#[derive(Debug, Clone)]
pub struct CommitBundle {
    pub commit_wire: Vec<u8>,
    pub welcome_wire: Option<Vec<u8>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ImplKind {
    RmlsRustCrypto,
    RmlsLibcruxPq,
    OpenMls,
    MlsRs,
    Zmls,
}

impl ImplKind {
    pub fn name(self) -> &'static str {
        match self {
            Self::RmlsRustCrypto => "rmls-rc",
            Self::RmlsLibcruxPq => "rmls-libcrux",
            Self::OpenMls => "openmls",
            Self::MlsRs => "mls-rs",
            Self::Zmls => "zmls",
        }
    }
}

pub trait InteropPeer {
    fn kind(&self) -> ImplKind;
    fn create_key_package(&mut self) -> Vec<u8>;
    fn create_group(&mut self, group_id: &[u8]);
    fn join_welcome(&mut self, welcome_wire: &[u8]);
    fn export_group_info(&mut self) -> Vec<u8>;
    fn external_join(&mut self, group_info_wire: &[u8]) -> Vec<u8>;

    fn commit_add(&mut self, kp_wire: &[u8], private: bool) -> CommitBundle;
    fn commit_remove(&mut self, leaf_idx: u32, private: bool) -> CommitBundle;
    fn commit_update(&mut self, private: bool) -> CommitBundle;
    fn commit_pending(&mut self, private: bool) -> CommitBundle;

    fn propose_self_remove(&mut self) -> Vec<u8>;
    fn process_proposal(&mut self, wire: &[u8]);
    fn process_commit(&mut self, wire: &[u8], expect_removed: bool);
    fn try_process_commit_expect_err(&mut self, wire: &[u8]);

    fn try_process_message(&mut self, wire: &[u8]) -> Result<(), String>;
    fn try_join_welcome(&mut self, welcome_wire: &[u8]) -> Result<(), String>;
    fn try_external_join(&mut self, group_info_wire: &[u8]) -> Result<(), String>;
    fn try_commit_add(&mut self, kp_wire: &[u8]) -> Result<(), String>;

    fn encrypt_app(&mut self, plaintext: &[u8]) -> Vec<u8>;
    fn decrypt_app(&mut self, wire: &[u8]) -> Vec<u8>;

    fn state(&mut self) -> GroupSnapshotState;
    fn own_leaf(&mut self) -> u32;
}
