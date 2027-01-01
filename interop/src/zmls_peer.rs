//! Optional `zmls` FFI adapter linked read-only from `$ZMLS_REPO` into `OUT_DIR`.

use core::ffi::c_void;

use crate::peer::{CommitBundle, GroupSnapshotState, ImplKind, InteropPeer};

unsafe extern "C" {
    fn peer_new(suite: u16, id: *const u8, len: usize, seed: *const [u8; 32], now: u64) -> *mut c_void;
    fn peer_free(h: *mut c_void);
    fn peer_call(
        h: *mut c_void,
        now: u64,
        op: u8,
        data: *const u8,
        len: usize,
        dest: *mut u8,
        cap: usize,
    ) -> isize;
}

fn now_secs() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs()
}

pub struct ZmlsPeer {
    h: *mut c_void,
    suite: u16,
}

impl Drop for ZmlsPeer {
    fn drop(&mut self) {
        if !self.h.is_null() {
            unsafe { peer_free(self.h) };
        }
    }
}

impl ZmlsPeer {
    pub fn new(suite: u16, id: &[u8], seed_u64: u64) -> Self {
        let mut seed = [0u8; 32];
        let mut s = seed_u64 ^ 0x9e37_79b9_7f4a_7c15;
        for chunk in seed.chunks_exact_mut(8) {
            s = s
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            chunk.copy_from_slice(&s.to_le_bytes());
        }
        for (i, b) in id.iter().take(32).enumerate() {
            seed[i] ^= *b;
        }
        let h = unsafe { peer_new(suite, id.as_ptr(), id.len(), &seed, now_secs()) };
        assert!(!h.is_null(), "zmls peer_new failed for suite {suite:#06x}");
        Self {
            h,
            suite,
        }
    }

    fn call_raw(&mut self, op: u8, data: &[u8]) -> Result<Vec<u8>, String> {
        let mut buf = vec![0u8; 1024 * 1024];
        let n = unsafe {
            peer_call(
                self.h,
                now_secs(),
                op,
                data.as_ptr(),
                data.len(),
                buf.as_mut_ptr(),
                buf.len(),
            )
        };
        if n < 0 {
            if n == isize::MIN {
                return Err("buffer overflow".to_string());
            }
            let len = (-n) as usize;
            return Err(String::from_utf8_lossy(&buf[..len]).to_string());
        }
        buf.truncate(n as usize);
        Ok(buf)
    }

    fn call(&mut self, op: u8, data: &[u8]) -> Vec<u8> {
        self.call_raw(op, data)
            .unwrap_or_else(|e| panic!("zmls op {op} (suite {:#06x}) failed: {e}", self.suite))
    }

    fn split_commit(raw: Vec<u8>) -> CommitBundle {
        let c_len = u32::from_be_bytes(raw[..4].try_into().unwrap()) as usize;
        let commit_wire = raw[4..4 + c_len].to_vec();
        let rest = &raw[4 + c_len..];
        let welcome_wire = if rest.is_empty() {
            None
        } else {
            Some(rest.to_vec())
        };
        CommitBundle {
            commit_wire,
            welcome_wire,
        }
    }
}

impl InteropPeer for ZmlsPeer {
    fn kind(&self) -> ImplKind {
        ImplKind::Zmls
    }

    fn create_key_package(&mut self) -> Vec<u8> {
        self.call(0, &[])
    }

    fn create_group(&mut self, group_id: &[u8]) {
        self.call(1, group_id);
    }

    fn join_welcome(&mut self, welcome_wire: &[u8]) {
        self.call(2, welcome_wire);
    }

    fn export_group_info(&mut self) -> Vec<u8> {
        self.call(27, &[])
    }

    fn external_join(&mut self, group_info_wire: &[u8]) -> Vec<u8> {
        self.call(25, group_info_wire)
    }

    fn commit_add(&mut self, kp_wire: &[u8], private: bool) -> CommitBundle {
        let op = if private { 35 } else { 3 };
        Self::split_commit(self.call(op, kp_wire))
    }

    fn commit_remove(&mut self, leaf_idx: u32, private: bool) -> CommitBundle {
        let op = if private { 36 } else { 4 };
        Self::split_commit(self.call(op, &leaf_idx.to_be_bytes()))
    }

    fn commit_update(&mut self, private: bool) -> CommitBundle {
        let op = if private { 37 } else { 5 };
        Self::split_commit(self.call(op, &[]))
    }

    fn commit_pending(&mut self, _private: bool) -> CommitBundle {
        Self::split_commit(self.call(21, &[]))
    }

    fn propose_self_remove(&mut self) -> Vec<u8> {
        self.call(55, &[])
    }

    fn process_proposal(&mut self, wire: &[u8]) {
        self.call(16, wire);
    }

    fn process_commit(&mut self, wire: &[u8], expect_removed: bool) {
        self.call(if expect_removed { 68 } else { 7 }, wire);
    }

    fn try_process_commit_expect_err(&mut self, wire: &[u8]) {
        assert!(self.call_raw(7, wire).is_err());
    }

    fn try_process_message(&mut self, wire: &[u8]) -> Result<(), String> {
        self.call_raw(7, wire).map(|_| ())
    }

    fn try_join_welcome(&mut self, welcome_wire: &[u8]) -> Result<(), String> {
        self.call_raw(2, welcome_wire).map(|_| ())
    }

    fn try_external_join(&mut self, group_info_wire: &[u8]) -> Result<(), String> {
        self.call_raw(25, group_info_wire).map(|_| ())
    }

    fn try_commit_add(&mut self, kp_wire: &[u8]) -> Result<(), String> {
        self.call_raw(3, kp_wire).map(|_| ())
    }

    fn encrypt_app(&mut self, plaintext: &[u8]) -> Vec<u8> {
        self.call(8, plaintext)
    }

    fn decrypt_app(&mut self, wire: &[u8]) -> Vec<u8> {
        self.call(9, wire)
    }

    fn state(&mut self) -> GroupSnapshotState {
        let raw = self.call(10, &[]);
        let nh = if self.suite == 0x0020 { 48 } else { 32 };
        let epoch = u64::from_be_bytes(raw[..8].try_into().unwrap());
        let tree_hash = raw[8..8 + nh].to_vec();
        let epoch_authenticator = raw[8 + nh..8 + 2 * nh].to_vec();
        // followed by varint-prefixed tag, then 32-byte exported secret
        let exported_secret = raw[raw.len() - 32..].to_vec();
        GroupSnapshotState {
            epoch,
            tree_hash,
            epoch_authenticator,
            exported_secret,
        }
    }

    fn own_leaf(&mut self) -> u32 {
        let raw = self.call(11, &[]);
        u32::from_be_bytes(raw[..4].try_into().unwrap())
    }
}
