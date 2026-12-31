//! Bounded RFC 9420 §2.1 TLS presentation-language wire codec.
//! Hand-written with zero proc-macros and zero panics on untrusted input.

use crate::types::{Error, Result};

/// Maximum RFC 9420 §2.1 30-bit variable-length integer (`2^30 - 1`).
pub const MAX_VARINT: u32 = (1u32 << 30) - 1;

/// Default maximum allocation size for a single untrusted opaque vector (16 MiB).
pub const DEFAULT_MAX_OPAQUE: usize = 16 * 1024 * 1024;

/// Exact encoded byte length of an RFC 9420 §2.1 varint for `len`.
#[inline]
pub const fn varint_len(len: usize) -> usize {
    if len < 64 {
        1
    } else if len < 16_384 {
        2
    } else {
        4
    }
}

/// Exact encoded byte length of a varint-prefixed opaque slice of `len` bytes.
#[inline]
pub const fn opaque_wire_len(len: usize) -> usize {
    varint_len(len) + len
}

/// Trait for encoding MLS wire structures.
pub trait Encode {
    fn encode(&self, w: &mut Writer) -> Result<()>;

    fn to_bytes(&self) -> Result<Vec<u8>> {
        let mut w = Writer::new();
        self.encode(&mut w)?;
        Ok(w.into_bytes())
    }
}

/// Trait for decoding MLS wire structures.
pub trait Decode: Sized {
    fn decode(r: &mut Reader<'_>) -> Result<Self>;

    fn from_bytes(bytes: &[u8]) -> Result<Self> {
        let mut r = Reader::new(bytes);
        let val = Self::decode(&mut r)?;
        r.finish()?;
        Ok(val)
    }
}

/// Shared helper for redacted byte-length `Debug` formatting across public wire/protocol types.
pub(crate) struct RedactedBytes(pub(crate) usize);

impl core::fmt::Debug for RedactedBytes {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "<REDACTED: {} bytes>", self.0)
    }
}

/// Strict, bounds-checked TLS wire reader.
#[derive(Clone)]
pub struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl core::fmt::Debug for Reader<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Reader")
            .field("pos", &self.pos)
            .field("remaining", &self.remaining())
            .field("buf", &"<REDACTED>")
            .finish()
    }
}

impl<'a> Reader<'a> {
    #[inline]
    pub fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    #[inline]
    pub fn pos(&self) -> usize {
        self.pos
    }

    #[inline]
    pub fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.pos >= self.buf.len()
    }

    #[inline]
    pub fn rest(&self) -> &'a [u8] {
        self.buf.get(self.pos..).unwrap_or(&[])
    }

    pub fn finish(&self) -> Result<()> {
        if self.pos == self.buf.len() {
            Ok(())
        } else {
            Err(Error::TrailingData)
        }
    }

    pub fn read_slice(&mut self, len: usize) -> Result<&'a [u8]> {
        let end = self.pos.checked_add(len).ok_or(Error::UnexpectedEof)?;
        let slice = self.buf.get(self.pos..end).ok_or(Error::UnexpectedEof)?;
        self.pos = end;
        Ok(slice)
    }

    pub fn read_fixed<const N: usize>(&mut self) -> Result<[u8; N]> {
        let slice = self.read_slice(N)?;
        let mut out = [0u8; N];
        out.copy_from_slice(slice);
        Ok(out)
    }

    pub fn read_u8(&mut self) -> Result<u8> {
        Ok(self.read_fixed::<1>()?[0])
    }

    pub fn read_u16(&mut self) -> Result<u16> {
        Ok(u16::from_be_bytes(self.read_fixed::<2>()?))
    }

    pub fn read_u32(&mut self) -> Result<u32> {
        Ok(u32::from_be_bytes(self.read_fixed::<4>()?))
    }

    pub fn read_u64(&mut self) -> Result<u64> {
        Ok(u64::from_be_bytes(self.read_fixed::<8>()?))
    }

    /// Decode an RFC 9420 §2.1 / RFC 9000 minimal variable-length integer.
    /// Rejects 8-byte prefix (`0b11`) and non-minimal encodings.
    pub fn read_varint(&mut self) -> Result<u32> {
        let b0 = self.read_u8()?;
        let prefix = b0 >> 6;
        let low = u32::from(b0 & 0x3f);
        match prefix {
            0 => Ok(low),
            1 => {
                let b1 = self.read_u8()?;
                let val = (low << 8) | u32::from(b1);
                if val < 64 {
                    return Err(Error::NonMinimalVarint);
                }
                Ok(val)
            }
            2 => {
                let rest = self.read_fixed::<3>()?;
                let val = (low << 24)
                    | (u32::from(rest[0]) << 16)
                    | (u32::from(rest[1]) << 8)
                    | u32::from(rest[2]);
                if val < 16_384 {
                    return Err(Error::NonMinimalVarint);
                }
                Ok(val)
            }
            _ => Err(Error::InvalidVarintPrefix),
        }
    }

    pub fn read_opaque_slice(&mut self) -> Result<&'a [u8]> {
        self.read_opaque_slice_bounded(DEFAULT_MAX_OPAQUE)
    }

    pub fn read_opaque_slice_bounded(&mut self, max_len: usize) -> Result<&'a [u8]> {
        let len = self.read_varint()? as usize;
        if len > max_len {
            return Err(Error::LimitExceeded);
        }
        self.read_slice(len)
    }

    pub fn read_opaque(&mut self) -> Result<Vec<u8>> {
        Ok(self.read_opaque_slice()?.to_vec())
    }

    pub fn read_opaque_bounded(&mut self, max_len: usize) -> Result<Vec<u8>> {
        Ok(self.read_opaque_slice_bounded(max_len)?.to_vec())
    }

    /// Read a varint-prefixed nested vector and return a bounded sub-reader.
    pub fn read_sub_reader(&mut self) -> Result<Reader<'a>> {
        self.read_sub_reader_bounded(DEFAULT_MAX_OPAQUE)
    }

    /// Read a varint-prefixed nested vector with an explicit upper byte bound.
    pub fn read_sub_reader_bounded(&mut self, max_len: usize) -> Result<Reader<'a>> {
        let slice = self.read_opaque_slice_bounded(max_len)?;
        Ok(Reader::new(slice))
    }

    /// Decode an RFC 9420 `optional<T>` (1-byte presence tag `0` or `1`).
    pub fn read_option<T>(&mut self, f: impl FnOnce(&mut Reader<'a>) -> Result<T>) -> Result<Option<T>> {
        match self.read_u8()? {
            0 => Ok(None),
            1 => Ok(Some(f(self)?)),
            _ => Err(Error::InvalidOptionTag),
        }
    }

    /// Decode a varint-prefixed sequence of `T` elements with an item count bound.
    pub fn read_vec_bounded<T>(
        &mut self,
        max_items: usize,
        mut f: impl FnMut(&mut Reader<'a>) -> Result<T>,
    ) -> Result<Vec<T>> {
        let mut sub = self.read_sub_reader()?;
        let mut out = Vec::new();
        while !sub.is_empty() {
            if out.len() >= max_items {
                return Err(Error::LimitExceeded);
            }
            let before = sub.pos();
            let item = f(&mut sub)?;
            if sub.pos() == before {
                return Err(Error::ZeroLengthElement);
            }
            out.push(item);
        }
        Ok(out)
    }

    pub fn read_vec<T: Decode>(&mut self, max_items: usize) -> Result<Vec<T>> {
        self.read_vec_bounded(max_items, T::decode)
    }

    /// Decode a `Vec<u16>` encoded as a varint-prefixed byte vector.
    pub fn read_u16_vec(&mut self, max_items: usize) -> Result<Vec<u16>> {
        let bytes = self.read_opaque_slice()?;
        if bytes.len() % 2 != 0 {
            return Err(Error::InvalidLength);
        }
        let count = bytes.len() / 2;
        if count > max_items {
            return Err(Error::LimitExceeded);
        }
        let mut out = Vec::with_capacity(count);
        for chunk in bytes.as_chunks::<2>().0 {
            out.push(u16::from_be_bytes([chunk[0], chunk[1]]));
        }
        Ok(out)
    }

    /// Decode a `Vec<u32>` encoded as a varint-prefixed byte vector.
    pub fn read_u32_vec(&mut self, max_items: usize) -> Result<Vec<u32>> {
        let bytes = self.read_opaque_slice()?;
        if bytes.len() % 4 != 0 {
            return Err(Error::InvalidLength);
        }
        let count = bytes.len() / 4;
        if count > max_items {
            return Err(Error::LimitExceeded);
        }
        let mut out = Vec::with_capacity(count);
        for chunk in bytes.as_chunks::<4>().0 {
            out.push(u32::from_be_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]));
        }
        Ok(out)
    }
}

/// TLS wire writer with RFC 9420 §2.1 varints.
#[derive(Default, Clone)]
pub struct Writer {
    buf: Vec<u8>,
    counting: bool,
    counted_len: usize,
}

impl core::fmt::Debug for Writer {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Writer")
            .field("len", &self.len())
            .field("counting", &self.counting)
            .field("buf", &"<REDACTED>")
            .finish()
    }
}

impl Writer {
    #[inline]
    pub fn new() -> Self {
        Self {
            buf: Vec::new(),
            counting: false,
            counted_len: 0,
        }
    }

    #[inline]
    pub fn with_capacity(cap: usize) -> Self {
        Self {
            buf: Vec::with_capacity(cap),
            counting: false,
            counted_len: 0,
        }
    }

    /// Zero-allocation byte-counting writer for exact wire-length queries.
    #[inline]
    pub(crate) fn counting() -> Self {
        Self {
            buf: Vec::new(),
            counting: true,
            counted_len: 0,
        }
    }

    /// Compute the exact RFC 9420 wire length of any `Encode` value without allocating.
    pub fn encoded_len<T: Encode + ?Sized>(val: &T) -> Result<usize> {
        let mut w = Self::counting();
        val.encode(&mut w)?;
        Ok(w.len())
    }

    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        &self.buf
    }

    #[inline]
    pub fn len(&self) -> usize {
        if self.counting {
            self.counted_len
        } else {
            self.buf.len()
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn into_bytes(self) -> Vec<u8> {
        self.buf
    }

    #[inline]
    pub fn write_u8(&mut self, v: u8) {
        if self.counting {
            self.counted_len = self.counted_len.saturating_add(1);
        } else {
            self.buf.push(v);
        }
    }

    #[inline]
    pub fn write_u16(&mut self, v: u16) {
        if self.counting {
            self.counted_len = self.counted_len.saturating_add(2);
        } else {
            self.buf.extend_from_slice(&v.to_be_bytes());
        }
    }

    #[inline]
    pub fn write_u32(&mut self, v: u32) {
        if self.counting {
            self.counted_len = self.counted_len.saturating_add(4);
        } else {
            self.buf.extend_from_slice(&v.to_be_bytes());
        }
    }

    #[inline]
    pub fn write_u64(&mut self, v: u64) {
        if self.counting {
            self.counted_len = self.counted_len.saturating_add(8);
        } else {
            self.buf.extend_from_slice(&v.to_be_bytes());
        }
    }

    #[inline]
    pub fn write_bytes(&mut self, b: &[u8]) {
        if self.counting {
            self.counted_len = self.counted_len.saturating_add(b.len());
        } else {
            self.buf.extend_from_slice(b);
        }
    }

    pub fn write_varint(&mut self, len: usize) -> Result<()> {
        let v = u32::try_from(len).map_err(|_| Error::LengthOverflow)?;
        if v > MAX_VARINT {
            return Err(Error::LengthOverflow);
        }
        if self.counting {
            let n = if v < 64 {
                1
            } else if v < 16_384 {
                2
            } else {
                4
            };
            self.counted_len = self.counted_len.saturating_add(n);
            return Ok(());
        }
        if v < 64 {
            self.buf.push(v as u8);
        } else if v < 16_384 {
            let encoded = (v as u16) | 0x4000;
            self.buf.extend_from_slice(&encoded.to_be_bytes());
        } else {
            let encoded = v | 0x8000_0000;
            self.buf.extend_from_slice(&encoded.to_be_bytes());
        }
        Ok(())
    }

    pub fn write_opaque(&mut self, b: &[u8]) -> Result<()> {
        self.write_varint(b.len())?;
        self.write_bytes(b);
        Ok(())
    }

    pub fn write_sub(&mut self, f: impl FnOnce(&mut Writer) -> Result<()>) -> Result<()> {
        if self.counting {
            let mut sub = Writer::counting();
            f(&mut sub)?;
            let sub_len = sub.len();
            self.write_varint(sub_len)?;
            self.counted_len = self.counted_len.saturating_add(sub_len);
            return Ok(());
        }
        let mut sub = Writer::new();
        f(&mut sub)?;
        self.write_opaque(sub.as_slice())
    }

    pub fn write_option<T>(
        &mut self,
        opt: &Option<T>,
        f: impl FnOnce(&T, &mut Writer) -> Result<()>,
    ) -> Result<()> {
        match opt {
            None => {
                self.write_u8(0);
                Ok(())
            }
            Some(v) => {
                self.write_u8(1);
                f(v, self)
            }
        }
    }

    pub fn write_vec<T: Encode>(&mut self, items: &[T]) -> Result<()> {
        self.write_sub(|w| {
            for item in items {
                item.encode(w)?;
            }
            Ok(())
        })
    }

    pub fn write_u16_vec(&mut self, items: &[u16]) -> Result<()> {
        let byte_len = items.len().checked_mul(2).ok_or(Error::LengthOverflow)?;
        self.write_varint(byte_len)?;
        for &v in items {
            self.write_u16(v);
        }
        Ok(())
    }

    pub fn write_u32_vec(&mut self, items: &[u32]) -> Result<()> {
        let byte_len = items.len().checked_mul(4).ok_or(Error::LengthOverflow)?;
        self.write_varint(byte_len)?;
        for &v in items {
            self.write_u32(v);
        }
        Ok(())
    }

    /// Zeroize the internal buffer explicitly (for secret-bearing writers).
    pub fn zeroize_buf(&mut self) {
        #[cfg(not(kani))]
        {
            use zeroize::Zeroize as _;
            self.buf.zeroize();
        }
    }
}

/// Guarded `Writer` that zeroizes its internal buffer on drop (used for snapshots & GroupSecrets).
pub struct SecretWriter {
    inner: Writer,
}

impl Default for SecretWriter {
    fn default() -> Self {
        Self::new()
    }
}

impl SecretWriter {
    pub fn new() -> Self {
        Self {
            inner: Writer::new(),
        }
    }

    pub fn with_capacity(cap: usize) -> Self {
        Self {
            inner: Writer::with_capacity(cap),
        }
    }

    pub fn writer(&mut self) -> &mut Writer {
        &mut self.inner
    }

    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        self.inner.as_slice()
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.inner.buf.capacity()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.inner.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }

    /// Consume this `SecretWriter` into a `SecretBytes` without copying or leaving unzeroized heap data.
    #[inline]
    pub fn into_secret_bytes(mut self) -> crate::types::SecretBytes {
        let buf = core::mem::take(&mut self.inner.buf);
        crate::types::SecretBytes::new(buf)
    }
}

impl Drop for SecretWriter {
    fn drop(&mut self) {
        self.inner.zeroize_buf();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn varint_boundaries_and_non_minimal_rejected() {
        for &v in &[0usize, 1, 63, 64, 16_383, 16_384, MAX_VARINT as usize] {
            let mut w = Writer::new();
            assert!(w.write_varint(v).is_ok());
            let mut r = Reader::new(w.as_slice());
            assert_eq!(r.read_varint().ok(), Some(v as u32));
            assert!(r.finish().is_ok());
        }
        // Non-minimal 2-byte encoding of 63
        let mut r = Reader::new(&[0x40, 0x3f]);
        assert_eq!(r.read_varint(), Err(Error::NonMinimalVarint));
        // Non-minimal 4-byte encoding of 16383
        let mut r = Reader::new(&[0x80, 0x00, 0x3f, 0xff]);
        assert_eq!(r.read_varint(), Err(Error::NonMinimalVarint));
        // 8-byte prefix forbidden by RFC 9420 §2.1
        let mut r = Reader::new(&[0xc0, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(r.read_varint(), Err(Error::InvalidVarintPrefix));
        // Overflow > 2^30 - 1
        let mut w = Writer::new();
        assert_eq!(w.write_varint((MAX_VARINT as usize) + 1), Err(Error::LengthOverflow));
    }
}
