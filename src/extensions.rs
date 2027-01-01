//! RFC 9420 §11.1/§13.5 & `draft-ietf-mls-extensions-11` component and extension validation.
//! Enforces:
//! - Two-epoch `RequiredComponent` checks (current AND resulting epoch).
//! - GREASE & `0x0000` rejection across GroupContext, ReInit, GCE, RequiredCapabilities, SafeAAD,
//!   AppDataUpdate, and AppEphemeral.
//! - `AppAck` (5) and `content_media_types` (3) syntax validation at ALL extension sites.

use std::collections::BTreeMap;

use crate::codec::{DEFAULT_MAX_OPAQUE, Decode, Encode, Reader, Writer, opaque_wire_len};
use crate::types::{
    Error, Extension, KeyPackage, LeafNode, MAX_CAPABILITIES, MAX_EXTENSIONS, RequiredCapabilities,
    Result, is_component_grease, is_rfc9420_grease,
};

/// Draft-11 built-in component IDs.
pub const COMP_APP_COMPONENTS: u16 = 1;
pub const COMP_SAFE_AAD: u16 = 2;
pub const COMP_CONTENT_MEDIA_TYPES: u16 = 3;
pub const COMP_LAST_RESORT_KEY_PACKAGE: u16 = 4;
pub const COMP_APP_ACK: u16 = 5;

/// Where an extension or component payload appears (controls allowed extensions/components & GREASE rules).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExtensionSite {
    LeafNode,
    GroupContext,
    KeyPackage,
    GroupInfo,
    AppEphemeral,
}

/// Entry inside an `AppDataDictionary` (extension 6) or `SafeAAD`.
#[derive(Clone, PartialEq, Eq)]
pub struct ComponentData {
    pub component_id: u16,
    pub data: Vec<u8>,
}

impl Encode for ComponentData {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_u16(self.component_id);
        w.write_opaque(&self.data)
    }
}

impl Decode for ComponentData {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Ok(Self {
            component_id: r.read_u16()?,
            data: r.read_opaque()?,
        })
    }
}

/// Draft-11 `AppAck` (component 5) inclusive message range for one sender in the current epoch.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MessageRange {
    pub sender: u32,
    pub first_generation: u32,
    pub last_generation: u32,
}

impl Encode for MessageRange {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_u32(self.sender);
        w.write_u32(self.first_generation);
        w.write_u32(self.last_generation);
        Ok(())
    }
}

impl Decode for MessageRange {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        let sender = r.read_u32()?;
        let first_generation = r.read_u32()?;
        let last_generation = r.read_u32()?;
        if first_generation > last_generation {
            return Err(Error::InvalidAppAck);
        }
        Ok(Self {
            sender,
            first_generation,
            last_generation,
        })
    }
}

/// Draft-11 `AppDataUpdate` operation (proposal 8).
#[derive(Clone, PartialEq, Eq)]
pub enum AppDataUpdateOp {
    Update(Vec<u8>),
    Remove,
}

/// Reject `0x0000` and RFC 9420 §13.5 GREASE IDs (`0x0A0A..=0xEAEA`, 15 values).
#[inline]
pub fn reject_zero_or_grease(id: u16) -> Result<()> {
    if id == 0 {
        return Err(Error::ZeroIdNotAllowed);
    }
    if is_rfc9420_grease(id) {
        return Err(Error::GreaseNotAllowed(id));
    }
    Ok(())
}

/// Reject `0x0000` and `draft-ietf-mls-extensions-11` §7.5 component GREASE IDs (`0x0A0A..=0x7A7A`, 8 values).
#[inline]
pub fn reject_zero_or_component_grease(id: u16) -> Result<()> {
    if id == 0 {
        return Err(Error::ZeroIdNotAllowed);
    }
    if is_component_grease(id) {
        return Err(Error::GreaseNotAllowed(id));
    }
    Ok(())
}

/// Decode a component ID list (`component_id<V>`, u16 vector).
/// Rejects `0x0000`, duplicates, and draft-11 component GREASE unless `allow_grease` is true.
pub fn decode_component_list(bytes: &[u8], allow_grease: bool) -> Result<Vec<u16>> {
    let mut r = Reader::new(bytes);
    let ids = r.read_u16_vec(MAX_CAPABILITIES)?;
    r.finish()?;
    for (i, &id) in ids.iter().enumerate() {
        if id == 0 {
            return Err(Error::ZeroIdNotAllowed);
        }
        if !allow_grease && is_component_grease(id) {
            return Err(Error::GreaseNotAllowed(id));
        }
        if ids[..i].contains(&id) {
            return Err(Error::InvalidExtension);
        }
    }
    Ok(ids)
}

/// Encode a component ID list (`u16` vector).
pub fn encode_component_list(ids: &[u16]) -> Result<Vec<u8>> {
    let mut w = Writer::new();
    w.write_u16_vec(ids)?;
    Ok(w.into_bytes())
}

fn is_grease_allowed_site(site: ExtensionSite) -> bool {
    matches!(site, ExtensionSite::LeafNode | ExtensionSite::KeyPackage | ExtensionSite::GroupInfo)
}

/// Decode and validate an `AppDataDictionary` (extension 6):
/// strictly increasing distinct `component_id`s, plus component 1–5 syntax checks at `site`.
pub fn decode_dictionary(bytes: &[u8], site: ExtensionSite) -> Result<Vec<ComponentData>> {
    let mut r = Reader::new(bytes);
    let entries: Vec<ComponentData> = r.read_vec(MAX_EXTENSIONS)?;
    r.finish()?;

    let allow_grease = is_grease_allowed_site(site);
    let mut prev: Option<u16> = None;
    for entry in &entries {
        if entry.component_id == 0 {
            return Err(Error::ZeroIdNotAllowed);
        }
        if !allow_grease && is_component_grease(entry.component_id) {
            return Err(Error::GreaseNotAllowed(entry.component_id));
        }
        if prev.is_some_and(|p| entry.component_id <= p) {
            return Err(Error::InvalidExtension);
        }
        prev = Some(entry.component_id);
        validate_component_payload(entry.component_id, &entry.data, site)?;
    }

    // Draft-11 §5: In LeafNode and GroupContext, any component ID outside {1, 2}
    // MUST be listed in that object's own `app_components` (component 1).
    if matches!(site, ExtensionSite::LeafNode | ExtensionSite::GroupContext) {
        let declared = entries
            .iter()
            .find(|e| e.component_id == COMP_APP_COMPONENTS)
            .map(|e| decode_component_list(&e.data, allow_grease))
            .transpose()?
            .unwrap_or_default();
        for entry in &entries {
            if !matches!(entry.component_id, COMP_APP_COMPONENTS | COMP_SAFE_AAD)
                && !declared.contains(&entry.component_id)
            {
                return Err(Error::MissingRequiredComponent(entry.component_id));
            }
        }
    }

    Ok(entries)
}

/// Encode an `AppDataDictionary` (must be strictly increasing by `component_id`).
pub fn encode_dictionary(entries: &[ComponentData]) -> Result<Vec<u8>> {
    let mut prev: Option<u16> = None;
    for e in entries {
        if e.component_id == 0 {
            return Err(Error::ZeroIdNotAllowed);
        }
        if prev.is_some_and(|p| e.component_id <= p) {
            return Err(Error::InvalidExtension);
        }
        prev = Some(e.component_id);
    }
    let mut w = Writer::new();
    w.write_vec(entries)?;
    Ok(w.into_bytes())
}

/// Validate a single component's payload syntax & site constraints (`1..=5`) per
/// `draft-ietf-mls-extensions-11` §§4.7, 4.8, 6.1, 6.2 & IANA MLS Application Components Registry.
pub fn validate_component_payload(
    component_id: u16,
    data: &[u8],
    site: ExtensionSite,
) -> Result<()> {
    let allow_grease = is_grease_allowed_site(site);
    match component_id {
        COMP_APP_COMPONENTS | COMP_SAFE_AAD => {
            if !matches!(site, ExtensionSite::LeafNode | ExtensionSite::GroupContext) {
                return Err(Error::InvalidExtension);
            }
            let _ = decode_component_list(data, allow_grease)?;
            Ok(())
        }
        COMP_CONTENT_MEDIA_TYPES => {
            if !matches!(site, ExtensionSite::LeafNode | ExtensionSite::GroupContext) {
                return Err(Error::InvalidExtension);
            }
            validate_media_type_list(data)
        }
        COMP_LAST_RESORT_KEY_PACKAGE => {
            if site != ExtensionSite::KeyPackage || !data.is_empty() {
                return Err(Error::InvalidExtension);
            }
            Ok(())
        }
        COMP_APP_ACK => {
            if site != ExtensionSite::AppEphemeral {
                return Err(Error::InvalidExtension);
            }
            let _ = decode_app_ack(data)?;
            Ok(())
        }
        _ => Ok(()),
    }
}

/// Decode and validate `AppAck` (component 5) message ranges.
pub fn decode_app_ack(bytes: &[u8]) -> Result<Vec<MessageRange>> {
    let mut r = Reader::new(bytes);
    let ranges: Vec<MessageRange> = r.read_vec(MAX_CAPABILITIES)?;
    r.finish()?;
    Ok(ranges)
}

/// Encode `AppAck` (component 5) message ranges.
pub fn encode_app_ack(ranges: &[MessageRange]) -> Result<Vec<u8>> {
    for mr in ranges {
        if mr.first_generation > mr.last_generation {
            return Err(Error::InvalidAppAck);
        }
    }
    let mut w = Writer::new();
    w.write_vec(ranges)?;
    Ok(w.into_bytes())
}

fn is_http_tchar(b: u8) -> bool {
    b.is_ascii_alphanumeric()
        || matches!(
            b,
            b'!' | b'#' | b'$' | b'%' | b'&' | b'\'' | b'*' | b'+' | b'-' | b'.' | b'^' | b'_'
                | b'`' | b'|' | b'~'
        )
}

/// Validate a single `type/subtype` media type string.
pub(crate) fn validate_media_type_name(s: &[u8]) -> Result<()> {
    let slash = s
        .iter()
        .position(|&b| b == b'/')
        .ok_or(Error::InvalidMediaType)?;
    let (ty, rest) = s.split_at(slash);
    let subtype = &rest[1..];
    if ty.is_empty() || subtype.is_empty() || subtype.contains(&b'/') {
        return Err(Error::InvalidMediaType);
    }
    if !ty.iter().all(|&b| is_http_tchar(b)) || !subtype.iter().all(|&b| is_http_tchar(b)) {
        return Err(Error::InvalidMediaType);
    }
    Ok(())
}

/// Validate draft-11 `MediaTypeList` (component 3 `content_media_types`):
/// non-empty list of `MediaType { media_type<V>, parameters<V> }`.
pub fn validate_media_type_list(bytes: &[u8]) -> Result<()> {
    let mut r = Reader::new(bytes);
    let mut list_sub = r.read_sub_reader()?;
    r.finish()?;
    if list_sub.is_empty() {
        return Err(Error::InvalidMediaType);
    }
    let mut count = 0usize;
    while !list_sub.is_empty() {
        count += 1;
        if count > MAX_CAPABILITIES {
            return Err(Error::LimitExceeded);
        }
        let mt = list_sub.read_opaque_slice()?;
        validate_media_type_name(mt)?;
        let mut params_sub = list_sub.read_sub_reader()?;
        let mut pcount = 0usize;
        while !params_sub.is_empty() {
            pcount += 1;
            if pcount > MAX_CAPABILITIES {
                return Err(Error::LimitExceeded);
            }
            let pname = params_sub.read_opaque_slice()?;
            if pname.is_empty() || !pname.iter().all(|&b| is_http_tchar(b)) {
                return Err(Error::InvalidMediaType);
            }
            let pval = params_sub.read_opaque_slice()?;
            // Draft-11 §6.2.2 / RFC 9110: parameter values allow HTAB (0x09), SP (0x20), VCHAR (0x21..=0x7e).
            if pval.is_empty()
                || !pval
                    .iter()
                    .all(|&b| b == 0x09 || b == 0x20 || (0x21..=0x7e).contains(&b))
            {
                return Err(Error::InvalidMediaType);
            }
        }
    }
    Ok(())
}

/// Single media-type entry `(type/subtype, &[(param_name, param_value)])`.
pub type MediaTypeEntry<'a> = (&'a [u8], &'a [(&'a [u8], &'a [u8])]);

/// Encode a `MediaTypeList` helper for tests & callers.
pub fn encode_media_type_list(types: &[MediaTypeEntry<'_>]) -> Result<Vec<u8>> {
    if types.is_empty() {
        return Err(Error::InvalidMediaType);
    }
    let mut w = Writer::new();
    w.write_sub(|list_w| {
        for &(mt, params) in types {
            validate_media_type_name(mt)?;
            list_w.write_opaque(mt)?;
            list_w.write_sub(|pw| {
                for &(k, v) in params {
                    pw.write_opaque(k)?;
                    pw.write_opaque(v)?;
                }
                Ok(())
            })?;
        }
        Ok(())
    })?;
    let bytes = w.into_bytes();
    validate_media_type_list(&bytes)?;
    Ok(bytes)
}

/// Validate an extension list at a specific `ExtensionSite`.
/// Rejects duplicates, `0x0000`, disallowed GREASE, invalid `RequiredCapabilities`,
/// invalid `AppDataDictionary` (incl. `AppAck` & `content_media_types`), and invalid `LastResort`.
pub fn validate_extensions(exts: &[Extension], site: ExtensionSite) -> Result<()> {
    if exts.len() > MAX_EXTENSIONS {
        return Err(Error::LimitExceeded);
    }
    let max_total = if site == ExtensionSite::GroupInfo {
        crate::tree::MAX_TREE_WIRE_BYTES
    } else {
        DEFAULT_MAX_OPAQUE
    };
    let mut total_encoded = 0usize;
    let allow_grease = is_grease_allowed_site(site);
    for (i, ext) in exts.iter().enumerate() {
        let max_item = if site == ExtensionSite::GroupInfo
            && ext.extension_type == Extension::RATCHET_TREE
        {
            crate::tree::MAX_TREE_WIRE_BYTES
        } else {
            DEFAULT_MAX_OPAQUE
        };
        if ext.extension_data.len() > max_item {
            return Err(Error::LimitExceeded);
        }
        total_encoded = total_encoded
            .saturating_add(2)
            .saturating_add(opaque_wire_len(ext.extension_data.len()));
        if total_encoded > max_total {
            return Err(Error::LimitExceeded);
        }
        if ext.extension_type == 0 {
            return Err(Error::ZeroIdNotAllowed);
        }
        if !allow_grease && is_rfc9420_grease(ext.extension_type) {
            return Err(Error::GreaseNotAllowed(ext.extension_type));
        }
        if exts[..i]
            .iter()
            .any(|prev| prev.extension_type == ext.extension_type)
        {
            return Err(Error::DuplicateExtension);
        }
        match ext.extension_type {
            Extension::REQUIRED_CAPABILITIES => {
                if site != ExtensionSite::GroupContext {
                    return Err(Error::InvalidExtension);
                }
                let req = RequiredCapabilities::from_bytes(&ext.extension_data)?;
                for &id in req
                    .extension_types
                    .iter()
                    .chain(req.proposal_types.iter())
                    .chain(req.credential_types.iter())
                {
                    reject_zero_or_grease(id)?;
                }
            }
            Extension::APP_DATA_DICTIONARY => {
                let _ = scan_dictionary_builtin_slices(&ext.extension_data, site)?;
            }
            Extension::LAST_RESORT_LEGACY => {
                if site != ExtensionSite::KeyPackage || !ext.extension_data.is_empty() {
                    return Err(Error::InvalidExtension);
                }
            }
            Extension::RATCHET_TREE | Extension::EXTERNAL_PUB => {
                if site != ExtensionSite::GroupInfo {
                    return Err(Error::InvalidExtension);
                }
            }
            Extension::EXTERNAL_SENDERS => {
                if site != ExtensionSite::GroupContext {
                    return Err(Error::InvalidExtension);
                }
                let mut r = Reader::new(&ext.extension_data);
                let _: Vec<crate::types::ExternalSender> = r.read_vec(MAX_CAPABILITIES)?;
                r.finish()?;
            }
            Extension::APPLICATION_ID if site != ExtensionSite::LeafNode => {
                return Err(Error::InvalidExtension);
            }
            _ => {}
        }
    }
    Ok(())
}

/// Find an extension by type ID.
pub fn find_extension(exts: &[Extension], ty: u16) -> Option<&[u8]> {
    exts.iter()
        .find(|e| e.extension_type == ty)
        .map(|e| e.extension_data.as_slice())
}

/// Check if a `KeyPackage` is marked `last_resort` via legacy ext `0x000a`,
/// draft-11 dictionary component 4, or both.
pub fn key_package_is_last_resort(kp: &KeyPackage) -> Result<bool> {
    if let Some(legacy) = find_extension(&kp.extensions, Extension::LAST_RESORT_LEGACY) {
        if !legacy.is_empty() {
            return Err(Error::InvalidExtension);
        }
        return Ok(true);
    }
    if let Some(dict_bytes) = find_extension(&kp.extensions, Extension::APP_DATA_DICTIONARY) {
        let dict = decode_dictionary(dict_bytes, ExtensionSite::KeyPackage)?;
        if dict
            .iter()
            .any(|c| c.component_id == COMP_LAST_RESORT_KEY_PACKAGE)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

struct DictBuiltins<'a> {
    app_components: Option<&'a [u8]>,
    safe_aad: Option<&'a [u8]>,
}

/// Zero-copy scan & full validation of a wire `AppDataDictionary` (extension 6), returning
/// borrowed slices for `COMP_APP_COMPONENTS` (1) and `COMP_SAFE_AAD` (2) while enforcing every
/// `decode_dictionary` invariant (strict ascending IDs, GREASE, component 1–5 payload syntax,
/// and draft-11 §5 `app_components` declaration) without cloning arbitrary component payloads.
fn scan_dictionary_builtin_slices(
    bytes: &[u8],
    site: ExtensionSite,
) -> Result<DictBuiltins<'_>> {
    let mut r = Reader::new(bytes);
    let mut sub = r.read_sub_reader()?;
    r.finish()?;
    let allow_grease = is_grease_allowed_site(site);
    let check_declared = matches!(site, ExtensionSite::LeafNode | ExtensionSite::GroupContext);
    let mut prev: Option<u16> = None;
    let mut count = 0usize;
    let mut app_components = None;
    let mut safe_aad = None;
    let mut cids = Vec::new();
    while !sub.is_empty() {
        count += 1;
        if count > MAX_EXTENSIONS {
            return Err(Error::LimitExceeded);
        }
        let cid = sub.read_u16()?;
        let data = sub.read_opaque_slice()?;
        if cid == 0 {
            return Err(Error::ZeroIdNotAllowed);
        }
        if !allow_grease && is_component_grease(cid) {
            return Err(Error::GreaseNotAllowed(cid));
        }
        if prev.is_some_and(|p| cid <= p) {
            return Err(Error::InvalidExtension);
        }
        prev = Some(cid);
        validate_component_payload(cid, data, site)?;
        if cid == COMP_APP_COMPONENTS {
            app_components = Some(data);
        } else if cid == COMP_SAFE_AAD {
            safe_aad = Some(data);
        } else if check_declared {
            cids.push(cid);
        }
    }
    if check_declared && !cids.is_empty() {
        let declared = app_components
            .map(|b| decode_component_list(b, allow_grease))
            .transpose()?
            .unwrap_or_default();
        for cid in cids {
            if !declared.contains(&cid) {
                return Err(Error::MissingRequiredComponent(cid));
            }
        }
    }
    Ok(DictBuiltins {
        app_components,
        safe_aad,
    })
}

/// Zero-copy membership test for a component ID inside an already-validated `GroupContext` dictionary.
pub(crate) fn dictionary_contains_component(gc_exts: &[Extension], target_id: u16) -> Result<bool> {
    let Some(dict_bytes) = find_extension(gc_exts, Extension::APP_DATA_DICTIONARY) else {
        return Ok(false);
    };
    let mut r = Reader::new(dict_bytes);
    let mut sub = r.read_sub_reader()?;
    r.finish()?;
    while !sub.is_empty() {
        let cid = sub.read_u16()?;
        let _ = sub.read_opaque_slice()?;
        if cid == target_id {
            return Ok(true);
        }
        if cid > target_id {
            return Ok(false);
        }
    }
    Ok(false)
}

/// Whether `SafeAAD` framing (component 2 in `GroupContext` ext 6) is active (zero-copy).
pub fn safe_aad_enabled(gc_exts: &[Extension]) -> Result<bool> {
    let Some(dict_bytes) = find_extension(gc_exts, Extension::APP_DATA_DICTIONARY) else {
        return Ok(false);
    };
    let builtins = scan_dictionary_builtin_slices(dict_bytes, ExtensionSite::GroupContext)?;
    Ok(builtins.safe_aad.is_some())
}

/// Fast `O(1)` zero-copy `SafeAAD` check on an already-validated `GroupContext` extension list.
pub(crate) fn validate_message_aad_fast(gc_exts: &[Extension], aad: &[u8]) -> Result<()> {
    if dictionary_contains_component(gc_exts, COMP_SAFE_AAD)? {
        validate_safe_aad_bytes(aad)?;
    }
    Ok(())
}

fn validate_safe_aad_bytes(bytes: &[u8]) -> Result<()> {
    let mut r = Reader::new(bytes);
    let mut sub = r.read_sub_reader().map_err(|_| Error::InvalidSafeAad)?;
    r.finish().map_err(|_| Error::InvalidSafeAad)?;
    let mut prev: Option<u16> = None;
    let mut count = 0usize;
    while !sub.is_empty() {
        count += 1;
        if count > MAX_EXTENSIONS {
            return Err(Error::InvalidSafeAad);
        }
        let cid = sub.read_u16().map_err(|_| Error::InvalidSafeAad)?;
        let _ = sub.read_opaque_slice().map_err(|_| Error::InvalidSafeAad)?;
        reject_zero_or_component_grease(cid).map_err(|_| Error::InvalidSafeAad)?;
        if prev.is_some_and(|p| cid <= p) {
            return Err(Error::InvalidSafeAad);
        }
        prev = Some(cid);
    }
    Ok(())
}

/// Return the canonical empty AAD bytes for the given `GroupContext` extensions:
/// `[0x00]` when `SafeAAD` is negotiated, otherwise `[]`.
pub fn empty_aad(gc_exts: &[Extension]) -> Result<Vec<u8>> {
    if safe_aad_enabled(gc_exts)? {
        Ok(vec![0x00])
    } else {
        Ok(Vec::new())
    }
}

/// Encode a `SafeAAD` component vector (strictly increasing, non-zero, non-GREASE IDs).
pub fn encode_safe_aad(items: &[ComponentData]) -> Result<Vec<u8>> {
    let mut prev: Option<u16> = None;
    for item in items {
        reject_zero_or_component_grease(item.component_id)?;
        if let Some(p) = prev
            && item.component_id <= p {
                return Err(Error::InvalidSafeAad);
            }
        prev = Some(item.component_id);
    }
    let mut w = Writer::new();
    w.write_vec(items)?;
    Ok(w.into_bytes())
}

/// Decode and validate `SafeAAD` bytes.
pub fn decode_safe_aad(bytes: &[u8]) -> Result<Vec<ComponentData>> {
    let mut r = Reader::new(bytes);
    let items: Vec<ComponentData> = r.read_vec(MAX_EXTENSIONS).map_err(|_| Error::InvalidSafeAad)?;
    r.finish().map_err(|_| Error::InvalidSafeAad)?;
    let mut prev: Option<u16> = None;
    for item in &items {
        reject_zero_or_component_grease(item.component_id).map_err(|_| Error::InvalidSafeAad)?;
        if let Some(p) = prev
            && item.component_id <= p {
                return Err(Error::InvalidSafeAad);
            }
        prev = Some(item.component_id);
    }
    Ok(items)
}

/// Enforce `SafeAAD` framing on message `authenticated_data` when negotiated in `gc_exts`.
pub fn validate_message_aad(gc_exts: &[Extension], aad: &[u8]) -> Result<()> {
    if safe_aad_enabled(gc_exts)? {
        validate_safe_aad_bytes(aad)?;
    }
    Ok(())
}

/// Check that a `LeafNode` has valid self-consistent capabilities for `suite` (RFC 9420 §7.2–7.3).
pub fn check_leaf_capabilities(suite: crate::types::CipherSuite, leaf: &LeafNode) -> Result<()> {
    if !leaf
        .capabilities
        .versions
        .contains(&(crate::types::ProtocolVersion::Mls10 as u16))
        || !leaf.capabilities.cipher_suites.contains(&suite.id())
        || !leaf
            .capabilities
            .credentials
            .contains(&leaf.credential.credential_type())
    {
        return Err(Error::InvalidLeafNode);
    }
    // RFC 9420 §7.2: default extensions (1..=5) & proposals (1..=7) MUST NOT appear in Capabilities.
    if leaf.capabilities.extensions.iter().any(|&e| (1..=5).contains(&e))
        || leaf.capabilities.proposals.iter().any(|&p| (1..=7).contains(&p))
    {
        return Err(Error::InvalidLeafNode);
    }
    // RFC 9420 §13.5: GREASE values in LeafNode.extensions MUST also be listed in capabilities.
    for ext in &leaf.extensions {
        if ext.extension_type > 5 && !leaf.capabilities.extensions.contains(&ext.extension_type) {
            return Err(Error::UnsupportedExtension(ext.extension_type));
        }
    }
    Ok(())
}

/// Pre-parsed GroupContext extension/capability/component requirements (hoisted outside leaf loops).
pub(crate) struct ContextRequirements {
    non_default_exts: Vec<u16>,
    req_caps: Option<RequiredCapabilities>,
    req_comps: Vec<u16>,
    req_safe_aad: Vec<u16>,
}

impl ContextRequirements {
    pub(crate) fn parse(gc_exts: &[Extension]) -> Result<Self> {
        let non_default_exts = gc_exts
            .iter()
            .filter_map(|e| (e.extension_type > 5).then_some(e.extension_type))
            .collect();
        let req_caps = find_extension(gc_exts, Extension::REQUIRED_CAPABILITIES)
            .map(RequiredCapabilities::from_bytes)
            .transpose()?;
        let mut req_comps = Vec::new();
        let mut req_safe_aad = Vec::new();
        if let Some(gc_dict_bytes) = find_extension(gc_exts, Extension::APP_DATA_DICTIONARY) {
            let builtins =
                scan_dictionary_builtin_slices(gc_dict_bytes, ExtensionSite::GroupContext)?;
            // Draft-11 §5: support for app_components (1) and safe_aad (2) is implied by
            // app_data_dictionary extension support; entries for either in a list are ignored.
            if let Some(raw) = builtins.app_components {
                for id in decode_component_list(raw, false)? {
                    if !matches!(id, COMP_APP_COMPONENTS | COMP_SAFE_AAD) {
                        req_comps.push(id);
                    }
                }
            }
            if let Some(raw) = builtins.safe_aad {
                for id in decode_component_list(raw, false)? {
                    if !matches!(id, COMP_APP_COMPONENTS | COMP_SAFE_AAD) {
                        req_safe_aad.push(id);
                    }
                }
            }
        }
        Ok(Self {
            non_default_exts,
            req_caps,
            req_comps,
            req_safe_aad,
        })
    }

    pub(crate) fn check_leaf(&self, leaf: &LeafNode) -> Result<()> {
        for &ext_id in &self.non_default_exts {
            if !leaf.capabilities.extensions.contains(&ext_id) {
                return Err(Error::UnsupportedExtension(ext_id));
            }
        }
        if let Some(ref req) = self.req_caps {
            for &ext_id in &req.extension_types {
                if ext_id > 5 && !leaf.capabilities.extensions.contains(&ext_id) {
                    return Err(Error::UnsupportedExtension(ext_id));
                }
            }
            for &prop_id in &req.proposal_types {
                if prop_id > 7 && !leaf.capabilities.proposals.contains(&prop_id) {
                    return Err(Error::UnsupportedProposalType(prop_id));
                }
            }
            for &cred_id in &req.credential_types {
                if !leaf.capabilities.credentials.contains(&cred_id) {
                    return Err(Error::UnsupportedCredentialType(cred_id));
                }
            }
        }
        if self.req_comps.is_empty() && self.req_safe_aad.is_empty() {
            return Ok(());
        }
        // Draft-11 §5: an absent app_components or safe_aad component (or absent dictionary)
        // in a LeafNode is equivalent to an empty list.
        let (leaf_comps, leaf_safe_aad) = match find_extension(
            &leaf.extensions,
            Extension::APP_DATA_DICTIONARY,
        ) {
            Some(bytes) => {
                let builtins = scan_dictionary_builtin_slices(bytes, ExtensionSite::LeafNode)?;
                (
                    builtins
                        .app_components
                        .map(|b| decode_component_list(b, true))
                        .transpose()?
                        .unwrap_or_default(),
                    builtins
                        .safe_aad
                        .map(|b| decode_component_list(b, true))
                        .transpose()?
                        .unwrap_or_default(),
                )
            }
            None => (Vec::new(), Vec::new()),
        };
        for &id in &self.req_comps {
            if !leaf_comps.contains(&id) {
                return Err(Error::MissingRequiredComponent(id));
            }
        }
        for &id in &self.req_safe_aad {
            if !leaf_safe_aad.contains(&id) {
                return Err(Error::MissingRequiredComponent(id));
            }
        }
        Ok(())
    }
}

/// Check that a `LeafNode` satisfies all `RequiredCapabilities` (RFC 9420 §11.1),
/// non-default GroupContext extensions, and draft-11 §5 `RequiredComponent` requirements.
pub fn check_leaf_supports_context(gc_exts: &[Extension], leaf: &LeafNode) -> Result<()> {
    ContextRequirements::parse(gc_exts)?.check_leaf(leaf)
}

/// Draft-11 §5.3: `GroupContextExtensions` MUST preserve `AppDataDictionary` presence and exact bytes.
pub fn validate_gce_preserves_dictionary(before: &[Extension], after: &[Extension]) -> Result<()> {
    validate_extensions(after, ExtensionSite::GroupContext)?;
    let b = find_extension(before, Extension::APP_DATA_DICTIONARY);
    let a = find_extension(after, Extension::APP_DATA_DICTIONARY);
    if b != a {
        return Err(Error::GroupContextExtensionsModifiedDictionary);
    }
    Ok(())
}

/// Optional application-defined processor for draft-11 §§4.7–4.8 `AppDataUpdate`
/// component transitions. Given `(component_id, current_value, ordered_ops)`, returns
/// `Ok(Some(new_bytes))` to set/update the dictionary entry or `Ok(None)` to remove it.
pub type AppComponentProcessor<'a> =
    dyn Fn(u16, Option<&[u8]>, &[&AppDataUpdateOp]) -> Result<Option<Vec<u8>>> + 'a;

/// Apply ordered `AppDataUpdate` proposals to a `GroupContext`'s extension list.
pub fn apply_app_data_updates(
    gc_exts: &[Extension],
    updates: &[(u16, AppDataUpdateOp)],
) -> Result<Vec<Extension>> {
    apply_app_data_updates_with_processor(gc_exts, updates, None)
}

/// Apply ordered `AppDataUpdate` proposals to a `GroupContext`'s extension list using an
/// optional application-defined `AppComponentProcessor` callback (draft-11 §§4.7–4.8).
pub fn apply_app_data_updates_with_processor(
    gc_exts: &[Extension],
    updates: &[(u16, AppDataUpdateOp)],
    processor: Option<&AppComponentProcessor<'_>>,
) -> Result<Vec<Extension>> {
    if updates.is_empty() {
        return Ok(gc_exts.to_vec());
    }
    let mut dict: BTreeMap<u16, Vec<u8>> =
        match find_extension(gc_exts, Extension::APP_DATA_DICTIONARY) {
            Some(bytes) => decode_dictionary(bytes, ExtensionSite::GroupContext)?
                .into_iter()
                .map(|c| (c.component_id, c.data))
                .collect(),
            None => BTreeMap::new(),
        };

    // Group updates by component_id in O(U log U), preserving Commit first-appearance order
    // across components and exact Commit order within each component.
    let mut id_to_slot: BTreeMap<u16, usize> = BTreeMap::new();
    let mut grouped: Vec<(u16, Vec<&AppDataUpdateOp>)> = Vec::new();
    for (cid, op) in updates {
        reject_zero_or_component_grease(*cid)?;
        if let Some(&slot) = id_to_slot.get(cid) {
            grouped[slot].1.push(op);
        } else {
            id_to_slot.insert(*cid, grouped.len());
            grouped.push((*cid, vec![op]));
        }
    }

    // Validate mandatory §4.7 remove conflict/presence rules and exact projected final cardinality
    // upfront so valid 256-entry swaps succeed regardless of component ID order while oversized
    // distinct-ID batches fail immediately before running callbacks or payload validation.
    let mut will_remove = 0usize;
    let mut will_insert = 0usize;
    for (cid, ops) in &grouped {
        let has_remove = ops.iter().any(|op| matches!(op, AppDataUpdateOp::Remove));
        if has_remove {
            if ops.len() != 1 {
                return Err(Error::ConflictingProposals);
            }
            if !dict.contains_key(cid) {
                return Err(Error::InvalidProposal);
            }
            will_remove += 1;
        } else if !dict.contains_key(cid) {
            will_insert += 1;
        }
    }
    if dict.len() - will_remove + will_insert > MAX_EXTENSIONS {
        return Err(Error::LimitExceeded);
    }

    for (cid, ops) in grouped {
        let has_remove = ops.iter().any(|op| matches!(op, AppDataUpdateOp::Remove));

        // Built-in components 1..=5 always use standard draft-11 semantics; application
        // components (> 5) may delegate to the caller's AppComponentProcessor if supplied.
        let next_val = if cid > COMP_APP_ACK
            && let Some(proc_fn) = processor
        {
            let cur_val = dict.get(&cid).map(Vec::as_slice);
            let res = proc_fn(cid, cur_val, &ops)?;
            if res.is_some() == has_remove {
                return Err(Error::InvalidProposal);
            }
            if let Some(ref data) = res {
                validate_component_payload(cid, data, ExtensionSite::GroupContext)?;
            }
            res
        } else if has_remove {
            None
        } else {
            let mut final_data: Option<&Vec<u8>> = None;
            for op in ops {
                if let AppDataUpdateOp::Update(data) = op {
                    validate_component_payload(cid, data, ExtensionSite::GroupContext)?;
                    final_data = Some(data);
                }
            }
            final_data.cloned()
        };

        match next_val {
            Some(data) => {
                dict.insert(cid, data);
            }
            None => {
                dict.remove(&cid);
            }
        }
    }

    let entries: Vec<ComponentData> = dict
        .into_iter()
        .map(|(component_id, data)| ComponentData { component_id, data })
        .collect();
    let encoded_dict = encode_dictionary(&entries)?;
    // Re-validate final dictionary invariants (e.g., all non-1/2 entries declared in component 1)
    let _ = decode_dictionary(&encoded_dict, ExtensionSite::GroupContext)?;

    let mut out = gc_exts.to_vec();
    if let Some(ext) = out
        .iter_mut()
        .find(|e| e.extension_type == Extension::APP_DATA_DICTIONARY)
    {
        ext.extension_data = encoded_dict;
    } else {
        out.push(Extension {
            extension_type: Extension::APP_DATA_DICTIONARY,
            extension_data: encoded_dict,
        });
    }
    validate_extensions(&out, ExtensionSite::GroupContext)?;
    Ok(out)
}
