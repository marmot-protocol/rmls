# Security Policy

## Supported Versions

Security fixes are maintained on the `main` branch and the latest `0.1.x` release line.

| Version | Supported |
| --- | --- |
| `main` / `0.1.x` | Yes |

## Reporting a Vulnerability

**Please do not report security vulnerabilities in public GitHub issues.**

Report suspected cryptographic, protocol, memory-safety, or denial-of-service vulnerabilities privately using one of the following channels:

1. **GitHub Private Vulnerability Reporting** (preferred): submit a private advisory via the repository's [Security Advisories](https://github.com/marmot-protocol/rmls/security/advisories/new) page.
2. **Maintainer contact:** if GitHub private vulnerability reporting is unavailable, contact the Marmot Protocol maintainers via the [marmot-protocol organization](https://github.com/marmot-protocol) so a private disclosure channel can be established.

Please include:
- Affected commit SHA or release version and ciphersuite (`0x0001`, `0x0003`, `0x0010`, `0x0020`)
- Backend (`RustCryptoProvider` and/or `--features libcrux-pq`)
- A minimal reproduction or proof-of-concept test case, plus expected vs. actual behavior

Maintainers aim to acknowledge private reports within 72 hours and coordinate a fix and disclosure timeline with the reporter before public release.

## Scope Notes

- `rmls` is a Sans-I/O library; `Group::snapshot*` and `StagedCommit::export` return MAC-authenticated plaintext `SecretBytes` that hosts MUST encrypt at rest (see `README.md`).
- Security reports covering protocol conformance (RFC 9420, `draft-ietf-mls-extensions-11`, `draft-ietf-mls-pq-ciphersuites-08`), cryptographic implementation, secret zeroization, panics on untrusted wire/snapshot bytes, or formal model soundness are all in scope.
