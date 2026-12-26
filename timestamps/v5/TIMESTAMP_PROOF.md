# Cryptographic Timestamp Proof — paper_strong_tate_joint_sato_tate_mixed_products (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_strong_tate_joint_sato_tate_mixed_products (v5)`
- **Proof Package Generated:** `2026-12-26 23:30:23 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `d860da65c838550342321a09cb0357828619722dd63869ec442976780e30d137`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 23:30:21 UTC** (signed by DigiCert, serial `0xC3C2704D1FD56A23A59CCC02FD406F08`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 23:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `strong_tate_joint_sato_tate_mixed_products_v5.pdf` | 608,355 | `c4379f5e9d29bdadd5c08bec348fc6e2d9c0ec8484f5140be1b2ab90c64cd61d` |
| `strong_tate_joint_sato_tate_mixed_products_v5.tex` | 92,889 | `fe686d72dcedc2b8cfaa286d816507a7481c75e907175bf9c4d4a1c62f5df1ac` |
| `strong_tate_joint_sato_tate_mixed_products_v5_source.zip` | 141,628 | `1aeb7f6685603361cf90abae88d2f2e0c61e4d729b1a3df75b4f9c7794826b7b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `d860da65c838550342321a09cb0357828619722dd63869ec442976780e30d137`) at **`2026-12-26 23:30:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `strong_tate_joint_sato_tate_mixed_products_v5.pdf.tsr` certifies `strong_tate_joint_sato_tate_mixed_products_v5.pdf` (SHA-256 `c4379f5e9d29bdadd5c08bec348fc6e2d9c0ec8484f5140be1b2ab90c64cd61d`) at **`2026-12-26 23:30:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `d860da65c838550342321a09cb0357828619722dd63869ec442976780e30d137`) — **Pending Bitcoin confirmation — submitted 2026-12-26 23:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `strong_tate_joint_sato_tate_mixed_products_v5.pdf.ots` certifies `strong_tate_joint_sato_tate_mixed_products_v5.pdf` (SHA-256 `c4379f5e9d29bdadd5c08bec348fc6e2d9c0ec8484f5140be1b2ab90c64cd61d`) — **Pending Bitcoin confirmation — submitted 2026-12-26 23:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25670468
- **GitHub:** https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25670468`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/tree/v5`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_strong_tate_joint_sato_tate_mixed_products (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `strong_tate_joint_sato_tate_mixed_products_v5.pdf` and `strong_tate_joint_sato_tate_mixed_products_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
