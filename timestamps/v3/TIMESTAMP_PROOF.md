# Cryptographic Timestamp Proof — paper_strong_tate_joint_sato_tate_mixed_products (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_strong_tate_joint_sato_tate_mixed_products (v3)`
- **Proof Package Generated:** `2026-12-22 15:33:09 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `493682a3a3b4d64d00052e93123e80798c88cf834899f23eb2a82ecdace07fe7`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 15:33:03 UTC** (signed by DigiCert, serial `0x746EEC8E4158BF5656C7127DE85BB380`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 15:33 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `strong_tate_joint_sato_tate_mixed_products_v3.pdf` | 461,024 | `f6c396c1e445cd827666357c684e9b6d63f6e4e35b70a2708aa869109d5e1d43` |
| `strong_tate_joint_sato_tate_mixed_products_v3.tex` | 67,809 | `29e7846d59a0331dc34b01c42daabbc53db21478a57ea55c61561f9e7d2603bb` |
| `strong_tate_joint_sato_tate_mixed_products_v3_source.zip` | 24,462 | `cd20cf8456107f85ead5f8d548fd3eabc95c860c3fc40439f8a313a358c8a9b5` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `493682a3a3b4d64d00052e93123e80798c88cf834899f23eb2a82ecdace07fe7`) at **`2026-12-22 15:33:03 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `strong_tate_joint_sato_tate_mixed_products_v3.pdf.tsr` certifies `strong_tate_joint_sato_tate_mixed_products_v3.pdf` (SHA-256 `f6c396c1e445cd827666357c684e9b6d63f6e4e35b70a2708aa869109d5e1d43`) at **`2026-12-22 15:33:03 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `493682a3a3b4d64d00052e93123e80798c88cf834899f23eb2a82ecdace07fe7`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:33 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `strong_tate_joint_sato_tate_mixed_products_v3.pdf.ots` certifies `strong_tate_joint_sato_tate_mixed_products_v3.pdf` (SHA-256 `f6c396c1e445cd827666357c684e9b6d63f6e4e35b70a2708aa869109d5e1d43`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:33 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25530089
- **GitHub:** https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25530089`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_strong_tate_joint_sato_tate_mixed_products (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `strong_tate_joint_sato_tate_mixed_products_v3.pdf` and `strong_tate_joint_sato_tate_mixed_products_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
