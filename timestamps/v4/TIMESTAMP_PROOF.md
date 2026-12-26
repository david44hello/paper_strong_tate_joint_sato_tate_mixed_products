# Cryptographic Timestamp Proof — paper_strong_tate_joint_sato_tate_mixed_products (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_strong_tate_joint_sato_tate_mixed_products (v4)`
- **Proof Package Generated:** `2026-12-26 03:50:30 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `beba0e0659d2a81df7a90494507eb98d724909275ba2cc5180fcfc51f85eba54`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 03:50:24 UTC** (signed by DigiCert, serial `0xFE435F47A9C323FE16FF7C0DAB8A5205`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 03:50 UTC** (3 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `strong_tate_joint_sato_tate_mixed_products_v4.pdf` | 606,711 | `64eee9a826ed1b039d7ab16acbf9f7f19461ac444e009f0327a4d3ae05bfcb8f` |
| `strong_tate_joint_sato_tate_mixed_products_v4.tex` | 92,529 | `2d5e426fd803ce9d511e54ef9118005b63f32f7417781391ff539f8962ec2ffa` |
| `strong_tate_joint_sato_tate_mixed_products_v4_source.zip` | 141,578 | `26809d5abe2fa643e00c072a5db594a89e71da9c26786565dd010eb8a29fbeba` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `beba0e0659d2a81df7a90494507eb98d724909275ba2cc5180fcfc51f85eba54`) at **`2026-12-26 03:50:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `strong_tate_joint_sato_tate_mixed_products_v4.pdf.tsr` certifies `strong_tate_joint_sato_tate_mixed_products_v4.pdf` (SHA-256 `64eee9a826ed1b039d7ab16acbf9f7f19461ac444e009f0327a4d3ae05bfcb8f`) at **`2026-12-26 03:50:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `beba0e0659d2a81df7a90494507eb98d724909275ba2cc5180fcfc51f85eba54`) — **Pending Bitcoin confirmation — submitted 2026-12-26 03:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `strong_tate_joint_sato_tate_mixed_products_v4.pdf.ots` certifies `strong_tate_joint_sato_tate_mixed_products_v4.pdf` (SHA-256 `64eee9a826ed1b039d7ab16acbf9f7f19461ac444e009f0327a4d3ae05bfcb8f`) — **Pending Bitcoin confirmation — submitted 2026-12-26 03:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25646158
- **GitHub:** https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25646158`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_strong_tate_joint_sato_tate_mixed_products (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `strong_tate_joint_sato_tate_mixed_products_v4.pdf` and `strong_tate_joint_sato_tate_mixed_products_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
