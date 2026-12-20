# Cryptographic Timestamp Proof — paper_strong_tate_joint_sato_tate_mixed_products (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_strong_tate_joint_sato_tate_mixed_products (v1)`
- **Proof Package Generated:** `2026-12-20 22:12:09 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `048407b081a7464be64519adaa032a0ae9567496b1aff04fa4c2ab841723ea5c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 22:12:07 UTC** (signed by DigiCert, serial `0x02177A1F8ECECD946DF5BBBE4D0A7E11`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 22:12 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `strong_tate_joint_sato_tate_mixed_products_v1.pdf` | 457,502 | `591ba44de6914f805512bca7e66ef6cf86c7a74a9f78a60542adf92e33b4085a` |
| `strong_tate_joint_sato_tate_mixed_products.tex` | 65,580 | `901f71639c35d09255e3e4145629df5c1a3514a7dbd3985b741b3a77c74e8ef2` |
| `strong_tate_joint_sato_tate_mixed_products_v1_source.zip` | 23,590 | `6b495316c3cd2b82a6d811153319afc7cae290241870ddce0ec464c3c292383b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `048407b081a7464be64519adaa032a0ae9567496b1aff04fa4c2ab841723ea5c`) at **`2026-12-20 22:12:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `strong_tate_joint_sato_tate_mixed_products_v1.pdf.tsr` certifies `strong_tate_joint_sato_tate_mixed_products_v1.pdf` (SHA-256 `591ba44de6914f805512bca7e66ef6cf86c7a74a9f78a60542adf92e33b4085a`) at **`2026-12-20 22:12:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `048407b081a7464be64519adaa032a0ae9567496b1aff04fa4c2ab841723ea5c`) — **Pending Bitcoin confirmation — submitted 2026-12-20 22:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `strong_tate_joint_sato_tate_mixed_products_v1.pdf.ots` certifies `strong_tate_joint_sato_tate_mixed_products_v1.pdf` (SHA-256 `591ba44de6914f805512bca7e66ef6cf86c7a74a9f78a60542adf92e33b4085a`) — **Pending Bitcoin confirmation — submitted 2026-12-20 22:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25464832
- **GitHub:** https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25464832`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/tree/v1`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_strong_tate_joint_sato_tate_mixed_products (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `strong_tate_joint_sato_tate_mixed_products_v1.pdf` and `strong_tate_joint_sato_tate_mixed_products_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
