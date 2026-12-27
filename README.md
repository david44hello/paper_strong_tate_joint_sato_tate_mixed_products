# Strong Tate Conjecture Proven for All Products of High-Picard-Rank K3 Surfaces and Their Cousins

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/JJRDE.TCCAC  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25670468  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25464831  
**Hexagon Math:** https://hexagonmath.org/2612.05380

## Abstract

We prove the strong Tate conjecture in every codimension over every number field D for arbitrary finite products of forms of ℚ-model projective K3^[n]-type hyperkähler varieties (n ≥ 1) and of ℚ-model smooth cubic fourfolds, of transcendental rank at most four in degrees two and four respectively (including forms of ℚ-model K3 surfaces of geometric Picard number at least 18). These combine with abelian varieties geometrically isogenous to products of elliptic curves, CM abelian varieties, and abelian varieties over totally real or CM fields with full self-adjoint real multiplication rational over those fields. Outside a sufficiently large finite set S of places, we prove joint Sato–Tate equidistribution relative to π_D^S(x) with error O(√x log(2x)) for every finite-dimensional continuous character of the full joint compact group and finite Galois condition, and show that each pure tensor subquotient's normalized incomplete L-function divided by its incomplete invariant Dedekind zeta factors extends holomorphically without zeros to Re s > 1/2, removing earlier two-factor and finite-action limits for these products.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/tree/main/lean

## Contents

- `paper/strong_tate_joint_sato_tate_mixed_products_v5.pdf`: the paper (v5, 20 pages).
- `paper/strong_tate_joint_sato_tate_mixed_products_v5.tex`: its LaTeX source.
- `paper/fig1_mixed_scope.pdf, paper/fig2_lfunction_halfplane.pdf`: the figures.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 22:12:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980988** (`2026-12-20 23:05:57 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/blob/main/timestamps/v2/SHA256SUMS.txt) (35 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 09:27:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981049** (`2026-12-21 09:44:32 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 15:33:03 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981189** (`2026-12-22 15:48:42 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 03:50:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981638** (`2026-12-26 04:22:39 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 23:30:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981756** (`2026-12-26 23:49:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
