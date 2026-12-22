# Strong Tate Conjecture Proven for All Products of High-Picard-Rank K3 Surfaces and Their Cousins

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** v3
**Permanent record:** https://mathpreprints.org/JJRDE.TCCAC
**Zenodo DOI (v3):** https://doi.org/10.5281/zenodo.25530089
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25464831
**Hexagon preprint:** https://hexagonmath.org/2612.05380
**Timestamp proofs:** https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/tree/main/timestamps

[Read the v3 paper](paper/strong_tate_joint_sato_tate_mixed_products_v3.pdf) · [v3 LaTeX source](paper/strong_tate_joint_sato_tate_mixed_products_v3.tex)

## Abstract

We prove the strong Tate conjecture in every codimension for arbitrary products and powers of K3 surfaces over the rationals of geometric Picard number at least eighteen and cubic fourfolds over the rationals of transcendental rank at most four. The result holds over every number field, including for forms of these varieties. We also allow hyperkähler varieties of K3 Hilbert scheme type over the rationals of transcendental rank at most four, and abelian varieties geometrically isogenous to products of elliptic curves, CM abelian varieties and varieties with full self-adjoint real multiplication over totally real or CM fields. We prove joint Sato–Tate equidistribution with error $`O(\sqrt{x} \log x)`$ for each fixed character and finite Galois condition. For every pure tensor subquotient the normalized incomplete L-function divided by its invariant zeta factors is holomorphic and nonvanishing on $`\Re s > 1/2`$. We remove the earlier bound of two independent simple factors and restrictions on finite actions by lifting the projective actions over their stabilizer fields and retaining the multiplicity spaces in the comparison at primes.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/tree/v3/lean (checked with `lake comparator` using `nanoda` 0.4.32). Of 67 checked statements, 56 are auxiliary statements proved without assuming `CitedAndRealizationInputs`, subject to their stated premises (53 supporting results across Sections 2–7, one local Proposition 4.2 specialization-comparison and descent implication, and two consistency/non-vacuity witnesses), and 11 (Theorems 1.1–1.3, Lemma 2.1, Theorem 3.1 and its marked-family verification step, Propositions 4.1–4.2, Lemma 5.1, Proposition 5.2, and Lemma 6.1) are conditional deductions proved from cited results, standard facts, geometric and arithmetic realization assumptions, and parts of this paper's own arguments across Sections 2–7 (including splitting-field, marking, crossing, and analytic-transfer steps, geometric witness, retraction, and cycle comparisons, semisimplicity, lifting, and multiplicity arguments, prime-orbit, volume, and invariant comparisons, Euler identification, and compact realization) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The arithmetic and geometric realizations of the main results are not formalized in Lean.

## License

- **Manuscript and LaTeX source (`paper/`):** All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0 (see `LICENSE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 22:12:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980988** (`2026-12-20 23:05:57 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (35 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 09:27:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981049** (`2026-12-21 09:44:32 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 15:33:03 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981189** (`2026-12-22 15:48:42 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
