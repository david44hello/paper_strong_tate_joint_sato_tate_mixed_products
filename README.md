# Strong Tate Conjecture Proven for All Products of High-Picard-Rank K3 Surfaces and Their Cousins

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 21, 2026 — Zenodo draft reserved 2026-12-21, 09:10 UTC; adds Lean 4 formalization, mathematics unchanged since `v1`; first version December 20, 2026)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25480923](https://doi.org/10.5281/zenodo.25480923) · [Latest version (Zenodo): 10.5281/zenodo.25464831](https://doi.org/10.5281/zenodo.25464831)  
**GitHub release tag:** [`v2`](https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/tree/v2) · **Cryptographic timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/tree/main/timestamps)

[Read the `v2` paper](strong_tate_joint_sato_tate_mixed_products_v2.pdf) · [`v2` LaTeX source](strong_tate_joint_sato_tate_mixed_products_v2.tex)

## Abstract

We prove the strong Tate conjecture in every codimension for arbitrary products and powers of K3 surfaces over the rationals of geometric Picard number at least eighteen and cubic fourfolds over the rationals of transcendental rank at most four. The result holds over every number field, including for forms of these varieties. We also allow hyperkähler varieties of K3 Hilbert scheme type over the rationals of transcendental rank at most four, and abelian varieties geometrically isogenous to products of elliptic curves, CM abelian varieties and varieties with full self-adjoint real multiplication over totally real or CM fields. We prove joint Sato–Tate equidistribution with error O(\sqrt{x} \log x) for each fixed character and finite Galois condition. For every pure tensor subquotient the normalized incomplete L-function divided by its invariant zeta factors is holomorphic and nonvanishing on \Re s > 1/2. We remove the earlier bound of two independent simple factors and restrictions on finite actions by lifting the projective actions over their stabilizer fields and retaining the multiplicity spaces in the comparison at primes. These results are verified in Lean.

## Lean 4 Verification Scope

These results are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) given the stated hypotheses, checked with `lake comparator` using `nanoda 0.4.32` ([`lean/`](https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/tree/v2/lean), `67` compared statements):
- **56 of 67** checked statements are proved unconditionally (without the external realization input bundle: 53 supporting pure-Mathlib results across Sections 2–7 on endomorphism/Rosati algebra, arrow-path sign cancellation, unitary induction, Abel summation and Dirichlet-logarithm convergence, rank ≤ 4 quadratic embeddings, Hodge splitting, Künneth invariants, Galois descent, subdirect diagonal blocks, cocycle lifting, Schur twists, cycle traces, Goursat and special-unitary product surjectivity, and conditional Haar limits, 1 local Proposition 4.2 specialization-comparison and descent implication from explicit local premises, and 2 consistency/non-vacuity witnesses, including an interface-consistency witness with trivial compact group).
- **11 of 67** checked statements (Theorems 1.1–1.3, Lemma 2.1, Theorem 3.1 and its marked-family verification step, Propositions 4.1–4.2, Lemma 5.1, Proposition 5.2, and Lemma 6.1) are proved from explicit external and arithmetic-geometric realization hypotheses (geometric models and arithmetic realizations, potential abelian splittings, auxiliary marked-family surjection and pushed-forward laws in Theorem 3.1, spreading and connected comparison in Proposition 4.2, cited algebraic/analytic estimates, and compact representation inputs) passed as theorem inputs rather than custom Lean axioms.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem cross-references.

## Contents

- `strong_tate_joint_sato_tate_mixed_products_v2.pdf` — Preprint PDF (`v2`, 15 pages; MD5 `958335637c1de5decd9b157ba7514e7e`)
- `strong_tate_joint_sato_tate_mixed_products_v2.tex` — Complete standalone LaTeX source (`v2`; MD5 `c6f094b61bb138d5f9954091f8a57a79`)
- `lean/` — Lean 4 (`v4.35.0`) formalization (`67` compared statements: `56` without external realization inputs + `11` from explicit theorem inputs)
- `comparator/` — Sandboxed `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and guide (`nanoda 0.4.32`)
- `SHA256SUMS` — SHA-256 checksums for the `v2` release files (excluding `timestamps/`)

## License

- Manuscript (`strong_tate_joint_sato_tate_mixed_products_v2.pdf`, `strong_tate_joint_sato_tate_mixed_products_v2.tex`, and earlier `v1` manuscript files): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 22:12:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980988** (`2026-12-20 23:05:57 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (35 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 09:27:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981049** (`2026-12-21 09:44:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
