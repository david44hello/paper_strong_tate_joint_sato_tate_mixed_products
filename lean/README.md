<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Partial formalization.** All eleven conditional deductions, including Theorems 1.1–1.3, take `CitedAndRealizationInputs` as a hypothesis. It includes steps of this paper’s own proof in Sections 2–7, such as constructing the common compact group for the marked family and matching the traces and determinants of the return matrices to the normalized Frobenius data.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The kernel accepted the proofs under their stated hypotheses. | passed |
| nanoda | An independent proof checker agreed with Lean. | passed |
| Comparator | The proofs match the 67 selected Lean statements. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_strong_tate_joint_sato_tate_mixed_products/
<!-- LIVE-LINKS-END -->

# Strong Tate Conjecture Proven for All Products of High-Picard-Rank K3 Surfaces and Their Cousins (Lean 4)

Theorem numbers as in version 2 of the paper.

The paper's link is on the [front page of this repository](..).

## Results and Scope

This Lean 4 (`v4.35.0`) library formally verifies **67 locked declarations** across the paper:

- **56 `PROVED` declarations** (pure Mathlib, without the `CitedAndRealizationInputs` argument, including general implications with explicit local hypotheses): 53 algebraic, analytic, representation-theoretic, and monodromy helpers; the abstract Proposition 4.2 specialization-comparison and descent implication (`MixedSatoTate.prop_4_2_specialization_comparison`) from explicit local premises; and 2 non-vacuity/joint-consistency witnesses (`MixedSatoTate.non_vacuity_joint_consistency` and `MixedSatoTate.non_vacuity_mixed_models`).
- **11 `PROVED GIVEN` declarations** (conditional deductions parameterized by `CitedAndRealizationInputs U`): all 10 numbered results of the paper (`lem_2_1`, `thm_3_1`, `prop_4_1`, `prop_4_2`, `lem_5_1`, `prop_5_2`, `lem_6_1`, `thm_1_2`, `thm_1_3`, `thm_1_1`) plus the standalone Theorem 3.1 marked-family verification step (`thm_3_1_marked_family_conditions`).

The 67 proofs use no custom axioms or open proof terms. The eleven deductions still require the hypotheses above. See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the complete architecture, explicit external/realization input boundaries, and checker details, and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) / [`AUDIT.md`](AUDIT.md) for the declaration-by-declaration map and kernel axiom audit.

## How to Verify

Install `elan` (which picks up `leanprover/lean4:v4.35.0` from `lean-toolchain`) and run from the `lean/` directory:

```bash
bash scripts/check.sh
```

Expected final line:

```text
PASS Build, source scan and mapped declaration audit.
```

To print the exact types and kernel axiom dependencies of the 10 numbered results directly:

```bash
lake env lean PrintAxioms.lean
```

For independent statement-vs-solution kernel comparison against the frozen challenge, see [`../comparator/README.md`](../comparator/README.md). Readers running the full all-module export and concurrent replay suite should budget at least ~10 GiB RAM (the batched replay suite peaked at ~9.2 GiB aggregate, and export peaked at ~4.1 GB child RSS).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
