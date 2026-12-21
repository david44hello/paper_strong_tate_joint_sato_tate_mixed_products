# Comparator Verification

This directory contains the frozen challenge interface and configuration for verifying that the Lean 4 solution in `../lean/` proves the exact locked statements of all 67 declarations using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Files

- `Challenge.lean` — Frozen statements of all 67 declarations with open `sorry` proof bodies (checksum recorded in `../lean/FROZEN_STATEMENTS_SHA256SUMS`).
- `comparator.json` — Comparator manifest naming all 67 theorems in `theorem_names`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `definition_names: []`, and `enable_nanoda: true`.
- `lakefile.toml` — Lake workspace configuration exposing both `Challenge` and `MixedSatoTate`.

## Running Comparator

In a clean working directory containing `lean-toolchain`, `lake-manifest.json`, `MixedSatoTate.lean`, and `MixedSatoTate/` copied from `../lean/` alongside `lakefile.toml`, `Challenge.lean`, and `comparator.json` from this directory:

```bash
lake comparator
lake comparator --paranoid
```

Both commands should report:

```text
Your solution is okay!
```

To run against standalone `nanoda 0.4.32` instead of the bundled `nanoda`, create a temporary copy of `comparator.json` with `"enable_nanoda": false` and `"external_kernels": {"nanoda": ["/path/to/nanoda_bin"]}` and pass `--config <copy>`:

```bash
lake comparator --config <copy>
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
