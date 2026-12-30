# MATH0 PR Receipt — divisor-kannan-rational-absint

## Live PR

- **URL:** https://github.com/Foundation-0/math0/pull/470
- **Commit SHA:** `9663374767b86b9d0feb6b8d28908c88392c49c9`
- **Branch:** `feat/divisor-sharpness-scaled-kannan-rational-absint`
- **State:** OPEN
- **Title:** Add divisor sharpness, scaled circuit counting, and rational abstract-interpretation kernel
- **Path:** `studies/divisor-kannan-rational-absint/`

## Lean Build & Kernel Check

- `lake build` RC=0 (Lean 4.37.1, zero warnings after fixes)
- `leanchecker --fresh RationalAbsIntSoundness` RC=0
- **Theorem count:** 53 (42 public + 11 private)
- **Audit:** 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`
- **Imports:** `Init` only
- **Fixes applied:** `if_pos`/`if_neg` deprecated names updated to `ite_eq_left`/`ite_eq_right`; one unused binder prefixed with `_`. No theorem statement changed.
- Both commands run under `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900`

## R4 Replay & SHA256SUMS

- `CUDA_VISIBLE_DEVICES="" python3 -I -B run_r4_all.py` RC=0
- All 9 child runs pass (3 verifiers x 3 modes: `-I -B`, `-I -O -B`, `-I -B -W error`)
- Byte-identical stdout across all three modes for each verifier
- 0 bare `assert` statements, 0 float/complex literals in Python sources
- Harness rejected 7 mutations
- `sha256sum -c SHA256SUMS` RC=0 over 18 tracked files (every file except the manifest itself)

## apros Gate

- `verify_apros_gate.py --dupes --strict` on all 6 markdown files: **0 failures** (41 A8 paragraph-length warnings only, which are always warnings)
- `verify_apros_gate.py --dupes --strict` on PR title and PR body: **0 failures** (2 A8 warnings)
- JSON receipt files excluded from prose gate (data files, not prose); one duplicate-URL flag in `receipts/biorxiv.json` is structurally required (JATS redirect destination equals XML source URL)

## Hygiene

- 0 secrets, 0 `__pycache__`, 0 `.pyc`, 0 `.log` files committed
- 0 third-party PDFs committed (entire `sources/` directory excluded)
- 0 internal IDs (`Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`) in committed files
- 0 `/home/<user>` paths in committed files
- 0 em dashes (U+2014) in committed markdown files
- 0 @-mentions in committed prose
- Namespace renamed from `Door64` to `RationalAbsInt` in Lean source
- `verify_biorxiv_audit.py` adjusted: `check_local()` no longer references `sources/` (returns 0, receipt is self-contained)

## Files Committed (19)

```
studies/divisor-kannan-rational-absint/
├── .gitignore
├── ABSINT_PROOFS.md
├── DIVISOR_PROOFS.md
├── R4.txt
├── README.md
├── REPORT.md
├── RationalAbsIntSoundness.lean
├── SCALED_AUDIT.md
├── SHA256SUMS
├── TOC_BOUNDS.md
├── lake-manifest.json
├── lakefile.toml
├── lean-toolchain
├── receipts/
│   ├── biorxiv.json
│   └── math.json
├── run_r4_all.py
├── tensor_continuum_absint.py
├── verify_biorxiv_audit.py
└── verify_divisor_kannan_exact.py
```

## Files Excluded

- `astra_ultra_door64.log` (workspace log, explicitly excluded)
- `sources/` entirely (third-party PDFs: `toc.pdf`, `scaled-kannan.pdf`; cloned repos: `blood/`, `open-math-results/`; large JSON: `blood-open*.json`; curl metadata)
- `DOOR64_TANGENTIAL_PORTALS_REPORT.md` (internal report with IDs; replaced by clean `REPORT.md`)
- `BLOOD_AUDIT.md` and blood receipts (third-party code audit, not essential to mathematical results)
- `vibe_math0_door64_pr.log`
- `R4.txt`, `SHA256SUMS`, `receipts/runner-parity.txt` from source (regenerated in staging)

## Cleanup

- Staging directory `$HOME/.cache/pr_stage/math0-door64/` deleted after live PR verification
