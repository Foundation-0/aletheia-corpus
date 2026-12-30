# PR Receipt: Exact Equiangular Lines, SIC, MUB and Spherical t-Designs

## Live PR

- **URL:** https://github.com/Foundation-0/quotient-lp-bounds/pull/42
- **Commit SHA:** `ca919539b6b64be67f12a0cc6e10c4bbca5404c8`
- **Branch:** `feat/equiangular-sic-mub-spherical-tdesigns`
- **State:** OPEN
- **Base:** `main`

## Lean Build and Kernel Check

- **Toolchain:** Lean 4.37.1 (`leanprover/lean4:v4.37.1`)
- **`lake build`:** RC=0 (run under `host_resource_guard.py --pool lean --min-mem-gib 10`)
- **`lake env leanchecker --fresh EquiangularFrames`:** RC=0
- **Theorem count:** 39
- **Audit:** 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`
- **Imports:** `import Init` only
- **Fixes applied (no theorem statements weakened):**
  - Line 243: `simpa only [if_pos rfl, hnorm j hj]` replaced with `simp [hnorm j hj]` (deprecated `if_pos` did not reduce the `if` under `simpa only`)
  - Line 344: `simp [b, Int.neg_mul]` replaced with explicit `hb : b n = -z` rewrite + `grind` (`ring` tactic unavailable under `import Init`)
  - Line 253: `Int.ofNat_zero_le` replaced with `Int.natCast_nonneg` (deprecated)

## R4 Replay

- **Command:** `CUDA_VISIBLE_DEVICES="" python3 -I -B run_r4_all.py`
- **Result:** RC=0
- **Modes:** `-I -B`, `-I -O -B`, `-I -B -W error` all produce byte-identical output
- **Rejections:** 1297 per mode, 3891 total across three modes
- **Bare asserts:** 0 (AST audit passed on all 5 Python files)
- **Inexact numeric literals:** 0

## SHA256SUMS

- **Files covered:** 52 tracked files
- **`sha256sum -c SHA256SUMS`:** RC=0 (all OK)

## apros Gate

- **Command:** `verify_apros_gate.py --dupes --strict`
- **Files checked:** `README.md`, `REPORT.md`, `designs_notes.md`, `lines_notes.md`, `mub_notes.md`, `sic_notes.md`, `R4.txt`, PR body (local and live)
- **Result:** 0 failures on all files (both local and live PR body)
- **Scrubbed:** 4 em dashes (U+2014) in notes files, 2 duplicate URLs (A7), `DOOR63_` prefix from report filename (renamed to `REPORT.md`), `uncompiled_source` Lean status updated to verified

## Hygiene

- **Secrets:** 0
- **`__pycache__`:** 0
- **`.pyc`:** 0
- **`.zip`:** 0 (ExactFrames.zip excluded)
- **`.log`:** 0 (astra_ultra_door63.log excluded)
- **`.lake/` build artifacts:** not committed (study-level `.gitignore`)
- **Internal IDs, `/home/` paths, vendor names, `@`-mentions:** 0 in all committed files

## Cleanup

- **Staging directory `$HOME/.cache/pr_stage/quotient-lp-door63/`:** deleted and confirmed gone
