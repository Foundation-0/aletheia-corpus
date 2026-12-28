# NANO SHIP RECEIPT — GPU_STRIKE4 PR103 (delivered as PR #70)

**Date:** 2026-12-27
**Status:** SHIPPED_100PCT_GREEN

## PR

- **URL:** https://github.com/Moissanite-Labs/kernels/pull/70
- **Number:** 70 (OPEN, draft). NOTE: the request referenced PR #103, but GitHub
  assigned number 70 because the repo PR counter was at 69. No PR #103 exists;
  all references to "PR103" in this workflow denote this PR #70.
- **Branch:** `feat/dory2-4b-spheremap-v4-lut4-and-loop-clockgate` off `origin/main`
- **Path:** `experiments/dory2_4b_spheremap_v4_lut4_and_loop_clockgate/`
- **Commit SHA:** `553e3851b133c19643264542965de66fbdc8c3b4`
- **Author & committer:** shahid arifuddin <shahid@askaconsult.com>, zero Co-Authored-By

## Audit fixes applied (from AUDIT_FLASH_GPU_STRIKE4_VERDICT.md)

1. `src/launch.py:34` — `ALETHEIA_RESOURCE_GUARD_ACTIVE` replaced with neutral
   `RESOURCE_GUARD_ACTIVE`; guard check now tolerates direct runs (unset).
2. `stage.sh` — hardcoded `$HOME/.gemini/.../aletheia-research/...` guard path
   removed; optional generic `RESOURCE_GUARD_SCRIPT` env var fallback (unset =
   run Python directly). Also genericized `$HOME/.venvs/aletheia-gpu` python
   path to `${PYTHON:-python3}` (same fix in `reproduce.sh`).
3. `README.md` — added `| Adaptive loops | Ineligible | - |` row to the decode
   table; Reproduction section documents `PYTHON` and `RESOURCE_GUARD_SCRIPT`.
   apros gate: 0 failures, 0 warnings.
4. `src/project.cu` — explicit `static_cast<unsigned int>` for grid dims
   (`groups4`, `groups8`, validated n/4 <= 32768, n/8 <= 16384) and explicit
   `sz(...)` casts on `threadIdx` arithmetic. `ordered.cpp` uses only `size_t`
   arithmetic, no grid dims; unchanged. nvcc (`-Wall -Wextra -Werror`) and
   g++ (`-fsyntax-only -Wall -Wextra -Werror`) both compile clean.
5. `SHA256SUMS` recomputed after all fixes: **121 files, 121 OK, 0 failed
   (100%)**, verified with `sha256sum -c` both in `deliverable/` and in the
   repo copy.
6. Cleanliness sweep: ZERO `.safetensors`/`.bin`/`.pt`/`.pth`/`.ckpt`/`.gguf`,
   ZERO `.o`/`.so`/ELF, ZERO `__pycache__/`, ZERO bare `assert`s (AST scan),
   ZERO internal IDs (`GPU_STRIKE*`, `LPI-*`, `SOP-*`, `Track S*`, `AUDIT-*`,
   `EXP-Q*`, `CS-*`, `#45xx`), ZERO `/home/` host paths, ZERO agent/vendor
   names. WEIGHTS=0 confirmed.

## apros gate

- Staged PR body `/tmp/pr103_body.md`: **0 failures, 0 warnings** (`--dupes --strict`)
  before creation.
- Live read-back via `gh pr view 70 --json body`: **0 failures, 0 warnings**;
  body identical to staged file except a trailing newline added by GitHub.
- Zero em dashes, zero internal IDs/host paths/agent names, ends with
  `> Automated posting by agentic team with human oversight.`, includes the
  HF model link https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4.

## CI + CodeQL check conclusions (all 25 check runs, commit 553e385)

| Check | Conclusion |
| --- | --- |
| CodeQL/Analyze (actions) | success |
| CodeQL/Analyze (python) | success |
| CodeQL (aggregate) | success |
| CI/cpu-build-and-hygiene | success |
| verify-exact16-freivalds-secded (3.11/3.12/3.13) | success x3 |
| verify-had16-avx512-rht (3.11/3.12/3.13) | success x3 |
| verify-holosphere-receipts-and-abi (3.11/3.12/3.13) | success x3 |
| verify-monarch2-fwht-head (3.11/3.12/3.13) | success x3 |
| verify-sm120-nvfp4-fwht-sass (3.11/3.12/3.13) | success x3 |
| verify-smem-canary-folded-fwht (3.11/3.12/3.13) | success x3 |
| verify-v720-packet-lut (3.11/3.12/3.13) | success x3 |

`gh pr checks 70 --watch`: "All checks were successful — 0 cancelled, 0 failing,
25 successful, 0 skipped, 0 pending."

## Cleanup

- `/tmp/ship_kernels_pr103` deleted
- `/tmp/pr103_body.md`, `/tmp/pr103_live.md`, `/tmp/pr103_checks_watch.log` deleted
- Background watcher processes stopped

## Final status

**SHIPPED_100PCT_GREEN** — draft PR #70 open on `Moissanite-Labs/kernels`,
all fixes applied, SHA256SUMS 121/121 OK, apros gate 0/0 staged and live,
all 25 CI + CodeQL checks green on the first push.
