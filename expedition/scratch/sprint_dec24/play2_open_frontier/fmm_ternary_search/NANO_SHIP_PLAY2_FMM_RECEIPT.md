# Nano Ship Receipt — PLAY2 FMM Exact Integrality Rigidity Study

Date: 2026-12-28. Synchronous bash only (no self.wait).

## PR
- URL: https://github.com/Foundation-0/math0/pull/438
- Branch: `feat/fmm-integrality-rigidity` (off fresh `origin/main`)
- Head commit: `d1d6bd64f8968aeddaed01e0352ede7327fe4c3c`
- Author: shahid arifuddin <shahid@askaconsult.com>, zero Co-Authored-By trailers
- Target path in math0: `studies/fmm-integrality-rigidity/` (86 files incl. SHA256SUMS)
- Plus: `.github/workflows/fmm-integrality-rigidity-ci.yml`, one index bullet in top-level `README.md`

## Gate 2 R1 remediation (source deliverable and staged copy identical)
- `results/prose.log` regenerated via `verify_apros_gate.py --dupes --strict README.md RESULTS.md`:
  `PASS README.md`, `PASS RESULTS.md`, `0 failure(s), 0 warning(s)`; the leaking
  `PASS ../ASTRA_PLAY2_FMM_REPORT.md` line is gone.
- `SHA256SUMS` regenerated over all 85 non-manifest files (LC_ALL=C sorted);
  `sha256sum -c SHA256SUMS` → **85/85 OK** (re-verified after test runs).
- Gate 2 sweep over the whole package (`/home/`, `shahid`, `hf_`, `ghp_`, `sk-`, `AIza`,
  em dash, `Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `GPU_STRIKE`, `LPI-`,
  `PLAY1/2/3`, `ASTRA`, `#45`, `sprint_dec24`, `expedition`, `open_frontier`, `../`): **0 hits**.
- Tests in all 3 R4 modes with `PYTHONDONTWRITEBYTECODE=1` (`-I -B`, `-I -O -B`, `-I -B -W error`):
  9 tests OK each; 0 `__pycache__`/`.pyc` left behind.

## PR body apros gate
- `verify_apros_gate.py --dupes --strict` on the PR body temp file: **PASS, 0 failures, 0 warnings**
  (zero em dashes, zero internal IDs, honest scope on the 58 upstream oblique records).

## CI + CodeQL (all green on PR #438)
- `CodeQL` — success; `Analyze (python)` — success; `Analyze (actions)` — success
- `Verify manifest, hygiene, exact checks and the 3-mode test suite` (FMM CI) — success (1m59s)

## Cleanup
- `/tmp/ship_math0_fmm_rigidity/` and temp files removed after green checks.
