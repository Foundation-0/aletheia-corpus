# Ship Receipt: Dynamic Electrocatalysis Power-Bound Study

- **PR URL:** https://github.com/[REDACTED_SECRET:private_org_ref]/pull/45
- **Branch:** `study/dynamic-electrocatalysis-power-bound`
- **Commit SHA:** `b28b38f23abdc4ef099295b2b1211767c99d2738`
- **Base:** `main`
- **File count:** 17 files in `studies/dynamic-electrocatalysis-power-bound/`

## Test parity (3-flag)

| Flag combo | Exit | JSON identical |
|---|---|---|
| `python3 -I -B run_all.py` | 0 | yes |
| `python3 -I -O -B run_all.py` | 0 | yes |
| `python3 -I -B -W error run_all.py` | 0 | yes |

## sha256sum -c

`sha256sum -c SHA256SUMS` exits 0. All 16 entries OK. No stray compiled artifacts.

## Apros gate

- All 4 markdown files (README, FINDINGS, AUDIT_FINDINGS, THEOREM_AND_LEAN_BLUEPRINT): 0 failures, 0 warnings
- PR body (local): 0 failures, 0 warnings
- Live PR body read-back: 0 failures, 0 warnings
- Automated posting line: exactly 1 occurrence

## Forbidden content audit

Zero `/home/` paths, zero internal IDs (V9, Track S*, EXP-Q*, KG-*, SOP-*, CS-*, LPI-*, AUDIT-*, #45xx), zero model/vendor/CLI names, zero em-dashes (U+2014), zero en-dashes, zero spaced double hyphens.

## CI checks

| Check | Status |
|---|---|
| hunt-verify / verify | pass (10s) |
