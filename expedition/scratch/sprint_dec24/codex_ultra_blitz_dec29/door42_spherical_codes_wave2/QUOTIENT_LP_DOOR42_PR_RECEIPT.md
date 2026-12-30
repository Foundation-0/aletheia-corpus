# PR Receipt: Exact-Rational Spherical Codes Wave 2

## PR Details

- **URL:** https://github.com/Foundation-0/quotient-lp-bounds/pull/34
- **Branch:** `feat/spherical-codes-dims-13-20-25-32`
- **Commit SHA:** `388c8f14ddb379614aedc76c4efb9f390e5e4701`
- **Base:** `main`
- **State:** OPEN
- **Staged directory:** `studies/spherical-codes-dims-13-20-25-32/`

## Staged Tree

- **File count:** 330 files
- **Total size:** 43 MB
- **Files > 10 MB:** 0
- **Files > 5 MB:** 0
- **ELF binaries:** 0
- **.zip archives:** 0
- **__pycache__:** 0

## Verification Results

### R4 3/3 Byte-Identical PASS

| Mode | Exit | SHA-256 of stdout |
|---|---|---|
| `python3 -I -B` | 0 | `d4605930238c7f37dc36c115aa6370124bddc908901e6f1242010a1c2154f1d6` |
| `python3 -I -O -B` | 0 | `d4605930238c7f37dc36c115aa6370124bddc908901e6f1242010a1c2154f1d6` |
| `python3 -I -B -W error` | 0 | `d4605930238c7f37dc36c115aa6370124bddc908901e6f1242010a1c2154f1d6` |

All three modes produce byte-identical stdout.

### Counts Verified

- **Certificates:** 280
- **Exact unit vectors:** 44,410
- **Exact pairs verified:** 3,714,523
- **Algebraic:** 8
- **Refinements:** 272
- **Explicit:** 265
- **Inherited:** 15
- **Adversarial mutations rejected:** 18/18

### SHA256SUMS

- `sha256sum -c SHA256SUMS` exits 0
- `sha256sum -c codes/SHA256SUMS` exits 0
- `sha256sum -c DATA_SHA256SUMS` exits 0

### audit_release.py

- All 280 slacks exceed 24 / 2^53
- Least slack floor: 4,383,828 units of 10^-21
- Exit 0, PASS

## Hygiene

### apros Gate (0/0)

| File | Failures | Warnings |
|---|---|---|
| `README.md` | 0 | 0 |
| `REPORT.md` | 0 | 0 |
| PR body (local) | 0 | 0 |
| PR body (live, re-fetched) | 0 | 0 |

### Hygiene Grep (0 hits)

- Internal IDs (door42, door33, LPI-, SOP-, CS-, KG-, Track S, EXP-Q, sprint_dec, codex_ultra_blitz, astra, ultra, codex, vibe, blitz, gemini, claude, opus): **0 hits**
- Host paths (/home/, /Users/): **0 hits**
- Em dashes (U+2014): **0 hits**
- .zip files: **0**
- ELF binaries: **0**
- __pycache__ directories: **0**

## Exclusions

- `prior_art/` (103 MB of raw downloaded snapshots) — excluded; verifier rewritten to be self-contained
- `review_integer_directions.zip` (12 MB) — excluded; verifier rewritten to not require it
- `astra_ultra_door42.log` — excluded
- `vibe_quotient_lp_door42_pr.log` — excluded
- `search/out/` (24 MB of intermediate CSVs) — excluded; only clean .py/.c/.md/.sh sources kept
- `search/from179/` — excluded
- `search/*.log`, `search/*.keys` — excluded
- `__pycache__`, compiled binaries — excluded

## Renames

- `verify_door42_spherical_codes.py` → `verify_spherical_codes.py`
- `DOOR42_SPHERICAL_CODES_WAVE2_REPORT.md` → `REPORT.md`

## Cleanup

- Staging directory `$HOME/.cache/pr_stage/quotient-lp-door42/` removed after PR verified live.
- Confirmed: directory no longer exists.
