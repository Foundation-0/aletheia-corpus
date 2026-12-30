# PR Receipt: Spherical Code Improvements (Dims 21-24)

## PR

- URL: https://github.com/Foundation-0/quotient-lp-bounds/pull/32
- Branch: `feat/spherical-codes-dim21-24-exact-improvements`
- Commit: `edd891f98a455b34f8f81c8c06e529023b4ad6ec`
- State: OPEN

## Contents

- Study directory: `studies/spherical-codes-dim21-24/`
- File count: 190 files
- Total size: 34 MB
- 97 certificate JSONs in `codes/` (19 MB, largest file 311 KB)
- 75 seed CSVs in `prior_art/seeds/` (8.5 MB)
- Pinned table snapshots: `cohn.html` (4.7 MB), `cohn.txt` (1.5 MB)

## Verification (R4 3/3)

All three interpreter modes exited zero with byte-identical stdout
(SHA-256 `e407b8a99c50a770a7171a8932cfbba27beb125402226a7d9cf524d01f961a2a`):

```
python3 -I -B verify_spherical_codes.py       # exit 0
python3 -I -O -B verify_spherical_codes.py    # exit 0
python3 -I -B -W error verify_spherical_codes.py  # exit 0
```

- `sha256sum -c SHA256SUMS`: OK (188 entries)
- `sha256sum -c codes/SHA256SUMS`: OK (98 entries)
- Zero bare `assert` statements in the verifier
- Zero floating-point usage in the verifier

## Results

- Verified improvements: **80** distinct sizes
  - Dimension 21: 1
  - Dimension 22: 11 (including 79-point Witt lift: 0.083333333334 -> 0.083333333327)
  - Dimension 23: 62 (including 100-point Higman-Sims lift and 188-point refinement: 0.161890033775 -> 0.161886833776)
  - Dimension 24: 6
- Exact rational inner-product pairs verified: **2,824,408**
- Certificate files: 97 (80 improvements + 17 controls)
- Corruption rejections: 20/20

## Hygiene

- Grep for `/home/|Door 33|door33|LPI-|SOP-|CS-|CLOUD-|EXP-Q|Track S|KG-` on authored files
  (`.py`, `.md`, `.csv`, `.tsv`, `.txt`, `SHA256SUMS`): **0 hits**
- 31 hits in pinned `prior_art/cohn.html` are false positives from `HUT-TCS-A32`
  (a Helsinki University research report number in the spherical-codes.org
  attribution text). This file is SHA-256 pinned and must remain byte-for-byte intact.
- No `__pycache__/`, no `door33_study.tar.gz`, no `review_integer_directions.zip`,
  no `astra_ultra_door33.log` committed

## External Writing Gate (apros)

- `README.md`: **0 errors, 0 warnings** (`--dupes --strict`)
- PR body (live, fetched back from GitHub): **0 errors, 0 warnings** (`--dupes --strict`)
- Commit message: no em dashes, no internal IDs, no vendor names

## Cleanup

- Temporary clone removed from `[REDACTED_SECRET:unix_home_path]/quotient_lp_spherical_pr`
  (originally targeted `/tmp/quotient_lp_spherical_pr` but tmpfs hit a per-user
  quota block; moved to `/home` which had sufficient space)
- Temporary PR description files removed from `/tmp`

## Notes

- The verifier was renamed from `verify_door33_spherical_codes.py` to
  `verify_spherical_codes.py` with the docstring cleaned and the
  `review_integer_directions.zip` check removed (that archive is not committed).
- Source receipts referencing internal search processes were not copied;
  fresh receipts were generated from verification runs inside the clone.
- `build_codes.py` references `design_search/` and `search/out/` directories
  that are not committed. It is included for reference; the verifier does not
  depend on it.
