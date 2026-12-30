# QLP PR Shipped Receipt

- **PR URL:** https://github.com/Foundation-0/quotient-lp-bounds/pull/31
- **PR number:** 31
- **Branch:** `feat/complementary-cap-presolver-and-cut-certs`
- **Commit SHA:** `76243ac26a09ca48a62c75fc2b93074dfbed1298`
- **PR state:** OPEN (CI checks in progress at time of receipt)

## Verification

- **check.sh R4 3/3 byte-identical stdout SHA-256:** `3469bad21850e20850afc64f51712f4329c2710994ce105e7e1fd38d20d2d8a6`
  (identical across `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`)
- **CERTIFICATES.json SHA-256:** `38b928cfa924d3d7b65ebfbd3c213e2785f6806c194ee62f21bb48157e173aa8`
- **Existing repo test suite:** 39/39 PASS (0 regressions)
- **Results:** 27/27 simplex agreement, 4/4 native agreement, 9/9 projected optima in CUT, 15.78x best speedup, 0/3 tight blocks on bundled benchmarks, 0.06x blind overhead

## Apros gate (`verify_apros_gate.py --dupes --strict`)

- **README.md:** `summary: 0 failure(s), 0 warning(s)` (exit 0)
- **PR body (`/tmp/qlp_pr_body.md`):** `summary: 0 failure(s), 0 warning(s)` (exit 0)

## Hygiene grep (all staged files)

- Internal IDs (`Door`, `door11`, `LPI-`, `SOP-`, `CS-`, `EXP-Q`, `KG-`, `AUDIT-`, `Track S`): **0 matches**
- `/home/` paths: **0 matches**
- Em dashes (U+2014): **0 matches**
- `__pycache__` / `*.pyc` committed: **0** (`.gitignore` present)

## Cleanup

- Temporary worktree at `scratch/wt_qlp_complementary_cap` removed cleanly (exit 0, directory confirmed gone).

# VERDICT: QLP_PR_SHIPPED
