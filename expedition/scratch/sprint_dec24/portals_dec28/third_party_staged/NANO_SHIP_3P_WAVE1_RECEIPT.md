# NANO Ship 3P Wave 1 Receipt (`LPI-416`, 2026-12-28)

All 4 PI-approved 3rd-party contributions posted from audited `apros 0/0`-verified
staged texts. Git author `shahid arifuddin <shahid@askaconsult.com>`, zero
`Co-Authored-By` trailers. Status: ALL 4 LIVE.

## Live URLs

1. PR `heht24-cyber/fmm-oblique-records`#1 — OPEN
   https://github.com/heht24-cyber/fmm-oblique-records/pull/1
   Head: `cdd2b39a41561503a2c460d25b6c4b3c7d7ac0e0` (branch `fix/sparse-reader-validation`)
   Tests: `test_load_scheme.py` 3/3 PASS under `-I -B`, `-I -O -B`, `-I -B -W error`
   (`PYTHONDONTWRITEBYTECODE=1`); zero untracked cache files.

2. PR `dronperminov/fastmatrixmultiplication`#46 — OPEN
   https://github.com/dronperminov/FastMatrixMultiplication/pull/46
   Head: `2e961ce7a67ebc715577df7e2b336e5d3e502e90` (branch `fix/rational-mod2-parity`)
   Tests: `tests/test_mod_two.py` 3/3 PASS under all 3 Python modes; zero untracked cache files.

3. Issue `Cyphrme/factoring-trust`#2 — OPEN
   https://github.com/Cyphrme/factoring-trust/issues/2
   Verified 0 prior matching issues before posting.

4. Comment on `jschmied/slrn`#135 — LIVE
   https://github.com/jschmied/slrn/issues/135#issuecomment-8159347372
   Verified 0 prior comments before posting; comment ID `8159347372`.

## Verification status

- Patches applied with `git apply` (clean), tests re-run live in this session: all PASS.
- Ledger updated: `cartography/UPSTREAM_PR_QUEUE.md` section E (supersedes section D staged rows).
- Workdir `/tmp/ship_3p_wave1` deleted after shipping.
- Note: `/tmp` has a per-user quota; workdir was symlinked to `[REDACTED_SECRET:unix_home_path]/ship_3p_wave1`
  (both removed at cleanup). Tests ran on a local venv Python 3.14 with numpy 2.5.5
  (system Python has no numpy and no passwordless sudo).
