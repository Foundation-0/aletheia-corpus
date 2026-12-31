# Finish Resealing & Verifying P1-1 + P2-1..P2-8 on `quotient_lp_spherical_tightenings/`

Note: An earlier run edited the 6 source/doc files in `quotient_lp_spherical_tightenings/` to address `AUDIT_OPUS101_QUOTIENT_LP_SPHERICAL_R1_VERDICT.md`, then timed out before running `verify_bundle.py --write`, 3-mode verification, RO test, and writing the receipt.

## Inputs (Read First!)
1. Audit verdict (`VERDICT: PASS_WITH_FIXES | P0:0 | P1:1 | P2:8`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS101_QUOTIENT_LP_SPHERICAL_R1_VERDICT.md`
2. Target bundle directory (9 files):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/quotient_lp_spherical_tightenings/`
3. External writing gate (if any `.md` edits are needed):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Instructions
1. Inspect the 6 modified files in `quotient_lp_spherical_tightenings/` against EVERY finding (`P1-1` and `P2-1` through `P2-8`) in `AUDIT_OPUS101_QUOTIENT_LP_SPHERICAL_R1_VERDICT.md`. Finish any remaining edits cleanly (zero floats, zero internal tracking IDs, zero `/home/` paths, zero em/en dashes or spaced `--`).
   - Specifically verify `P1-1` walks and `os.lstat`s EVERY path component of the unresolved absolute path in ALL 4 entrypoints AND has a live symlinked-parent-component negative control!
2. Keep ONLY the 9 clean public filenames (`README.md`, `MANUSCRIPT.md`, `verify_spherical_tightenings.py`, `independent_oracle.py`, `mutate_spherical_tightenings.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).
3. Re-seal and run ALL mandatory checks inside `quotient_lp_spherical_tightenings/`:
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --write`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check > /dev/shm/qlp_m1.out 2> /dev/shm/qlp_m1.err`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check > /dev/shm/qlp_m2.out 2> /dev/shm/qlp_m2.err`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check > /dev/shm/qlp_m3.out 2> /dev/shm/qlp_m3.err`
   - Confirm ALL 3 modes exit `0`, produce BYTE-IDENTICAL stdout SHA-256, EMPTY stderr, and leave `sha256sum -c SHA256SUMS.txt` `8/8` OK! Remove `/dev/shm/qlp_m*.{out,err}`.
   - Test read-only execution (`rm -rf /dev/shm/qlp_ro_test`, `cp -a . /dev/shm/qlp_ro_test`, `chmod 0444 /dev/shm/qlp_ro_test/*`, `chmod 0555 /dev/shm/qlp_ro_test`, run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B /dev/shm/qlp_ro_test/verify_bundle.py --check`, confirm exit `0` + identical stdout digest + empty stderr, then `chmod -R u+w /dev/shm/qlp_ro_test && rm -rf /dev/shm/qlp_ro_test`).
   - Verify `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> MUST pass `0` failures, `0` warnings!
   - Confirm zero `/home/` paths and zero internal tracking IDs across all 9 files.
4. Write a concise `<= 20`-line receipt listing exact fixes for `P1-1` and `P2-1..P2-8`, mutant/tamper/crash/guard counts, 3-mode stdout SHA-256, `8/8` SHA-256, RO check PASS, `apros 0/0`, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FLASH_FIX_QUOTIENT_LP_SPHERICAL_RECEIPT.md`
