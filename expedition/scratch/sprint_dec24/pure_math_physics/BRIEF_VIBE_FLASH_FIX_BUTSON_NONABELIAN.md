# Close All 12 P2 Audit Findings and Reseal `butson_nonabelian_group_cores_bh15_bh17`

## Authoritative Inputs (Read In Full First!)
1. Independent audit report (`VERDICT: PASS_WITH_FIXES | P0: 0 | P1: 0 | P2: 12` — zero mathematical or P1 errors!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS114_BUTSON_NONABELIAN_R1_VERDICT.md`
2. Target bundle directory (exact 9 files):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/butson_nonabelian_group_cores_bh15_bh17/`
3. Mandatory external writing skill (READ BEFORE editing `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`

## Mission
Read `AUDIT_OPUS114_BUTSON_NONABELIAN_R1_VERDICT.md` in full and close EVERY SINGLE P2 finding (`P2-1` through `P2-12`) cleanly and thoroughly while preserving the exact verified mathematics, 100% exact `int`/`Fraction` arithmetic, fast runtime (`< 30s` per replay), and zero regressions!

## Strict Hygiene & Reseal Gates (ALL Mandatory!)
1. Keep EXACTLY the 9 public files (`README.md`, `MANUSCRIPT.md`, `verify_butson_nonabelian.py`, `independent_oracle.py`, `mutate_butson_nonabelian.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).
2. `PYTHONDONTWRITEBYTECODE=1` everywhere; verify `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
3. Zero `/home/` paths, zero internal IDs, zero repo/org names, zero model/vendor/CLI names in ANY of the 9 files.
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md` and on `MANUSCRIPT.md` — BOTH must pass `0` failures and `0` warnings!
5. Reseal `BUNDLE_RECEIPT.json` and `SHA256SUMS.txt` (LF-only, `8/8` non-manifest files), then run ALL 3 modes AFTER final reseal:
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B verify_bundle.py --root . --check`
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -O -B verify_bundle.py --root . --check`
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B -W error verify_bundle.py --root . --check`
   All 3 must exit `0`, empty stderr, byte-identical stdout!
6. Test a fresh `0444/0555` RO copy in `/dev/shm/ro_test_butson_nonabelian_r1` matching exact stdout SHA-256 and empty stderr, then clean up (`chmod -R u+w /dev/shm/ro_test_butson_nonabelian_r1 && rm -rf /dev/shm/ro_test_butson_nonabelian_r1`).
7. Write a concise `<= 22`-line fix receipt summarizing every closed P2, exact counts, 3-mode stdout SHA-256, RO copy parity, `8/8` SHA, `apros 0/0`, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FIX_BUTSON_NONABELIAN_R1_RECEIPT.md`
