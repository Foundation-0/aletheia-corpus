# Finish & Verify P1-1 + All 4 P2 Fixes on `flag_algebras_g3_diamond_stability/`

Note: An earlier run edited and resealed `flag_algebras_g3_diamond_stability/` (at 10:23) right before being interrupted before finishing the 3-mode verification, read-only test, and receipt.

## Inputs (Read First!)
1. Audit verdict (`VERDICT: PASS_WITH_FIXES | P0:0 | P1:1 | P2:4`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS102_FLAG_G3_DIAMOND_R1_VERDICT.md`
2. Target bundle directory (9 files):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/flag_algebras_g3_diamond_stability/`
3. External writing gate (if any `.md` edits are needed):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Instructions
1. Inspect the current 9 files in `flag_algebras_g3_diamond_stability/` against EVERY finding (`P1-1` and `P2-1..P2-4`) in `AUDIT_OPUS102_FLAG_G3_DIAMOND_R1_VERDICT.md`.
   - If ANY part of `P1-1` or `P2-1..P2-4` is incomplete or missing, finish fixing it cleanly and run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --write`.
   - If ALL 5 findings (`P1-1` and `P2-1..P2-4`) are ALREADY cleanly fixed and `sha256sum -c SHA256SUMS.txt` passes `8/8` OK, do NOT re-run `--write` unnecessarily.
2. Run ALL mandatory final checks inside `flag_algebras_g3_diamond_stability/` (cleaning any stale `/dev/shm/flag_m*` or `/dev/shm/flag_ro_test` first):
   - `sha256sum -c SHA256SUMS.txt` -> MUST be `8/8` OK.
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check > /dev/shm/flag_m1.out 2> /dev/shm/flag_m1.err`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check > /dev/shm/flag_m2.out 2> /dev/shm/flag_m2.err`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check > /dev/shm/flag_m3.out 2> /dev/shm/flag_m3.err`
   - Verify ALL 3 modes exit `0`, produce BYTE-IDENTICAL stdout SHA-256, EMPTY stderr, and leave `sha256sum -c SHA256SUMS.txt` `8/8` OK! Remove `/dev/shm/flag_m*.{out,err}`.
   - Test read-only execution (`rm -rf /dev/shm/flag_ro_test`, `cp -a . /dev/shm/flag_ro_test`, `chmod 0444 /dev/shm/flag_ro_test/*`, `chmod 0555 /dev/shm/flag_ro_test`, run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B /dev/shm/flag_ro_test/verify_bundle.py --check`, verify exit `0` + identical stdout digest + empty stderr, then `chmod -R u+w /dev/shm/flag_ro_test && rm -rf /dev/shm/flag_ro_test`).
   - Verify `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> MUST pass `0` failures, `0` warnings!
   - Confirm zero `/home/` paths and zero internal tracking IDs across all 9 files.
3. Write a concise `<= 20`-line receipt listing confirmed fixes for `P1-1` and `P2-1..P2-4`, 3-mode stdout SHA-256, `8/8` SHA-256, RO check PASS, `apros 0/0`, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FLASH_FIX_FLAG_G3_DIAMOND_RECEIPT.md`
