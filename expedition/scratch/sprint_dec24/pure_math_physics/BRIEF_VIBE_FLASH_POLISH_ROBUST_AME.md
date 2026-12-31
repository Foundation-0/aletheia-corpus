# Polish All 4 P2 Findings from Blinded Audit on `qec_terwilliger_robust_ame_purity_gaps/`

## Inputs (Read In Full Before Editing)
1. Audit verdict (`VERDICT: PASS_WITH_FIXES | P0:0 | P1:0 | P2:4`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS100_ROBUST_AME_R1_VERDICT.md`
2. Target bundle directory (9 files):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/qec_terwilliger_robust_ame_purity_gaps/`
3. External writing gate (MANDATORY for `.md` edits):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Instructions
1. Address EVERY single one of the 4 P2 findings in `AUDIT_OPUS100_ROBUST_AME_R1_VERDICT.md` cleanly and accurately, without introducing any regression, float/inexact arithmetic, internal tracking prefixes/IDs, em/en dashes, spaced `--`, or host paths (`/home/`).
2. Keep the 9 clean public filenames intact (`README.md`, `MANUSCRIPT.md`, `verify_robust_ame.py`, `independent_oracle.py`, `mutate_robust_ame.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).
3. Re-seal and run ALL mandatory verification checks inside `qec_terwilliger_robust_ame_purity_gaps/`:
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --write`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check > /dev/shm/ame_m1.out 2> /dev/shm/ame_m1.err`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check > /dev/shm/ame_m2.out 2> /dev/shm/ame_m2.err`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check > /dev/shm/ame_m3.out 2> /dev/shm/ame_m3.err`
   - Verify ALL 3 modes exit `0`, have IDENTICAL stdout SHA-256, EMPTY stderr, and leave bundle files unchanged (`sha256sum -c SHA256SUMS.txt` `8/8` OK)! Remove `/dev/shm/ame_m*.{out,err}` afterwards.
   - Verify read-only copy (`cp -a` to `/dev/shm/ame_ro_test`, `chmod 0444` files, `chmod 0555` dir, run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B /dev/shm/ame_ro_test/verify_bundle.py --check`, then `chmod -R u+w` and `rm -rf /dev/shm/ame_ro_test`).
   - Verify `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> MUST pass `0` failures, `0` warnings!
   - Confirm zero `/home/` paths and zero internal tracking IDs across all 9 files.
4. Write a concise `<= 18`-line receipt listing each of the 4 P2 fixes applied, 3-mode stdout SHA-256, `8/8` SHA-256, RO check PASS, `apros 0/0`, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FLASH_POLISH_ROBUST_AME_RECEIPT.md`
