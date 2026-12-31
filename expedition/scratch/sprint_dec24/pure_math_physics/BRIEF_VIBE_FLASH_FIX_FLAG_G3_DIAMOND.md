# Fix P1-1 + All 4 P2 Findings from Blinded Audit on `flag_algebras_g3_diamond_stability/`

## Inputs (Read In Full Before Editing)
1. Audit verdict (`VERDICT: PASS_WITH_FIXES | P0:0 | P1:1 | P2:4`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS102_FLAG_G3_DIAMOND_R1_VERDICT.md`
2. Target bundle directory (9 files):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/flag_algebras_g3_diamond_stability/`
3. External writing gate (MANDATORY for `.md` edits):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Instructions
1. Address EVERY single finding (`P1-1` and `P2-1` through `P2-4`) listed in `AUDIT_OPUS102_FLAG_G3_DIAMOND_R1_VERDICT.md` cleanly and thoroughly, without introducing any regression, float/inexact arithmetic, internal tracking prefixes/IDs, em/en dashes, spaced `--`, or host paths (`/home/`).
   - Specifically harden `P1-1`: upgrade the AST exactness scanner in `mutate_flag_diamond.py` to block `eval`, `exec`, `compile`, `getattr`, `setattr`, `delattr`, `__import__`, `globals`, `locals`, `vars`, `__builtins__`, aliased/attribute `math.*` outside an explicit exact-integer whitelist (`gcd`, `isqrt`, `comb`, `perm`, `factorial`, `lcm`, `prod`), `json.loads` float parsing (or disallow `parse_float` bypasses and enforce strict exact-int JSON loading), and add live scanner self-test controls covering EVERY added rule!
2. Keep the 9 clean public filenames intact (`README.md`, `MANUSCRIPT.md`, `verify_flag_diamond.py`, `independent_oracle.py`, `mutate_flag_diamond.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).
3. Re-seal and run ALL mandatory verification checks inside `flag_algebras_g3_diamond_stability/`:
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --write`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check > /dev/shm/fg3_m1.out 2> /dev/shm/fg3_m1.err`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check > /dev/shm/fg3_m2.out 2> /dev/shm/fg3_m2.err`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check > /dev/shm/fg3_m3.out 2> /dev/shm/fg3_m3.err`
   - Verify ALL 3 modes exit `0`, have IDENTICAL stdout SHA-256, EMPTY stderr, and leave bundle files unchanged (`sha256sum -c SHA256SUMS.txt` `8/8` OK)! Remove `/dev/shm/fg3_m*.{out,err}` afterwards.
   - Verify read-only copy (`cp -a` to `/dev/shm/fg3_ro_test`, `chmod 0444` files, `chmod 0555` dir, run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B /dev/shm/fg3_ro_test/verify_bundle.py --check`, then `chmod -R u+w` and `rm -rf /dev/shm/fg3_ro_test`).
   - Verify `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> MUST pass `0` failures, `0` warnings!
   - Confirm zero `/home/` paths and zero internal tracking IDs across all 9 files.
4. Write a concise `<= 18`-line receipt listing the fix for `P1-1` and each of `P2-1..P2-4`, 3-mode stdout SHA-256, `8/8` SHA-256, RO check PASS, `apros 0/0`, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FLASH_FIX_FLAG_G3_DIAMOND_RECEIPT.md`
