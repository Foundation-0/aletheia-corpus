# Fix P1-1 + All 4 P2 Findings from Blinded Audit on `physics0_bell_di_operator_sos_curve/`

## Inputs (Read In Full Before Editing)
1. Audit verdict (`VERDICT: PASS_WITH_FIXES | P0:0 | P1:1 | P2:4`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS104_BELL_DI_SOS_R1_VERDICT.md`
2. Target bundle directory (9 files):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/physics0_bell_di_operator_sos_curve/`
3. External writing gate (MANDATORY before editing `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Instructions
1. Address EVERY single finding (`P1-1`, `P2-1`, `P2-2`, `P2-3`, `P2-4`) in `AUDIT_OPUS104_BELL_DI_SOS_R1_VERDICT.md` cleanly and thoroughly, without introducing any regression, float/inexact arithmetic, internal tracking prefixes/IDs, em/en dashes (`—`/`–`), spaced `--`, or host paths (`/home/`):
   - **`P1-1`:** Harden the AST exactness scanner cleanly (allowlist exact imports/calls or strictly block `eval`, `exec`, `compile`, `getattr`, `setattr`, `__import__`, `importlib`, `builtins`, `vars`, `globals`, `locals`, `float`, `complex`, `Float` literals, `decimal`, `numpy`, `scipy`, `sympy`, `statistics`, aliased/attribute `math.*` outside exact integer ops `isqrt`/`gcd`/`lcm`/`comb`/`perm`/`factorial`, `__float__`, `//` vs `/` carefully so exact `Fraction` works cleanly) AND add live AST negative controls proving blocked patterns fail!
   - **`P2-1`:** Make `crash_as_kill` genuinely computed from crash-control outcomes (NOT a hardcoded constant `0`) in both `mutate_bell_sos.py` and `verify_bundle.py`.
   - **`P2-2`:** Fix the `TMPDIR` (and `TEMP`/`TMP`) guard in BOTH `mutate_bell_sos.py` and `verify_bundle.py` so it NEVER writes a probe file inside `--root` even briefly; validate via pure path containment checks on unresolved + resolved paths BEFORE creating any temp dir.
   - **`P2-3`:** Add negative controls for the live checks and ALL filesystem guards (symlinked `--root`, symlinked parent directory component across all 4 entrypoints via `os.lstat` walk, symlinked bundle file, `TMPDIR`-inside-root, CRLF manifest, AST violations) cleanly without writing into `--root`.
   - **`P2-4`:** Add honest, grounded attributions for known prior constructions in the body text of `MANUSCRIPT.md` (and `README.md` if needed) in Raz's voice (`apros`), with zero em/en dashes, zero spaced `--`, and zero internal IDs.
2. Keep the 9 clean public filenames intact (`README.md`, `MANUSCRIPT.md`, `verify_bell_sos.py`, `independent_oracle.py`, `mutate_bell_sos.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).
3. Re-seal and run ALL mandatory verification checks inside `physics0_bell_di_operator_sos_curve/`:
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --write`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check > /dev/shm/bell_m1.out 2> /dev/shm/bell_m1.err`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check > /dev/shm/bell_m2.out 2> /dev/shm/bell_m2.err`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check > /dev/shm/bell_m3.out 2> /dev/shm/bell_m3.err`
   - Confirm ALL 3 modes exit `0`, have BYTE-IDENTICAL stdout SHA-256, EMPTY stderr, and leave `sha256sum -c SHA256SUMS.txt` `8/8` OK! Remove `/dev/shm/bell_m*.{out,err}`.
   - Test read-only execution (`cp -a` to `/dev/shm/bell_ro_test`, `chmod 0444` files, `chmod 0555` dir, run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B /dev/shm/bell_ro_test/verify_bundle.py --check`, verify exit `0` + same stdout digest + empty stderr, then `chmod -R u+w` and `rm -rf /dev/shm/bell_ro_test`).
   - Verify `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> MUST pass `0` failures, `0` warnings!
   - Confirm zero `/home/` paths and zero internal tracking IDs across all 9 files.
4. Write a concise `<= 20`-line receipt listing exact fixes for `P1-1` and `P2-1..P2-4`, mutant/tamper/crash/guard counts, 3-mode stdout SHA-256, `8/8` SHA-256, RO check PASS, `apros 0/0`, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FLASH_FIX_BELL_DI_SOS_RECEIPT.md`
