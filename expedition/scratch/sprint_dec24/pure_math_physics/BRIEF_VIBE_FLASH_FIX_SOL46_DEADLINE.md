# Surgical Deadline Hardening & Reseal of `fmm_mod4_witt_carry_and_ternary_l3_threshold/`

## Root Cause Found in Independent Spot-Check
Under multi-worker CPU load, `verify_bundle.py --root . --check` tripped `OVERALL_SECONDS = 178` / `MATH_SECONDS = 160` (`<run_path>.Deadline: supervisor interrupted`) during the 56 paired mutant subprocesses (~165s wall time under load).

## Exact Surgical Fix
1. In `verify_bundle.py` (around lines 33–34), raise `OVERALL_SECONDS = 600` and `MATH_SECONDS = 480` (keeping `MATH_SECONDS < OVERALL_SECONDS` strictly, and preserving ALL `pthread_sigmask`, `SIGTERM`-grace -> `SIGKILL` `os.killpg`, live timeout control, static checks, and exact arithmetic unchanged!). Also check if `README.md` or `MANUSCRIPT.md` hardcodes `178` or `160` seconds and update any exact literal reference cleanly while keeping `apros` `0 failures, 0 warnings`.
2. Re-seal: `TMPDIR=/dev/shm PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --root . --seal`
3. Verify:
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` (`0 failures, 0 warnings`)
   - `sha256sum -c SHA256SUMS.txt` (`8/8 OK`)
   - 3-mode `--check` parity (`-I -B`, `-I -O -B`, `-I -B -W error`): exit 0, `0 B` stderr, byte-identical stdout SHA-256!
   - `0444/0555` read-only copy replay in `/dev/shm/ro_sol46_vibe_$$`: exit 0, `0 B` stderr, IDENTICAL stdout SHA-256, then `chmod -R u+w` and delete `/dev/shm/ro_sol46_vibe_$$`!
   - Confirm `PYCACHE=0`, exact `9` files, `LEAKS=0`.
4. Write a concise `<=16`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FIX_SOL46_DEADLINE_RECEIPT.md` with the new deadlines, `apros 0/0`, `8/8 OK`, `PYCACHE=0`, and the shared 4-replay stdout SHA-256!
