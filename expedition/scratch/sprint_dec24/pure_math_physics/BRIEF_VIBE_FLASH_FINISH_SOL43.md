# Finish Sealing & 4-Mode Verification of `binary_and_ternary_witt_carry_thresholds/`

All 9 files of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/binary_and_ternary_witt_carry_thresholds/` are already written and pass `apros --dupes --strict` (0/0) with zero leaks, EXCEPT `mutate_witt_carry.py` was updated right before the previous run timed out during `--seal`.

## Exact Tasks
1. Clean up any stale `/tmp/witt-study-stage` temp directory if present (do NOT touch anything outside `/tmp/witt-study-stage` and the bundle dir).
2. Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/binary_and_ternary_witt_carry_thresholds/`:
   - Run `TMPDIR=/dev/shm PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --root . --seal`.
   - If `--seal` reveals any bug or failure, fix it cleanly while maintaining 100% exact `int`/`Fraction` arithmetic, zero floats, `apros --dupes --strict 0/0`, `PYCACHE=0`, and exact 9-file inventory, then re-run `--seal`.
3. Once `--seal` succeeds:
   - Verify `sha256sum -c SHA256SUMS.txt` (`8/8 OK`), exact file count = `9`, `PYCACHE=0`.
   - Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` (`0 failures, 0 warnings`).
   - Run 3-mode `--check` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `TMPDIR=/dev/shm PYTHONDONTWRITEBYTECODE=1`): confirm exit 0, `0 B` stderr each, byte-identical stdout SHA-256 across all 3 modes.
   - Stage a `0444`/`0555` read-only copy in `/dev/shm/ro_witt_carry_check_$$`, run `TMPDIR=/dev/shm PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --root /dev/shm/ro_witt_carry_check_$$ --check`, confirm exit 0, `0 B` stderr, IDENTICAL stdout SHA-256, then `chmod -R u+w /dev/shm/ro_witt_carry_check_$$ && rm -rf /dev/shm/ro_witt_carry_check_$$`.
   - Confirm `PYCACHE=0`, exact `9` files, zero `/home/` paths, zero internal IDs or model/vendor names.
4. Write a concise `<=26`-line receipt at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/WITT_CARRY_16_28_PKG_RECEIPT.md`
   listing exact theorem highlights, `8/8` SHA, `9` files, `PYCACHE=0`, `apros 0/0`, exact mutation/crash/timeout/guard counts from `BUNDLE_RECEIPT.json`, shared stdout SHA-256, and measured wall times for all 4 replays.
