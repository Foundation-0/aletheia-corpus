# Finish Verification & Receipt for Already-Polished `physics0_quantum_magnetism_tightenings/`

## Context
A prior pass already applied edits across all 7 bundle files and re-sealed `BUNDLE_RECEIPT.json` and `SHA256SUMS.txt` (`8/8` OK, `apros 0/0`), then hit the wall-clock deadline right before finishing the final 3-mode `--check` + RO copy check + receipt write.

## Inputs
1. Audit verdict (`P0:0 | P1:0 | P2:11`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS99_PHYSICS0_QM_R1_VERDICT.md`
2. Target bundle directory:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/physics0_quantum_magnetism_tightenings/`

## Instructions
1. Briefly verify that ALL 11 P2 findings in `AUDIT_OPUS99_PHYSICS0_QM_R1_VERDICT.md` are addressed in the current files. If any single P2 item was left incomplete, finish it and re-run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --write`. (If all 11 are already closed and `SHA256SUMS.txt` is 8/8 OK, do NOT needlessly re-run `--write`.)
2. Run the final verification suite cleanly (each `--check` takes ~42s, so run all 3 modes cleanly and capture stdout/stderr to `/dev/shm/qm_m{1,2,3}.{out,err}`):
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check > /dev/shm/qm_m1.out 2> /dev/shm/qm_m1.err`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check > /dev/shm/qm_m2.out 2> /dev/shm/qm_m2.err`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check > /dev/shm/qm_m3.out 2> /dev/shm/qm_m3.err`
   - Confirm all 3 exit `0`, IDENTICAL stdout SHA-256, EMPTY stderr, and `sha256sum -c SHA256SUMS.txt` `8/8` OK. Clean `/dev/shm/qm_m*.{out,err}`.
3. Run the read-only `0444/0555` copy check in `/dev/shm/qm_ro_test`, confirm matching stdout SHA-256 and exit `0`, then `chmod -R u+w /dev/shm/qm_ro_test && rm -rf /dev/shm/qm_ro_test`.
4. Confirm `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`, `apros` `--dupes --strict` `0/0` on `README.md MANUSCRIPT.md`, zero `/home/` paths, and zero internal tracking IDs across all 9 files.
5. Write a concise `<= 20`-line receipt listing each of the 11 P2 fixes, 3-mode stdout SHA-256, `8/8` SHA-256, RO check PASS, `apros 0/0`, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FLASH_POLISH_PHYSICS0_QM_RECEIPT.md`
