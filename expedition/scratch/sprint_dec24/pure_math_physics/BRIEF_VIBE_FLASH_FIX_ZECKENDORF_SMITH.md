# Close All P1 & P2 Audit Findings and Reseal `zeckendorf_r_family_and_dvr_smith_bounds`

## Authoritative Inputs (Read In Full First!)
1. Independent audit report (`VERDICT: PASS_WITH_FIXES | P0:0 | P1:2 | P2:11`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS111_ZECKENDORF_SMITH_R1_VERDICT.md`
2. Target bundle directory (exact 9 files):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/zeckendorf_r_family_and_dvr_smith_bounds/`
3. Mandatory external writing skill (READ BEFORE editing `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`

## Mission
Address EVERY SINGLE finding (`P1-1`, `P1-2`, and `P2-1` through `P2-11`) in `AUDIT_OPUS111_ZECKENDORF_SMITH_R1_VERDICT.md` cleanly and thoroughly, preserving 100% exact `int`/`Fraction` arithmetic and zero regressions!

## Key Reminders From Audit Report
- **P1-1:** Give crashes and harness failures distinct exit codes and labels (never report crashes or harness failures as mathematical or guard rejections!).
- **P1-2 & P2-8:** Give the outer mutation suite its own generous timeout budget (separate from single-engine timeout!), spawn children in a new session (`start_new_session=True`), kill/reap the entire process group (`os.killpg`) on timeout, AND upgrade the timeout control to spawn a descendant sleeper process confirming BOTH parent and descendant are cleanly killed and reaped (zero orphans!).
- **P2-1:** Test maximality independently above rank 2 (e.g. rank 3 / rank 4 exact verification in both engines).
- **P2-2:** Explicitly exercise the primitivity hypothesis in finite checks (including a non-primitive contrast case proving why independent primitive frames are required!).
- **P2-3:** Fix the 9 mutation pairs that died at opening unit checks so EVERY paired semantic mutation reaches the actual mathematical verification body in both engines!
- **P2-4:** Upgrade the `crash_as_kill` self-check to feed a real crash outcome through the live classifier (not just testing the tally!), proving misclassifying a crash yields `crash_as_kill > 0` and fails closed!
- **P2-5 & P2-6:** Make both engines cleanly reject malformed certificates with explicit `CERT-REJECT` (never crashing!), and fix the boolean tamper case to test the case that actually matters (`bool` is a subclass of `int` in Python!).
- **P2-7:** Close EVERY purity scanner gap flagged in `P2-7` and add live negative controls for each closed gap!
- **P2-9:** Cover the mutation suite in the `-O` parity record inside `verify_bundle.py`.
- **P2-10 & P2-11:** Tighten the overbroad determinant sentence in `MANUSCRIPT.md` and fix the Smith quantity description in `README.md`!

## Strict Hygiene & Reseal Gates (ALL Mandatory!)
1. Keep EXACTLY the 9 public files (`README.md`, `MANUSCRIPT.md`, `verify_zeckendorf_smith.py`, `independent_oracle.py`, `mutate_zeckendorf_smith.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).
2. `PYTHONDONTWRITEBYTECODE=1` everywhere; verify `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
3. Zero `/home/` paths, zero internal IDs, zero repo/org names, zero model/vendor/CLI names in ANY of the 9 files.
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md` and on `MANUSCRIPT.md` — BOTH must pass `0` failures and `0` warnings!
5. Reseal `BUNDLE_RECEIPT.json` and `SHA256SUMS.txt` (LF-only, `8/8` non-manifest files), then run ALL 3 modes AFTER final reseal:
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B verify_bundle.py --root . --check`
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -O -B verify_bundle.py --root . --check`
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B -W error verify_bundle.py --root . --check`
   All 3 must exit `0`, empty stderr, byte-identical stdout!
6. Test a fresh `0444/0555` RO copy in `/dev/shm/ro_test_zeckendorf_smith_r1` matching exact stdout SHA-256 and empty stderr, then clean up (`chmod -R u+w /dev/shm/ro_test_zeckendorf_smith_r1 && rm -rf /dev/shm/ro_test_zeckendorf_smith_r1`).
7. Write a concise `<= 22`-line fix receipt summarizing every closed P1/P2, exact counts, 3-mode stdout SHA-256, RO copy parity, `8/8` SHA, `apros 0/0`, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FIX_ZECKENDORF_SMITH_R1_RECEIPT.md`
