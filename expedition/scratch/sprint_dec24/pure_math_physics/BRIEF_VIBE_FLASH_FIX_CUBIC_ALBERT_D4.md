# Close All P1 & P2 Audit Findings and Reseal `cubic_surface_27_lines_albert_d4_lifting_obstruction`

## Authoritative Inputs (Read In Full First!)
1. Independent audit report (`VERDICT: PASS_WITH_FIXES | P0: 0 | P1: 2 | P2: 10`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS116_CUBIC_ALBERT_D4_R1_VERDICT.md`
2. Target bundle directory (exact 9 files):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/cubic_surface_27_lines_albert_d4_lifting_obstruction/`
3. Mandatory external writing skill (READ BEFORE editing `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`

## Mission
Address EVERY SINGLE finding (`P1-1`, `P1-2`, and `P2-1` through `P2-10`) in `AUDIT_OPUS116_CUBIC_ALBERT_D4_R1_VERDICT.md` cleanly and thoroughly, preserving 100% exact `int`/`Fraction` arithmetic and zero regressions!

## Key Reminders From Audit Report
- **P1-1 (`README.md:3`):** Fix the false lead claim in `README.md` so it matches the exact proven statement cleanly and accurately!
- **P1-2 (`verify_bundle.py:165-176`, `:93`):** Close EVERY AST exactness guard bypass flagged in `P1-2` AND add a live negative control in `verify_bundle.py` proving each closed bypass is now rejected!
- **P2-1 through P2-10:** Read and close EVERY SINGLE P2 finding cleanly:
  - `P2-1`: Fix the overstated "reconstructs the full certificate" wording in `MANUSCRIPT.md` & `README.md`.
  - `P2-2`: Upgrade `crash_as_kill` so the live self-check feeds a real crash outcome through the live classifier (proving misclassifying a crash produces `crash_as_kill > 0` and fails closed!).
  - `P2-3`: Ensure malformed certificates return explicit `CERT-REJECT` in both engines (never crashing!).
  - `P2-4`: Upgrade the mutations killed only by constant/count guards so EVERY paired semantic mutation exercises the actual mathematical verification body in both engines!
  - `P2-5`: Fix the redundant `-O` parity comparison in `verify_bundle.py` so it genuinely tests `-O` parity cleanly (including mutation suite!).
  - `P2-6`: Decouple duplicated scaffolding between the two engines while preserving exact zero-shared-code independence!
  - `P2-7`: Use `start_new_session=True` + `os.killpg` reaping in `mutate_cubic_albert_d4.py` so standalone mutation runs can NEVER linger after timeout, and verify with a descendant-sleeper timeout control!
  - `P2-8, P2-9, P2-10`: Tighten attribution/scope (cite only verified facts — do NOT invent unverified page numbers/DOIs!), fix the projective-stabilizer remark (`MANUSCRIPT.md:90`), and clarify both wording points!

## Strict Hygiene & Reseal Gates (ALL Mandatory!)
1. Keep EXACTLY the 9 public files (`README.md`, `MANUSCRIPT.md`, `verify_cubic_albert_d4.py`, `independent_oracle.py`, `mutate_cubic_albert_d4.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).
2. `PYTHONDONTWRITEBYTECODE=1` everywhere; verify `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
3. Zero `/home/` paths, zero internal IDs, zero repo/org names, zero model/vendor/CLI names in ANY of the 9 files.
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md` and on `MANUSCRIPT.md` — BOTH must pass `0` failures and `0` warnings!
5. Reseal `BUNDLE_RECEIPT.json` and `SHA256SUMS.txt` (LF-only, `8/8` non-manifest files), then run ALL 3 modes AFTER final reseal:
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B verify_bundle.py --root . --check`
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -O -B verify_bundle.py --root . --check`
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B -W error verify_bundle.py --root . --check`
   All 3 must exit `0`, empty stderr, byte-identical stdout!
6. Test a fresh `0444/0555` RO copy in `/dev/shm/ro_test_cubic_albert_d4_r1` matching exact stdout SHA-256 and empty stderr, then clean up (`chmod -R u+w /dev/shm/ro_test_cubic_albert_d4_r1 && rm -rf /dev/shm/ro_test_cubic_albert_d4_r1`).
7. Write a concise `<= 22`-line fix receipt summarizing every closed P1/P2, exact counts, 3-mode stdout SHA-256, RO copy parity, `8/8` SHA, `apros 0/0`, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FIX_CUBIC_ALBERT_D4_R1_RECEIPT.md`
