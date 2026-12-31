# Close All P1 & P2 Audit Findings and Reseal `baez_pmp1_minimal_trace_weil_purity`

## Authoritative Inputs (Read In Full First!)
1. Independent audit report (`VERDICT: PASS_WITH_FIXES | P0:0 | P1:3 | P2:11`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS110_BAEZ_PMP1_R1_VERDICT.md`
2. Target bundle directory (exact 9 files):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/baez_pmp1_minimal_trace_weil_purity/`
3. Mandatory external writing skill (READ BEFORE editing `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`

## Mission
Address EVERY SINGLE finding (`P1-1` through `P1-3` and `P2-1` through `P2-11`) in `AUDIT_OPUS110_BAEZ_PMP1_R1_VERDICT.md` cleanly and thoroughly, preserving 100% exact `int`/`Fraction` arithmetic and zero regressions!

## Key Reminders
- **P1-1:** Remove `Foundation-0/math0` from `README.md:3` (and confirm zero repo/org names or internal IDs anywhere in the bundle!).
- **P1-2:** Align all 5 mismatched mutation pairs cited in `P1-2` so EVERY `(primary, oracle)` pair in `mutate_weil_purity_hankel.py` injects the EXACT SAME conceptual mathematical error in both engines and is rejected by live mathematical checks in pure-math mode!
- **P1-3:** Fix crash accounting:
  - Inject math-stage crashes genuinely INSIDE the math computation loop/function (after math begins, NOT before `math_suite()`/`math_cases()`!).
  - Make `crash_as_kill` a real dynamically evaluated count over observed outcomes (not identically zero by construction), AND keep the live self-check confirming that any policy crediting crashes as kills produces `crash_as_kill > 0` and fails!
- **P2-1 through P2-11:** Close EVERY single P2 item in the audit report:
  1. `P2-1`: Close the Family A simplicity proof gap cleanly in `MANUSCRIPT.md:101` (prove explicitly that the non-real root pair exists / derivative argument or exact algebraic factorization!).
  2. `P2-2`: Clean up all undefined or overloaded notation across `README.md` and `MANUSCRIPT.md`.
  3. `P2-3`: Explicitly credit the classical weighted Hermite / Hermite–Sylvester form for $(4q - y^2)$ in `README.md` and `MANUSCRIPT.md`.
  4. `P2-4`: Fix the held-out wording at `MANUSCRIPT.md:157` so genus 4 (where all 4 counts are needed to specify the degree-8 Weil polynomial, or add a 5th extension count check!) is stated with 100% precision!
  5. `P2-5`: Close every AST exactness scanner bypass flagged in `P2-5` and add live negative controls for each!
  6. `P2-6`: Separate exit codes and labels cleanly (`MATH-REJECT`, `CERT-REJECT`, `GUARD-REJECT`, `TIMEOUT`) at every layer!
  7. `P2-7`: Make timeout budgets generous and consistent across child and outer wrappers, with explicit `TIMEOUT` handling and child reap!
  8. Also close `P2-8` through `P2-11` completely as specified in the audit report!

## Strict Hygiene & Reseal Gates (ALL Mandatory!)
1. Keep EXACTLY the 9 public files (`README.md`, `MANUSCRIPT.md`, `verify_weil_purity_hankel.py`, `independent_oracle.py`, `mutate_weil_purity_hankel.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).
2. `PYTHONDONTWRITEBYTECODE=1` everywhere; verify `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
3. Zero `/home/` paths, zero internal IDs, zero repo/org names, zero model/vendor/CLI names in ANY file.
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md` and on `MANUSCRIPT.md` — BOTH must pass `0` failures and `0` warnings!
5. Reseal `BUNDLE_RECEIPT.json` and `SHA256SUMS.txt` (LF-only, `8/8` non-manifest files), then run ALL 3 modes AFTER final reseal:
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B verify_bundle.py --root . --check` (or exact CLI flag used by `verify_bundle.py`)
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -O -B verify_bundle.py --root . --check`
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B -W error verify_bundle.py --root . --check`
   Confirm exit code `0`, empty stderr, and byte-identical stdout across all 3 modes!
6. Verify a fresh `0444/0555` RO copy in `/dev/shm/ro_test_baez_pmp1` produces the EXACT same stdout SHA-256 and empty stderr, then delete `/dev/shm/ro_test_baez_pmp1` cleanly (`chmod -R u+w` then `rm -rf`).
7. Write a concise `<= 22`-line receipt (all P1/P2 closures, updated counts, 3-mode + RO stdout SHA-256, `8/8` SHA-256 OK, `apros 0/0`, `PYCACHE=0`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FIX_BAEZ_PMP1_R1_RECEIPT.md`
