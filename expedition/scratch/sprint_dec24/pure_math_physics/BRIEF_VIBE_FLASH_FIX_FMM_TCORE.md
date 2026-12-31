# Close All P1 & P2 Audit Findings and Reseal `fmm_integral_orbit_and_tcore_rank15_obstructions`

## Authoritative Inputs (Read In Full First!)
1. Independent audit report (`VERDICT: PASS_WITH_FIXES | P0:0 | P1:2 | P2:2`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_ASTRA106_FMM_TCORE_R1_VERDICT.md`
2. Target bundle directory (exact 9 files):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/fmm_integral_orbit_and_tcore_rank15_obstructions/`
3. Mandatory external writing skill (READ BEFORE editing `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`

## Mission
Address EVERY SINGLE finding (`P1-1`, `P1-2`, `P2-1`, `P2-2`) from `AUDIT_ASTRA106_FMM_TCORE_R1_VERDICT.md` completely and cleanly, without breaking any verified mathematical check or introducing any floats, internal tracking IDs, model/vendor names, or `/home/` paths.

## Specific Requirements
1. **P1-1 (Hardened AST Exactness Scanner):** Close EVERY floating-point / dynamic-dispatch bypass cited in `P1-1` (disallow `float`/`complex` calls, literals, annotations, `truediv` `/`, negative/non-int `**`, `round`, `Decimal`, `math` float functions, `eval`/`exec`/`getattr`/`__import__`, etc.) and add live negative controls in `verify_bundle.py` proving EVERY closed bypass is rejected!
2. **P1-2 (True Semantic Pairing of Mutations):** Align EVERY paired source-logic mutation in `mutate_fmm_obstructions.py` so that each `(primary, oracle)` pair injects the EXACT SAME conceptual mathematical error in both engines, AND verify all paired mutations are genuinely rejected by live mathematical checks in pure-math mode (zero survivors, strictly distinct from certificate-tamper rejections).
3. **P2-1 (Permanent Dynamic Crash Coverage):** Expand dynamic crash controls in `mutate_fmm_obstructions.py` across ALL 6 exception classes (`OSError`, `ValueError`, `TypeError`, `KeyError`, `IndexError`, `RuntimeError`) at BOTH math stage and certificate stage, confirming `crash_as_kill == 0` AND verifying via a live self-check that a crash treated as kill WOULD report nonzero `crash_as_kill` and fail.
4. **P2-2 (Narrow Automated Manuscript Verification Claim):** Fix `README.md` / `MANUSCRIPT.md` (and receipt text if relevant) so descriptions of what the automated scripts verify are 100% accurate and strictly scoped to what the code checks (following `apros` discipline!).
5. Also double-check `verify_bundle.py` for pure-path `TMPDIR`/`TEMP`/`TMP` containment (never writing inside `--root`), unresolved-component `os.lstat` walk across all 4 entrypoints, binary CRLF manifest rejection, and clean `MATH REJECT` vs `GUARD REJECT` separation!

## Strict Hygiene & Reseal Gates (ALL Mandatory!)
1. Keep EXACTLY the 9 public files (`README.md`, `MANUSCRIPT.md`, `verify_fmm_obstructions.py`, `independent_oracle.py`, `mutate_fmm_obstructions.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).
2. `PYTHONDONTWRITEBYTECODE=1` everywhere; verify `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
3. Zero `/home/` paths, zero internal IDs, zero model/vendor/CLI names in ANY file.
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md` and on `MANUSCRIPT.md` — BOTH must pass `0` failures and `0` warnings!
5. Reseal `BUNDLE_RECEIPT.json` and `SHA256SUMS.txt` (LF-only, `8/8` non-manifest files), then run ALL 3 modes AFTER final reseal:
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B verify_bundle.py --root .`
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -O -B verify_bundle.py --root .`
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B -W error verify_bundle.py --root .`
   Confirm exit code `0`, empty stderr, and byte-identical stdout across all 3 modes!
6. Verify a fresh `0444/0555` RO copy in `/dev/shm/ro_test_fmm_tcore` produces the EXACT same stdout SHA-256 and empty stderr, then delete `/dev/shm/ro_test_fmm_tcore` cleanly (`chmod -R u+w` then `rm -rf`).
7. Write a concise `<= 20`-line receipt (P1-1/P1-2/P2-1/P2-2 closures, updated mutant/cert/crash/guard counts, 3-mode + RO stdout SHA-256, `8/8` SHA-256 OK, `apros 0/0`, `PYCACHE=0`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FIX_FMM_TCORE_R1_RECEIPT.md`
