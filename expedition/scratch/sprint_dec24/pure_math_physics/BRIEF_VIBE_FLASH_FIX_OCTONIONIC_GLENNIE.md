# Close All P1 & P2 Audit Findings and Reseal `physics0_octonionic_jordan_glennie_slot`

## Authoritative Inputs (Read In Full First!)
1. Independent audit report (P0:0 | P1:4 | P2:7):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS105_OCTONIONIC_GLENNIE_R1_VERDICT.md`
2. Target bundle directory (exact 9 files):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/physics0_octonionic_jordan_glennie_slot/`
3. Mandatory external writing skill (READ BEFORE editing `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`

## Mission
Address EVERY SINGLE P1 finding (`P1-1` through `P1-4`) and EVERY SINGLE P2 finding (`P2-1` through `P2-7`) reported in `AUDIT_OPUS105_OCTONIONIC_GLENNIE_R1_VERDICT.md`, without breaking any verified mathematical claims or introducing any floats, internal tracking IDs, model/vendor names, or `/home/` paths.

## Specific Requirements for Key Findings
- **P1-1 (Attribution & Scope):** State clearly in `README.md` and `MANUSCRIPT.md` what is classical (C. M. Glennie's 1966 degree-8 Jordan identity `G_8` separating special from exceptional Jordan algebras; the Albert algebra $H_3(\mathbb{O})$) and the exact scope of this bundle (exact symbolic verification of the 14-variable mixing-slot polynomial $Q$, double cubic-deficit SOS sharp bound $|Q| \le 4/27$, exact $\mathbb{Q}(\sqrt{2},\sqrt{3})$ equality witnesses, and off-slice rational witnesses). Make zero unverified claims beyond what is proved and checked. If any specific literature page/number detail in the audit was flagged "from memory", keep citations grounded to standard undisputed facts (Glennie 1966) without inventing unverified page numbers or formulas!
- **P1-2 (Pure-path `TMPDIR`/`TEMP`/`TMP` Containment Guard):** Fix `verify_bundle.py` so checking whether `TMPDIR`/`TEMP`/`TMP` sits inside or targets `--root` NEVER creates a probe file inside `--root` — validate purely via unresolved component `os.lstat` walk + resolved path containment check! Also add a live negative control verifying that a `TMPDIR` inside `--root` is rejected without leaving any file inside `--root`.
- **P1-3 (AST Exactness Scanner Bypasses):** Harden the allowlist AST scanner in `verify_bundle.py` to close EVERY bypass cited in `P1-3` (e.g., `float`/`complex` calls or annotations/builtins, `Decimal`, `truediv` vs `Fraction`, `round`, `math` float functions, `getattr`/dynamic `exec`/`eval`/`__import__`, `ast.Constant` float/complex anywhere including nested structures, `**` with negative/non-int exponent producing float, etc.), and add live negative controls in `verify_bundle.py` proving every closed bypass is rejected!
- **P1-4 (Hardcoded vs Regenerated Evidence):** Ensure nothing described as "regenerated from first principles" is merely hardcoded; either genuinely derive/compute it from first principles inside the verifier & independent oracle, or describe any fixed input parameters/witnesses honestly as verified input witnesses!
- **P2-1 through P2-7:** Fix ALL seven P2s cleanly:
  1. `crash_as_kill`: make sure `mutate_glennie_slot.py` actually detects, counts, and reports any crash-treated-as-kill as nonzero (and fails the test if `crash_as_kill != 0`), verified with a real live check.
  2. Certificate-stage crashes: inject ALL 6 exception classes (`OSError` + the other 5 classes) at certificate stage as well as math stage, verifying `crash_as_kill == 0`!
  3. Exit/label separation: distinguish `MATH REJECT` / timeout failures from `GUARD REJECT` failures cleanly in `verify_bundle.py`.
  4. Guard independence: ensure `verify_bundle.py` does NOT import or execute guard code from the audited `--root` directory (or verify strict self-contained path guards directly inside `verify_bundle.py` AND in each entrypoint independently).
  5. Mutation coverage gaps: add the missing paired source-logic mutations flagged in `P2-5` so all mathematical checks in both verifier and oracle are live-tested in pure-math mode!
  6. Prose vs code coverage (`P2-6`): either add exact algebraic/symbolic verification checks for the prose-only portion (e.g., verifying the SOS identity symbolically as exact polynomial equality in `int`/`Fraction`!) OR clearly scope the statement — adding exact polynomial SOS verification in both primary verifier and independent oracle is strictly better and takes milliseconds!
  7. Definitions & notation tidying (`P2-7`): clean up all notation/definition ambiguities flagged in `P2-7`.

## Strict Hygiene & Reseal Gates (ALL Mandatory!)
1. Keep EXACTLY the 9 public files (`README.md`, `MANUSCRIPT.md`, `verify_glennie_slot.py`, `independent_oracle.py`, `mutate_glennie_slot.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).
2. `PYTHONDONTWRITEBYTECODE=1` everywhere; confirm `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
3. Zero `/home/` paths, zero internal IDs (`ASTRA-`, `SOL-`, `AUDIT-`, `SOP-`, `LPI-`, `EXP-Q`, `CS-`, etc.), zero model/vendor/CLI names in ANY file.
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md` and on `MANUSCRIPT.md` — BOTH must pass `0` failures and `0` warnings!
5. Regenerate `BUNDLE_RECEIPT.json` and `SHA256SUMS.txt` (LF-only, 8 non-manifest files), then run ALL 3 modes:
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B verify_bundle.py --root .`
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -O -B verify_bundle.py --root .`
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B -W error verify_bundle.py --root .`
   Confirm exit code `0`, empty stderr, and byte-identical stdout across all 3 modes! Record the exact stdout SHA-256 (sync `BUNDLE_RECEIPT.json` and `SHA256SUMS.txt` cleanly if receipt stores it — and re-verify 3-mode parity AFTER final reseal so SHA256SUMS is 8/8 OK!).
6. Test a fresh `0444/0555` read-only copy in `/dev/shm/ro_test_glennie` (`verify_bundle.py --root /dev/shm/ro_test_glennie`), confirm exact same stdout SHA-256 and empty stderr, then `chmod -R u+w /dev/shm/ro_test_glennie && rm -rf /dev/shm/ro_test_glennie`.
7. Write a concise `<= 22`-line receipt summarizing every P1/P2 closure, new mutant/cert/crash/guard counts, 3-mode + RO stdout SHA-256, `8/8` SHA-256 OK, `apros 0/0`, `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FIX_OCTONIONIC_GLENNIE_R1_RECEIPT.md`
