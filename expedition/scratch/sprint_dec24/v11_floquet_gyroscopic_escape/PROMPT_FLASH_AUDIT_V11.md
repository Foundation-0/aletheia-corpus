Perform a blinded independent verification audit of the sealed deliverable at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v11_floquet_gyroscopic_escape/deliverable/` and write your structured verdict to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v11_floquet_gyroscopic_escape/AUDIT_FLASH_VERDICT.md`.

## Strict Audit Rules
- NEVER modify any file inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v11_floquet_gyroscopic_escape/deliverable/`.
- Copy the deliverable into an isolated SSD snapshot `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v11_floquet/pkg/` (NOT `/tmp`) and run ALL builds, Lean replays, and Python executions ONLY inside that snapshot. Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v11_floquet` completely before finishing.
- Set `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 NUMEXPR_NUM_THREADS=4` for all commands.
- **CRITICAL SAFETY RULES:** NEVER run `leanchecker --help`! NEVER run `pkill` or `killall`!
- Keep verdict prose blinded (do NOT name AI models, vendors, or CLI tools).

## 7 Mandatory Checks
1. **Pre-Audit Checksums + Isolated Copy:** Run `(cd .../deliverable && sha256sum -c SHA256SUMS)` (must be `24/24 OK`), verify zero `.lake/`, `__pycache__/`, or `.pyc` files exist, and copy to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v11_floquet/pkg/`.
2. **Static Hygiene Scan:**
   - AST-check `floquet_cert_checker.py` and `verify_floquet_escape.py` for zero bare `assert` statements (`ast.Assert`).
   - Scan all files in `pkg/` for forbidden leaks: `/home/`, personal usernames, internal shorthand (`V6`, `V8`, `V9`, `V10`, `V11`, `V12`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`), em-dash (U+2014), or AI model/vendor/CLI names (`leanchecker` in `check.sh`/`lean_replay.txt` is an expected Lean tool reference).
3. **3-Mode Python Parity & Oracle Integrity:**
   - Inside `pkg/`, run `verify_floquet_escape.py` in all 3 modes:
     1. `python3 -I -B verify_floquet_escape.py`
     2. `python3 -I -O -B verify_floquet_escape.py`
     3. `python3 -I -B -W error verify_floquet_escape.py`
   - Verify exit 0, empty stderr, byte-identical stdout across all 3 modes, and compare generated receipt against sealed `receipt.json` (verify exact match or document any timestamp-free equivalence).
   - Inspect `floquet_cert_checker.py` and `verify_floquet_escape.py` to confirm genuine raising checks (not hardcoded pass strings) and that all 26 genuine / 60 tampered / 13 malformed / 21,992 checks actually execute.
4. **Lean 4 Formal Verification (Init-Only + Fresh Kernel + Independent Axiom Audit):**
   - Inspect all `.lean` files under `pkg/lean/` to confirm `Init`-only (zero Mathlib imports!) and ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `Float`.
   - Run `pkg/lean/check.sh` once inside `pkg/lean/` (verify exit 0, `lake build` zero warnings, `leanchecker --fresh` passes).
   - Write and run your OWN independent `#print axioms` audit script scanning EVERY `theorem` and `lemma` declared across all `.lean` files in `pkg/lean/FloquetEscape/` and `pkg/lean/FloquetEscape.lean`: confirm total declared == total checked (confirm `230` or exact count), EVERY theorem uses ONLY standard axioms (`[propext, Classical.choice, Quot.sound]` or subset), zero `sorryAx`, zero custom axioms!
5. **Independent Zero-Shared-Code Spot-Audit:**
   - Write a small standalone Python script (importing NOTHING from `pkg/`) using `fractions.Fraction` to independently verify:
     - `A = [[3/2, 1], [0, 1/2]]`, `B = [[1/2, 0], [-1, 3/2]]`: each unstable, product `AB` Schur-stable, and `P = [[3, 1], [1, 1]]` shrinks by exact ratio `9/16` per period;
     - Commuting counterexample `diag(2, 1/4)` and `diag(1/4, 2)`: commute, each unstable, product `diag(1/2, 1/2)` Schur-stable;
     - Commutator floor `(tr(A)^2 - 4)(4 - tr(AB)^2) <= -4 det[A, B]` on 5 random unimodular rational pairs;
     - Dynamic catalysis ratio `3855/9826` vs `30/289` (`= 257/68`);
     - Saturation pulsing gain `(1 + 3)/(1 + 1) = 2` at duty `2/3`;
     - Turning damper condition `k + g*w + w^2 < 0` at `k = 1, g = 3, w = -3/2` (`1 - 9/2 + 9/4 = -5/4 < 0`) and gyroscopic condition `q = g^2 - a - b = 7`, `q^2 = 49 > 4 = 4ab` at `a=b=1, g=3`.
6. **External Prose Gate (`--dupes --strict`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py pkg/README.md pkg/FINDINGS.md pkg/FLOQUET_GYROSCOPIC_ESCAPE_REPORT.md --dupes --strict` (must be `0` failures, `0` warnings).
7. **Cleanup & Post-Audit Checksums:**
   - Delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v11_floquet` completely (`ls` confirms gone).
   - Re-run `(cd .../deliverable && sha256sum -c SHA256SUMS)` confirming `24/24 OK` and source untouched.

Write `AUDIT_FLASH_VERDICT.md` starting with `## VERDICT: PASS` or `## VERDICT: FAIL` (or `CONDITIONAL PASS`), a complete 7-row check table with exact counts/exit codes, spot-audit summary, and a `## Pre-ship fixes` section (`None.` if clean).
