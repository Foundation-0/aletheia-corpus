Perform a blinded independent verification audit of the sealed deliverable at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v12_reversible_pebbling_thermo/deliverable/` and write your structured verdict to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v12_reversible_pebbling_thermo/AUDIT_FLASH_VERDICT.md`.

## Strict Audit Rules
- NEVER modify any file inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v12_reversible_pebbling_thermo/deliverable/`.
- Copy the deliverable into an isolated SSD snapshot `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v12_reversible_pebbling/pkg/` (NOT `/tmp`) and execute ALL builds, Lean replays, and Python checks ONLY inside that snapshot. Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v12_reversible_pebbling` completely before exiting.
- Set `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 NUMEXPR_NUM_THREADS=4` for all commands.
- **CRITICAL SAFETY RULES:** NEVER run `leanchecker --help`! NEVER run `pkill` or `killall`!
- Keep verdict prose blinded (ZERO AI model, vendor, or CLI names).

## 7 Mandatory Checks
1. **Pre-Audit Checksums + Isolated Copy:** Run `(cd .../deliverable && sha256sum -c SHA256SUMS)` (must be `12/12 OK`), confirm zero `.lake/`, `__pycache__/`, or `.pyc` files exist, and copy to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v12_reversible_pebbling/pkg/`.
2. **Static Hygiene Scan:**
   - AST-check `reversible_thermo_checker.py` and `verify_reversible_thermo.py` for zero bare `assert` (`ast.Assert`).
   - Scan all 12 files in `pkg/` for forbidden leaks: `/home/`, personal usernames, internal shorthand (`V6`..`V13`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`), em-dash (U+2014), or AI model/vendor/CLI names (`leanchecker` in `check.sh`/`lean_replay.txt` is an expected Lean tool reference).
3. **3-Mode Python Parity & Oracle Integrity:**
   - Inside `pkg/`, run `verify_reversible_thermo.py` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`): confirm exit 0, empty stderr, byte-identical stdout across all 3 modes, and compare generated `receipt.json` against sealed `receipt.json` (byte-identical).
   - Inspect `reversible_thermo_checker.py` and `verify_reversible_thermo.py` to confirm genuine raising checks (not hardcoded passes) and real execution of 30 genuine accepted / 50 tampered rejected / 31 fault tags.
4. **Lean 4 Formal Verification (`Init`-Only + Fresh Kernel + Independent Axiom Audit):**
   - Inspect `pkg/lean/ReversiblePebblingThermo.lean` to confirm `Init`-only (zero Mathlib) and ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `Float`.
   - Run `pkg/lean/check.sh` once inside `pkg/lean/` (verify exit 0, zero warnings, `leanchecker --fresh` passes).
   - Write and run your OWN independent `#print axioms` audit script scanning EVERY `theorem` and `lemma` declared in `pkg/lean/ReversiblePebblingThermo.lean`: confirm total declared == total checked (`202` or exact count), EVERY theorem uses ONLY standard axioms (`[propext, Classical.choice, Quot.sound]` or subset), zero `sorryAx`, zero custom axioms!
5. **Independent Zero-Shared-Code Spot-Audit:**
   - Write a standalone exact-rational Python script (importing NOTHING from `pkg/`) to verify:
     - Clean reversible reach `2^(s-1)` (`s=3 -> 4`), dirty reach `2^s - 1 + e*2^(s-2)` (`s=3, e=0 -> 7`), minimum clean erasures `ceil(n / 2^(s-2)) - 2` (`n=100, s=5 -> ceil(100/8)-2 = 13-2 = 11`);
     - Divide recursion minimum reversible moves at `n=8, s=4` gives `25` vs Bennett's `27`;
     - Stepwise charging `C*V^2/(2*N)` at `C=2, V=3, N=6` equals `3/2`;
     - Pareto wall `R*Q^2*L^2/T` at `R=2, Q=3, L=25, T=100` equals `225/2`;
     - Noisy dual floor `(A/t + B*t)^2 >= 4*A*B` at `A=18, B=1/2` gives unique optimum `t*=6`, loss `6`, and `2*B*t0*L = 150` at `L=25, B=1/2, t0=6`;
     - Ancilla bank exhaustion `floor(1000/6) = 166`.
6. **External Prose Gate (`--dupes --strict`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py pkg/README.md pkg/FINDINGS.md pkg/REVERSIBLE_PEBBLING_THERMO_REPORT.md --dupes --strict` (must be `0` failures, `0` warnings).
7. **Cleanup & Post-Audit Checksums:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v12_reversible_pebbling` completely (`ls` confirms gone).
   - Re-run `(cd .../deliverable && sha256sum -c SHA256SUMS)` confirming `12/12 OK` and source untouched.

Write `AUDIT_FLASH_VERDICT.md` starting with `## VERDICT: PASS` or `## VERDICT: FAIL` (or `CONDITIONAL PASS`), a complete 7-row check table with exact counts/exit codes, spot-audit summary, and `## Pre-ship fixes` (`None.` if clean).
