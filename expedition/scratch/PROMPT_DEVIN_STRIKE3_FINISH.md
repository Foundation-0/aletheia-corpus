# Finishing Pass — Strike 3 (`IncentreCWCBridge.lean`)

Work ONLY inside `$HOME/Projects/expedition/studies/f0-pure-math-frontier/strike3_incentre_cwc/`.
`IncentreCWCBridge.lean` (`1,190` lines) ALREADY builds cleanly (`0` warnings, `762ms`) with the full cyclic `|C_0| ≤ 59` / `|C| ≤ 82` proof, arbitrary 5-set link bound `≤ 23`, local `d_0 = 18` obstruction witness, and `SilverPolytope` / `ZSqrt2` vector theorems — AND `OrderPart.lean` (`251` lines) + `ShellPart.lean` (`27` lines) are ALREADY written!

Complete these exact final integration and audit steps (ALL theorems MUST be **100% literal `[]` axioms** — ZERO `propext`, ZERO `Quot.sound`, ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `simp`/`dsimp`/`set_option`/`native_decide`!):

1. **Merge `OrderPart.lean` and `ShellPart.lean` cleanly into `IncentreCWCBridge.lean`:**
   - Integrate all definitions and theorems from `OrderPart.lean` (`galoisNorm_mul`, `zsqrt2_mul_nonneg`, `zsqrt2_sq_nonneg`, `zsqrt2_scale_le_of_le`, `ofNat_le_of_le`, `sq_eq_zero`) and `ShellPart.lean` (`silver_shell_separation_transfer`, `silverR_cwc_clearance`, `silverR_contact_witness`) directly into `IncentreCWCBridge.lean`.
   - Convert any `private theorem` in `IncentreCWCBridge.lean` (including those merged from `OrderPart.lean`) to public `theorem` (or clearly scoped namespace helper `theorem`s) so **100% of ALL theorems** in `IncentreCWCBridge.lean` are audited in `VerifyAxioms.lean` with ZERO unaudited private theorems!
   - Delete temporary scratch files `CyclicProof.lean`, `OrderPart.lean`, and `ShellPart.lean` once merged!
2. **Generate Complete `VerifyAxioms.lean` & `axioms.log`:**
   - Create `VerifyAxioms.lean` importing `IncentreCWCBridge` and running `#print axioms <full_name>` on **EVERY SINGLE theorem** in `IncentreCWCBridge.lean`!
   - Run `lake build` (`0` errors, `0` warnings).
   - Run `lake env lean VerifyAxioms.lean > axioms.log` and confirm **100% of theorems print `does not depend on any axioms`** (ZERO non-empty axiom lines!).
   - Run `lake env $HOME/.local/bin/leanchecker --fresh IncentreCWCBridge` AND `lake env $HOME/.local/bin/leanchecker --fresh VerifyAxioms` -> BOTH MUST exit `RC=0`!
3. **Python & Cleanup:**
   - Re-verify `verify_incentre_cwc_bridge.py --check` and isolated unittest discovery of `test_incentre_cwc_bridge.py` across all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) -> bit-exact JSON, `0 B` stderr.
   - Delete `.lake/` and any `__pycache__/` (keep `axioms.log`!).
   - Write a concise receipt inside this workspace: `STRIKE3_RECEIPT.md`.
