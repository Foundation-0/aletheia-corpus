# Brief: `HBRI` Lean `4.36.0` R2 Closure (`1 P0 | 4 P1` from `AUDIT_HBRI_LEAN4_R1_DEC05.md`)

## Objective
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HBRI_LEAN4_R1_DEC05.md` and close **ALL `1 P0 + 4 P1`** (plus high-value `P2`s) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hbri_lean4/` with **ZERO definitional tautologies, ZERO unused hypotheses, and `100% []` zero axioms (`leanchecker --fresh RC=0`)**!

## Required Closures
1. **`P0-1` (`HBRIIntertwiner.lean:2177-2178` — Genuine Independent `ccaOperator`):**
   - **DELETE `def ccaOperator := hbriOperator`!**
   - Define `ccaOperator` **independently** from `(ZA, ZB)` via standard CCA balanced whitening (`Sigma_A^{-1/2} Sigma_AB Sigma_B^{-1/2}` with NO `Omega_B` read-weighting) and define `hbriOperator` genuinely through the read-weighted operator (`Omega_B` / `PiReadB` entering the actual matrix expression!).
   - Prove **non-trivially** (`hFullRead : Omega_B = I` actually USED in the proof term!) that `hFullRead -> hbriOperator ... = ccaOperator ...` (and `||T_HBRI - T_CCA||_F^2 = 0`), AND prove an explicit separation theorem where `Omega_B != I` yields `hbriOperator != ccaOperator` (`||T_HBRI - T_CCA||_F^2 > 0`)!
2. **`P1-1` (Couple `U_r, V_r` & Whitening to `C_white` / `Sigma_act`):**
   - Tie whitening matrices `M_A, M_B` and canonical/truncated bases `U_r, V_r` explicitly to `Sigma_act` and `C_white` via algebraic equations (`M_A * M_A = Sigma_A`, `C_white = M_A_inv * C_AB * M_B_inv`, singular/canonical decomposition relations) inside `hbriCoreGL` and Family-1 theorems so no matrix is floating uncoupled!
3. **`P1-2` (`T1_11`/`T1_12` Explicit Correlation & Variance Order Hypotheses):**
   - Prove the `Omega = I_4, r = 2` separation (`HBRI == CCA` vs `varPCA` `||T_varPCA - T_CCA||_F^2 = 4`) from **explicitly computed canonical correlations vs marginal variances** on the concrete `4x16` `H_16` matrix (verifying `corr(fact) > corr(nuis)` selects the factual block while `var(nuis) > var(fact)` selects the nuisance block — NEVER hardcoding `firstBlockBasis`/`secondBlockBasis` without proving why each method selects it!).
4. **`P1-3` (`RLoop2D` / `LoopABCA_fitted` Explicit Plane & Transport Maps):**
   - Explicitly define `EPlaneB`, `EPlaneC`, and fitted transport maps `R_BA`, `R_CB`, `R_AC` directly in Lean so `RLoop2D = R_AC * R_CB * R_BA` is derived from the actual plane projections & Procrustes/fitted maps rather than omitted!
5. **`P1-4` (Fail-Closed Axiom & Coverage Checker):**
   - Add `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hbri_lean4/check_axioms_strict.py` (`0` float/assert, `3x -I -B` deterministic) that parses EVERY `theorem` in `HBRIIntertwiner.lean`, confirms exact 1-to-1 equality with `VerifyAxioms.lean`, runs `lake env lean VerifyAxioms.lean`, and exits **non-zero** if ANY theorem fails to output literal `does not depend on any axioms` (rejecting even `propext`/`Quot.sound`/`Classical.choice`!), PLUS verifies live `leanchecker --fresh` `RC=0`!

## Mandatory Verification (`$0`, `ELF=0`, `PYCACHE=0`)
- `3x` clean `lake build RC=0` (`0` warnings, bit-exact `.olean`).
- `check_axioms_strict.py` `RC=0` (`100% []` across every single theorem + `leanchecker --fresh RC=0`).
- `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <SINGLE_PATH> --safety-scan --lean-audit` -> `PASS` (`0` findings, `0` leaks, `0` internal IDs in `.lean` files!).
- Confirm `Foundation-0/aletheia-frontier-specs` strictly RO.
- Write concise receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HBRI_LEAN4_R2_CLOSURE_RECEIPT.md` with exact SHAs & `P0/P1` closure table.
- In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (theorem count + `100% []`, `P0-1`/`P1-1..4` closures, `leanchecker RC=0`, receipt path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
