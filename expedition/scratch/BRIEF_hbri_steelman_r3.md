# Brief: HBRI Stage-1 R3 Closure (`1 P0 | 5 P1 | P2` from `AUDIT_HBRI_STAGE1_R2_DEC05.md`)

## Objective
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HBRI_STAGE1_R2_DEC05.md` (and `scratch/BLIND_AUDIT_HBRI_R2_CRITIQUES.md` in `<=120L` slices) and close **ALL `1 P0`, `5 P1`, and high-value `P2` defects** in the HBRI Stage-1 verification suite & report with **zero planted oracles, zero tautologies (`f(x)-f(x)=0`), and zero silent fallbacks**.

## Required Closures (Non-Negotiable)
1. **`P0-1` (`T2` `mKNN` zero-`q_b` violation):**
   - Eliminate ALL planted `q_b_l2[:, 3:7]` / oracle leakage from `w_l1_to_l2_res` (`verify:1828-1829,1880-1886,2931`).
   - Fit `w_l1_to_l2_res` strictly from observable layer-1/layer-2 training data (or exact-Q ridge/OLS/MLP Jacobian from observable `H` only — ZERO ground-truth `q_b`!). Compute honest nonzero `phi` and compare `HBRI` vs OLS/CCA/VecMap on identical observable inputs.
2. **`P1-1` (`REPORT:89` false `T_HBRI == CCA` claim):**
   - State and verify the **exact** algebraic relationship between `T_HBRI` and `T_CCA` (they coincide ONLY when no truncated-PCA/low-rank spectral cutoff separates them, or state the exact counterexample `Omega = I_4, r = 2` where `||T_HBRI - T_CCA||^2 = 4` and document the precise theorem boundary!).
3. **`P1-2` (Silent `s_pk = 1` fallback & undisclosed rational-square domain):**
   - Ban silent `s_pk = 1` fallbacks (`T2=30, T4=3` hits)! Either fail closed on non-square denominators/discriminants OR use an exact-Q integer/rational square-free/isqrt check / explicit exact-Q Cholesky/Newton/rational-PSD construction with explicit assertion that zero silent fallbacks occurred (`fallback_count == 0`), and explicitly document the exact rational-PSD domain in both code and report.
4. **`P1-3` (`VecMap` oracle `[(i,i)]` init on `4`-pattern `H16[1..3]`):**
   - Remove oracle identity-pair seeding `[(i,i)]` from `VecMap`! Initialize `VecMap` unsupervised from sorted intra-space similarity distributions (standard Artetxe et al. unsupervised init) or an explicit distinct non-oracle baseline, on a non-degenerate item set where distinct entities have distinct signatures (not 4 repeated patterns!).
5. **`P1-4` (CSR `0/21` `f(x)-f(x)=0` skipping `edited_graph`):**
   - Run the CSR-bus forward pass on the ACTUAL `edited_graph` after performing the real sparse CSR relation/node edit! Measure real non-tautological drift on BOTH edited target paths (must update cleanly to the new target) AND untouched unrelated paths (`0/21` spillover vs dense `16/21` interference), asserting `edited_graph != orig_graph` and checking real output change on the edited target!
6. **`P1-5` (`T4` hub `0` `t_hb @ t_bh == I_2` identity):**
   - Use genuinely non-identity, non-trivial hub transport maps (`t_hb @ t_bh != I` on the non-hub/bottleneck complement, and verify real curvature/holonomy around a non-trivial cycle `A -> B -> C -> A` vs `r_hub >= r_true` exact recovery and `r_hub < r_true` positive holonomy lower bound).
7. **High-value `P2`s (including `ast.Attribute` / AST hygiene & R5 controls):**
   - Close all AST/hygiene `P2`s flagged in `AUDIT_HBRI_STAGE1_R2_DEC05.md` (`P2-3`, etc.) and confirm all R5 negative controls fire on real domain-valid corruptions (0 self-throws, 0 tautologies).

## Mandatory Verification Before `[done]`
- Run `5x` deterministic `python3 -I -B` runs -> confirm bit-exact identical SHA-256 of JSON verdict/output.
- Run `3x -I -B` full `unittest` suite -> `OK`.
- Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <SINGLE_PATH> --safety-scan` on every modified script & report (one path per call!).
- Confirm `PYCACHE=0` (`0` `.pyc`/`__pycache__`), `0` host path leaks, and write concise closure receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HBRI_R3_CLOSURE_RECEIPT.md`.
- Keep context `<300K`. In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (closure table, key quantitative outcomes, receipt path + SHA-256) AND call `swarm_wait(since=<head>)` in the same turn.
