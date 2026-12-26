ALETHEIA-SCOPE: pure-lean

# Pure Markov Algebra & Zero-Mathlib Lean 4 Formalization: Hodge-Lumpability Calculus, Renewal Rollout, and Orthogonal Idempotent Coarse-Graining (`DeepCoarseGraining/`)

You are Round 3 (Zero-Mathlib Lean 4 Formalization Architect, `claude-opus-5-6 --thinking high`) in a 3-model Frontier Trio proving a new exact algebraic theory of finite Markov chain coarse-graining.

## Ground-Truth Theory & Exact-Q Verifier (READ FIRST!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike14_deep_coarse_graining/DEEP_COARSE_GRAINING_THEORY.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike14_deep_coarse_graining/verify_deep_coarse_graining_exact_q.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike14_deep_coarse_graining/FINDINGS.md`

**SCOPE NOTE:** This library is 100% pure finite Markov chain linear algebra, weighted Hilbert space geometry (`L^2(pi)`), and rational certificate verification. Keep all Lean files, comments, `README.md`, and PR text strictly within pure mathematics (Markov chains, weighted inner-product spaces, partition projections, Schur complements, and rational chi-squared/Pinsker inequalities).

## Target Repository, Branch, & Module Plan
Create a clean temporary git worktree off `origin/main` of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/quotient-lp-bounds` at `/tmp/wt_strike14_dcg_lean` on branch `feat/hodge-lumpability-coarse-graining-lean` (first check the repo's exact `lean-toolchain` and folder layout under `certificates/` and `studies/` so we match conventions cleanly without conflicting with any other PR).

Build a self-contained zero-Mathlib Lean 4 library in `certificates/hodge_lumpability_coarse_graining/` (Lean `4.37.1` or repo toolchain — verify `certificates/grand_braid_tropical_gauge/lean-toolchain` and match it!):
1. `DeepCoarseGraining/WeightedHilbert.lean`:
   - Finite `L^2(pi)` weighted inner product over `Rat` (positive weights `pi_i > 0`), `pi`-adjoint `X^*`, exact Hodge decomposition `P = P_rev + P_curl` (`P_rev^* = P_rev`, `P_curl^* = -P_curl`), orthogonality `<P_rev, P_curl>_{HS(pi)} = 0`, weighted Hilbert-Schmidt inner product `<X, Y>_{HS(pi)}`, and Jensen contraction `||P f||_pi^2 <= ||f||_pi^2` for row-stochastic `P` with invariant `pi`.
2. `DeepCoarseGraining/HodgeLumpability.lean`:
   - Partition aggregation `U`, conditional lifting `R = D_{pi_bar}^{-1} U D_pi`, `S = U^T`, projection `Pi_Q = S R` (`Pi_Q^2 = Pi_Q`, `Pi_Q^* = Pi_Q`), orthogonal complement `Pi_perp = I - Pi_Q`.
   - `A = Pi_perp P_rev Pi_Q`, `B = Pi_perp P_curl Pi_Q`, `L_fwd = Pi_perp P S`, `L_bwd = R P Pi_perp`, macro chain `P_bar = R P S`, 2-step defect `E_2 = R P^2 S - P_bar^2`.
   - **Core General Theorems (all finite `N, M`, exact over `Rat`):**
     - `E_2 = L_bwd L_fwd`
     - **Hodge-Block Identity:** `S E_2 R = (A^* A - B^* B) + (A^* B - B^* A)`
     - **Signed Hodge-Trace Law:** `tr(E_2) = ||A||_{HS}^2 - ||B||_{HS}^2`
     - **Parallelogram & Asymmetry Laws:** `(||L_fwd||^2 + ||L_bwd||^2)/2 = ||A||^2 + ||B||^2` and `(||L_fwd||^2 - ||L_bwd||^2)/4 = <A, B>`
     - **Product / Cauchy-Schwarz Bound:** `||E_2||_{HS}^2 <= (||A||^2 + ||B||^2)^2 - 4 <A, B>^2`
     - **Bidirectional Hodge Preservation Iff:** `[P, Pi_Q] = 0 <-> (A = 0 /\ B = 0)`
     - **Curl Cancellation Theorem:** when `B = -A`, `E_2(P_rev + gamma P_curl) = (1 - gamma^2) E_2(P_rev)`.
3. `DeepCoarseGraining/RenewalRollout.lean`:
   - Exact `t`-step **Dyson-Schwinger renewal identity** `E_t = R P^t S - P_bar^t = sum_{j+r <= t-2} P_bar^j L_bwd P_{pp}^r L_fwd (R P^{t-2-j-r} S)` proved by induction for ALL `t >= 2`.
   - Pure-`Rat` squared Hilbert-Schmidt rollout bound `||E_t||_{HS}^2 <= (t*(t-1)/2)^2 * ||L_bwd||^2 * ||L_fwd||^2` (or exact submultiplicative contraction form matching the exact hypotheses cleanly — if an extra contraction hypothesis is needed, state and prove the exact clean version honestly!).
4. `DeepCoarseGraining/Witnesses.lean`:
   - Exact rational matrix witnesses certifying:
     - 4-cycle pure-curl witness (`tr(E_2) = -1`),
     - 3-state forward-only lumpability witness `P_fwd` (`B = -A != 0`, `||A||^2 = ||B||^2 = 3/140`, `E_2(P_fwd) = 0`, `E_2(P_rev) != 0`),
     - 4-state `P_e2z` witness (`||L_fwd||^2 = 2/9`, `||L_bwd||^2 = 8/27`, `E_2 = 0` YET `E_3 != 0`!),
     - 4-state `P_rb` witness proving reversible-only quotient `S_1(P_rev)` merges distinct curl states (`A = 0`, `||B||^2 = 4/9`, `tr(E_2) = -4/9`, `chi^2 = 3/14`),
     - 4-state `P_freq` witness proving highest co-occurrence pair `{2,3}` (`3/11`) is non-lumpable (`chi^2 = 63/176`, `tr(E_2) = -99/196`) while zero-co-occurrence pair `{0,1}` is an exact bisimulation (`0` defect),
     - 12-state matched-bracket witness (`+1/3` excess vs `0` for reversed/quotiented).
5. `DeepCoarseGraining/AlternatingRG.lean`:
   - Deterministic Schur-complement temporal contraction `T_det` and intrinsic bidirectional lumpable spatial quotient `S_1^{bi}`: prove idempotence (`T_det^2 = T_det`, `(S_1^{bi})^2 = S_1^{bi}`), exact subdivision power law `(Sub_ell(P_bar))^ell = I_ell (x) P_bar`, AND the **strict 4-way non-commutation separation** on the 18-state variable-length chain `Var-len G_2` (`I`, `T = T^2`, `S*`, and `T o S*` ALL stall strictly short of `T o S_1 o T` which hits `2` states, mean length `9/2`, exact match with `G_2`, `0` defect!).
6. `DeepCoarseGraining/TightCutAndBraid.lean`:
   - Pure-`Rat` `chi^2`-lumpability bound and exact 3-state transition witness `chi^2_lump(delta, eps) = eps^2 / (2 * delta * (1 - delta))` exhibiting interior `O(eps^2)` vs boundary tight-cut `O(eps)` scaling.
   - Reversibility preservation theorem under BOTH spatial quotient `S_Pi` and deterministic Schur contraction `T_B`.
   - Exact 3-state curl-barrier witness `G3_curl` exceeding `2` (`12/5 > 2`).
7. `Audit.lean`, `README.md`, and `SHA256SUMS`.

## Strict Build, Verification, Hygiene, & PR Rules
1. **Lean Serialization Lock:** Wrap EVERY `lake build` and `leanchecker` command in `flock /tmp/aletheia_lean_build.lock ...`!
2. **Zero-Mathlib, Zero Warnings, Zero Cheating:**
   - `lake build` MUST exit 0 with **ZERO compiler warnings**.
   - `flock /tmp/aletheia_lean_build.lock "$HOME/.local/bin/leanchecker" --fresh DeepCoarseGraining` MUST exit `0`.
   - `Audit.lean` MUST confirm ONLY standard 3 axioms (`propext`, `Classical.choice`, `Quot.sound`), 0 `sorry`, 0 `native_decide`.
   - **Planted Fault Tests (temp copy only):** Verify `sorry`, custom `axiom`, `native_decide`, and at least 3 corrupted constants (e.g., wrong sign in `tr(E_2)`, wrong `3/140`, wrong `63/176`) fail build/audit cleanly.
   - **Fresh Clone Re-Check:** Verify `sha256sum -c SHA256SUMS`, `lake build`, and `leanchecker --fresh` on a fresh clone of your pushed commit!
3. **External Writing & Hygiene Gate (STRICT):**
   - Plain-English first-principles opening in `README.md` and PR body, followed by exact theorem summary and receipts.
   - **ZERO** em dashes (`—`).
   - **ZERO** internal IDs (`Strike`, `Round`, `Wave`, `LPI-*`, `SOP-*`, `EXP-*`, `KG-*`, `AUDIT-*`, `Track S*`, `CS-*`, `DCG-*`, `weft#518`).
   - **ZERO** local filesystem paths (`[REDACTED_SECRET:unix_home_path]`), **ZERO** model/vendor names, **ZERO** secrets, **ZERO** ML/LLM terms.
4. **Push & Open PR + Clean Up Worktree:**
   - Push `feat/hodge-lumpability-coarse-graining-lean` to `Foundation-0/quotient-lp-bounds`, open PR (`gh pr create`), confirm `OPEN` and `MERGEABLE`, and delete `/tmp/wt_strike14_dcg_lean`.
   - Write summary (<= 30 lines) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike14_deep_coarse_graining/lean_opus/SUMMARY_STRIKE14_LEAN.md`
     with PR URL, commit SHA, exact theorem & declaration counts, `leanchecker --fresh` RC, axiom audit, planted fault results, and any subtle corrections/sharpenings proved beyond the Round 1 draft.
