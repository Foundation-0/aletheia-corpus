ALETHEIA-SCOPE: pure-lean

# Pure Mathematics Zero-Mathlib Lean 4.37.1 Formalization: Hall-Operator Equivalence, Signed Spectral Acceleration, BIBD Converse, and the Rank-r Grassmannian Odds-Ratio Wall

## Source Blueprints (Read Carefully — Round 2 Supersedes Round 1 Wherever Tightened!)
Read the verified Round 2 adversarial report and script FIRST:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike17_hall_completion/round2_astra/ASTRA63_STRIKE17_ADVERSARIAL_REPORT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike17_hall_completion/round2_astra/verify_strike17_round2_astra.py`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike17_hall_completion/round2_astra/SUMMARY_STRIKE17_ROUND2.md`
(And inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike17_hall_completion/STRIKE17_HALL_COMPLETION_EXPLORATION.md` as secondary context only where Round 2 marked PASS.)

## Target Repository & Hard Requirements
- **Repository:** `Foundation-0/quotient-lp-bounds` (work in a fresh standalone temporary clone `/tmp/wt_strike17_hall_grassmannian_lean`, NEVER touch the user's main workspace checkout; delete `/tmp/wt_strike17_hall_grassmannian_lean` AFTER confirming push and fresh-clone replay!).
- **Branch & Folder:** `feat/hall-operator-grassmannian-wall-lean`, folder `certificates/hall_operator_grassmannian_wall/`.
- **Root Library Name:** `HallGrassmannian` (Lean `4.37.1`, **ZERO Mathlib**, match the exact `lean-toolchain` and `lakefile.lean` conventions of `certificates/reversible_mixture_polytope/` or `certificates/hodge_lumpability_coarse_graining/` in `Foundation-0/quotient-lp-bounds` — inspect `git log` on `main` or PR #27 style; keep `warningAsError := true`!).
- **Axioms & Verification:**
  - ONLY standard three Lean 4 axioms: `propext`, `Classical.choice`, `Quot.sound` (`0 sorry`, `0 native_decide`, `0 custom axioms`, `0 warnings`).
  - Wrap EVERY `lake build` and `lake env leanchecker` invocation in `flock /tmp/aletheia_lean_build.lock ...`.
  - Include `Audit.lean` pinning exact theorem/definition/declaration counts and printing/checking axioms on ALL public theorems.
  - Run `flock /tmp/aletheia_lean_build.lock lake env leanchecker --fresh HallGrassmannian` (must exit 0).
  - Run `>= 10` planted-fault tests in a temporary copy outside the commit (e.g. `sorry`, custom `axiom`, `native_decide`, corrupting `9/8 -> 1`, `307147/153600 -> 2`, `31/25 -> 1`, `4/5 -> 7/8`, `d/(d+2)`, BIBD identity, `z*(A-B)z + ||(A-B)z||^2`, etc.) and verify `10/10` are caught while clean control passes!
  - Verify `sha256sum -c SHA256SUMS` and full `lake build` + `lake env leanchecker --fresh HallGrassmannian` + `Audit.lean` in a **FRESH CLONE** of the pushed commit!

## Mandatory Theorem Suite to Prove in Zero-Mathlib Lean 4 (ALL Core Results from Round 2!)
Organize cleanly into modular files (`HallGrassmannian/*.lean`) with rational (`Rat`) exact algebra (zero floats, zero axioms, zero calculus!):

1. **Module 1 (`CoreRatMatrix.lean` / `QuadraticForms.lean`):**
   - Finite-dimensional exact rational vector/matrix algebra (`Fin m -> Fin n -> Rat`), inner products, Frobenius norms, Cauchy-Schwarz, Rayleigh/spectral-norm bounds via exact rational inequalities (`(x^T W y)^2 <= lambda^2 * ||x||^2 * ||y||^2`), positive semidefinite / Loewner order (`isPSD`, `isPD`), and exact block-decomposition helpers.

2. **Module 2 (`RankOneOddsWall.lean` — `HO-1` Scalar Odds-Ratio Wall, Primal Hellinger Descent & Universal Connected Weak-Hall Uniqueness):**
   - **Universal Rank-1 Odds-Ratio Wall (ALL `m, n`, ALL `u, v`, ALL masks `Omega`, ALL signed `Y`):**
     For ANY `Y` supported on `Omega` with `Y v = u` and `Y^T u = v`, and ANY cut `(S, T = N_Omega(S))` with `a = u^2(S) in (0,1)`, `b = v^2(T) in (0,1)`, the exact orthogonal test vectors `x_perp = u|_S - a u`, `y_perp = v|_T - b v` satisfy:
     `||x_perp||^2 = a(1-a)`, `||y_perp||^2 = b(1-b)`, `x_perp^T (Y - u v^T) y_perp = a(1-b)`,
     hence **`(x_perp^T W y_perp)^2 / (||x_perp||^2 ||y_perp||^2) = (a(1-b)) / ((1-a)b)`** (`> 1` iff `a > b`, `= 1` iff `a = b`)!
   - **Exact Primal Hellinger Quadratic & Strict Descent when `a > b`:**
     Formalize the `2 x 2` reduced singular-value / trace-norm identity for `M(t) = u v^T - t u|_S v|_{T^c}^T` (including the exact `|t|` determinant term and exact rational witness proving strictly lower nuclear norm whenever `a > b`, plus exact tight-cut `a = b` negative-step formula `a(1-a)(t^2 - 4t)`!).
   - **Universal Connected Weak-Hall Uniqueness (`HO-1` — ALL `m, n`, ALL positive `u, v`, ARBITRARY unobserved perturbations `H`!):**
     Formalize Round 2's airtight equality-case proof showing that if `Omega` is connected and admits a nonnegative routing `Z >= 0` on `Omega` (Weak Hall!), then ANY unobserved perturbation `H` (`H_Omega = 0`) preserving the nuclear norm (`||M + H||_* <= ||M||_*`, formalized cleanly via dual subgradient pairing / block-equality / trace-norm lower bound from Round 2 §1!) MUST satisfy `H = 0`!

3. **Module 3 (`TightCutLattice.lean` — `HO-2` Distributive Lattice & Signed Crossing Cycle Criterion):**
   - Prove tight cuts (`u^2(S) = v^2(N_Omega(S))`) are closed under union and intersection (distributive lattice via submodularity of `v^2(N_Omega(S))`).
   - Prove the exact crossing-block criterion: when `Y` is a weak dual certificate (`||W||_{op} <= 1`) on a tight cut `(S, T)`, Cauchy-Schwarz saturation pins `W y_perp = x_perp` and `W^T x_perp = y_perp`; formalize Round 2's cycle criterion for nonzero signed crossings PLUS both minimal witnesses (the weighted `3 x 3` witness AND the uniform `4 x 4` `eps = 1/2` witness)!

4. **Module 4 (`SignedAcceleration.lean` — `HO-3` Signed-vs-Positive Spectral Gap & `K_{1,d}^+` Parity Theorem):**
   - **Minimal `3 x 3` Weighted Star (`p = 1/9`):** exact certificate proving `sigma_2^* <= 4/5 = rho_odds` (with negative hub loop `Z_{11}^* = -1/15`) vs **exact dual lower bound** proving `sigma_2^+ >= 7/8` for EVERY nonnegative routing `Z >= 0` (`4/5 < 7/8`, exact `3/40` separation!), plus threshold `p_c = 1/3`!
   - **Asymmetric Non-Symmetric `3 x 3` `(3,3,3)/(1,4,4)`:** exact algebraic certificates for BOTH `sigma_2^*` (`(6*sqrt(3)-2)/13`, rational witness `t = -1/17` giving squared norm `121/289`) AND `sigma_2^+` (`5/(4*sqrt(3))`), proving strict triple separation `sqrt(2/5) < sigma_2^* < sigma_2^+` via exact squared rational inequalities!
   - **ALL-`d` (`d >= 3`) Uniform `K_{1,d}^+` Theorem:** prove for EVERY `d >= 3` that the exact signed optimum is `d/(d+2)`, the exact nonnegative optimum is `(d-1)/d` (`d/(d+2) < (d-1)/d`), even `d` saturates the Odds-Ratio Wall, and odd `d` gives strict triple separation `rho_odds < d/(d+2) < (d-1)/d`!

5. **Module 5 (`BibdConverse.lean` — `HO-4` Symmetric BIBD Saturation & Signed-Weight Converse):**
   - Prove that EVERY symmetric `(v, k, lam)`-BIBD incidence matrix `A` satisfies `sigma_2(A/k)^2 = (k - lam)/k^2 = (v - k)/((v - 1)k)` = exact single-vertex Odds-Ratio Wall (0 gap!).
   - **Prove Round 2's Signed-Weight Converse:** For ANY `k`-regular bipartite graph on `(v, v)` (`1 < k < v`) whose optimal (possibly **SIGNED**!) dual certificate `Y` saturates the single-vertex Odds-Ratio Wall `||Y - (1/v) J||_{op}^2 <= (v - k)/((v - 1)k)`, `Y` MUST have uniform weights `1/k` on all edges of `Omega` AND the incidence matrix MUST satisfy the symmetric BIBD Gram identity `A A^T = (k - lam) I + lam J`!
   - Include concrete verified instances (`K_{m,m} - M`, Fano/Heawood `PG(2,2)` `(7,3,1)`, and `C_8` strict gap `1/2 > 1/3`)!

6. **Module 6 (`GrassmannianRankRWall.lean` — `HO-5` Universal Noncommuting Rank-`r` Odds-Ratio Wall & Inverse-Free Descent):**
   - **Universal Noncommuting Rank-`r` Grassmannian Wall (ALL `m, n, r`, ALL orthonormal frames `U, V`, ALL masks `Omega`, ALL cuts `(S, T = N_Omega(S))`, ALL signed `Y`):**
     Prove from scratch in exact rational algebra: for any `Y` supported on `Omega` with `Y V = U` and `U^T Y = V^T`, and any vectors `c, d in Rat^r`, setting `x_perp = P_S U c - U A_S c` and `y_perp = P_T V d - V B_T d`:
     - `||x_perp||^2 = c^T A_S (I - A_S) c`
     - `||y_perp||^2 = d^T B_T (I - B_T) d`
     - `x_perp^T (Y - U V^T) y_perp = c^T A_S (I - B_T) d`
     - Hence the generalized Rayleigh/odds-ratio inequality (`(c^T A_S (I - B_T) d)^2 <= ||W||_{op}^2 * (c^T A_S(I - A_S) c) * (d^T B_T(I - B_T) d)`), the exact resolvent identity `(I - B) (Odds(B) - Odds(A)) (I - A) = B - A` (in inverse-free polynomial form too!), and **Necessity of Weak/Strict Loewner Matrix Hall (`A_S <= B_T` / `A_S < B_T`)**!
   - **Round 2's Universal Inverse-Free Rank-1 Primal Descent Identity (`HO-5`):**
     Prove the exact algebraic identity for EVERY violating vector `z` (`z^T (A_S - B_T) z > 0`): using the same `z` in both restricted frame factors gives exact twice-gain minus squared-cost **`= z^T (A_S - B_T) z + ||(A_S - B_T) z||^2 > 0`**, certifying a strictly lower factor-norm (hence strictly lower nuclear norm!) with ZERO matrix inverses!

7. **Module 7 (`RankTwoObstructions.lean` — `HO-6` Exact Pure-`Q` Kills of Strict Loewner Matrix Hall at Rank 2 & Perron-Frobenius Mandatory Negativity):**
   - **Minimal `3 x 4` Rank-2 Two-Hole Counterexample (Round 2 §6.3 — CROWN JEWEL!):**
     1. Exact rational/scaled orthonormal rank-2 frames `(U, V)` on `3 x 4` with `10` observed entries (ONLY `2` holes!).
     2. Exhaustive Lean kernel proof that **EVERY** proper cut satisfies Strict Loewner Matrix Hall with exact wall `<= 3/4 < 1`!
     3. Exact algebraic proof that the minimum squared dual norm over ALL `Y` supported on the mask is **EXACTLY `9/8 > 1`** (both exact lower bound `>= 9/8` for EVERY `Y` AND exact attaining `Y^*` with `||W^*||_{op}^2 = 9/8`)!
     4. Explicit rational alternate rank-2 factorization `(L, R)` matching all `10` observed entries with exact factor-norm cost **`307147 / 153600 < 2 = ||M||_*`**, proving unconditionally that `M` is NOT even a nuclear-norm minimizer despite Strict Loewner Hall (`<= 3/4`) on EVERY cut!
   - **Minimal Square `4 x 4` Rank-2 Counterexamples (Round 2 §6.2):**
     Formalize the `3`-regular `4 x 4` mask (exact minimum dual norm `31/25 > 1`) and/or `14`-observation `4 x 4` witness, PLUS the `6 x 6` `Circ6(0,1,2,3)` variational certificate (`169474583496739644 / 135395056062845371 > 5/4 > 1`)!
   - **Perron-Frobenius Mandatory Negativity at Rank `r >= 2`:**
     Formalize the clean elementary theorem (no analytic Perron-Frobenius needed — just strict positivity of `Y` + orthogonality `Y v_2 = u_2` / sign change!) proving when a nonnegative dual certificate is algebraically impossible at `r >= 2`!

## Prose, Hygiene & PR Shipping Rules
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `README.md` and the PR body:
  - Plain-English, first-principles explanation FIRST, followed by exact theorem map & verification receipts.
  - ZERO em dashes (`—`), ZERO internal IDs (`Strike *`, `Round *`, `Wave *`, `LPI-*`, `SOP-*`, `HO-1`..`HO-6` -> use descriptive English names!), ZERO `/home/<user>` paths, ZERO tool/model/CLI attribution in commit messages, README, code comments, or PR body!
  - Honest scope note mentioning prior literature overlap (Haemers, Alon-Chung, Xiao-Boyd, Cosse-Demanet, Capponi-Stojnic eqs 17-19/27) without hype.
- Push branch `feat/hall-operator-grassmannian-wall-lean` and open a clean PR to **`Foundation-0/quotient-lp-bounds`** via `gh pr create`. Confirm `OPEN, MERGEABLE` and check CI status!
- Delete `/tmp/wt_strike17_hall_grassmannian_lean` (and any fresh-clone temp dir) after verifying remote commit!
- Write compact summary (`<= 30L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike17_hall_completion/lean_opus/SUMMARY_STRIKE17_LEAN.md`.
