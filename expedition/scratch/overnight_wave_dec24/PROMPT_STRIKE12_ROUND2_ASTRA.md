# Strike 12 Round 2 (Astra 6.3 Adversarial Audit & Frontier Closure): The Reversible-Mixture Polytope & Irrational Rank-2 Boundary

You are Round 2 (Adversarial Verifier, Algebraic Closer, and Frontier Explorer) in a 3-model Frontier Trio (`Neon R1 -> Astra 6.3 R2 -> Opus 5.6 Lean 4 R3`) on **The Reversible-Mixture Polytope `cl(conv(R_N))` and Universal Oriented-Subgraph / Directed-k-Cycle Barrier**.

## Ground-Truth Round 1 Artifacts (READ FIRST!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike12_rev_polytope/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike12_rev_polytope/REV_POLYTOPE_THEORY_AND_WHY_PEEL.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike12_rev_polytope/verify_rev_polytope_exact_q.py`

## Your Four Mandatory Frontier Attacks (CPU-ONLY, Exact-Q / Exact Algebraic / Symbolic)

### Attack 1 (CRITICAL CLOSURE): Unconditional Algebraic Closure of `RP-4` (`alpha_max(2) = (1 + 2*sqrt(2))/7` on ALL Asymmetric `y_2 != z_2` Slices!)
Round 1 proved the supporting hyperplane `(4*sqrt(2) - 4)*x + y + z <= 2` on Region 1 and the symmetric slice `p_2 = (x, y, y)` via the exact square `2 - H = S*(S - sqrt(2))^2 / (2*D) >= 0`, and verified the asymmetric slice `y_2 != z_2` numerically (`400` restarts, `diff = -3.87e-10`).
- **Your job:** Turn `RP-4` into a **100% UNCONDITIONAL, PURELY ALGEBRAIC PROOF** (sum-of-squares / exact polynomial certificate / Sturm / exact discriminant / Lagrange-multiplier elimination over `Q(sqrt(2))`!) that for EVERY single reversible `3x3` stochastic matrix `P = D^{-1} S` (`S = S^T >= 0`, `d_i > 0`) and EVERY convex combination `w P_1 + (1 - w) P_2 = alpha C_3 + (1 - alpha) C_3^T` (`0 <= w <= 1`), we MUST have **`alpha <= (1 + 2*sqrt(2))/7`** — OR, if a genuinely asymmetric pair `(P_1, P_2)` BREAKS `(1 + 2*sqrt(2))/7`, FIND IT EXPLICITLY!
- **Key requirement for Round 3 (Zero-Mathlib Lean 4):** Make the algebraic proof **elementary and directly formalizable over `Q` / `Q(sqrt(2))`** (e.g., an explicit non-negative rational-coefficient sum-of-squares identity `D(x) * (2 - H(x)) = sum c_i q_i(x)^2`, or exact bilinear/AM-GM/Cauchy-Schwarz inequality in the edge weights `a, b, c >= 0` of `S`!). Check whether eliminating `(x, y, z)` directly in terms of the symmetric edge weights `S_1, S_2` (where `S_{12}, S_{13}, S_{23} >= 0` and `S_{ii} >= 0`!) makes the inequality a 5-line exact SOS polynomial in `(a, b, c, d_1, d_2, d_3)`!!

### Attack 2 (FRONTIER BREAKTHROUGH TARGET): Attack `Conjecture RP-AllN` at `N = 5` (`F_5` vs `T_5` vs `cl(conv(R_5))`)!
Round 1 proved `F_3 = cl(conv(R_3)) = T_3 = C_3` and `F_4 = cl(conv(R_4)) = T_4 < C_4` (via `x^*` with strong 4-tournament sum `15/4 > 3`, and 296/296 exact-Fraction Double Description rays), and saw `0/5,000+` fractional vertices in `T_5, T_6, T_7`.
- **Your job:** Push HARD in BOTH directions at `N = 5` (without repeating the already-refuted `Q_N` lifted polytope or submodular `g(u)` traps!):
  1. **Targeted Fractional-Vertex Hunt in `T_5`:** Don't just use random objectives! Construct adversarial fractional candidates in `T_5` via (a) non-bipartite / Petersen-like / tournament-automorphism-invariant fractional matrices on 5 vertices (`C_5` cyclic shifts, regular tournaments on 5 vertices with uniform edge weight `4/10`? Wait: on `K_5`, a regular tournament has 10 edges; `sum <= 4` gives `e <= 2/5`! Check `2/5` on a regular 5-tournament + `1/5` on reverse edges or `3/5` on a 5-cycle + `1/5` on chords!), (b) LP extreme-point search with sparse/combinatorial/tournament-facet-tight objectives (`scipy`/`highs` or pure-Python simplex + exact `Fraction` vertex reconstruction!).
  2. **Structural Proof Probe if `T_5` IS Integral:** Look closely at WHY `T_N` might be integral for ALL `N`:
     - Recall `T_N = { P >= 0 : P 1 = 1, max(P_{ij}, P_{ji}) in P_forest(K_N) }` — wait! Is `P in T_N` equivalent to `P` being dominated by a convex combination of **functional digraphs whose underlying undirected graph is a forest (each component is a tree with a root self-loop OR a 2-cycle!)**?!
     - Test the **Direct Edmonds Polymatroid / Orientation-Splitting Theorem**: given ANY `P in T_N`, let `x_{ij} = max(P_{ij}, P_{ji}) in P_forest(K_N)`. Since `P_forest(K_N)` IS integral (Edmonds 1971!), `x = sum_t lambda_t 1_{E_t}` is a convex combination of forests `E_t`! Can you split the directed mass `(P_{ij}, P_{ji})` along that decomposition into **arborescences / rooted trees + 2-cycles** (i.e. vertices of `F_N`)?! Wait: check `sum_j P_{ij} = 1`! The row-sum constraint `sum_j P_{ij} = 1` couples the orientations across edges incident to vertex `i`! Does that row-sum constraint create a **fractional vertex at `N = 5`** (via a bipartite/matching-plus-forest obstruction!) OR is there an **exact matroid-intersection / network-flow integrality proof for ALL `N`**?!
     - THIS IS HUGE: settling `N = 5` (either finding the FIRST fractional vertex separating `F_5 < T_5`, OR proving `F_N = T_N` for ALL `N` via matroid intersection / Edmonds + Hoffman-Kruskal / network flow!) would be a genuinely landmark theorem!

### Attack 3: Generalize `RP-4` to `C_4` (and `C_k`) — What is `alpha_max(2)` on the Balanced 4-Cycle `M_4(alpha) = alpha C_4 + (1 - alpha) C_4^T`?
- Compute the EXACT value of `alpha_max(1)`, `alpha_max(2)`, `alpha_max(3)`, `alpha_sup(infty)` on `M_4(alpha) = alpha C_4 + (1 - alpha) C_4^T`!
- We already know `alpha_max(1) = 1/2` (from `quotient-lp-bounds#25` two-term ceiling `1/2`!) and `alpha_sup(infty) = 3/4` (`1 - 1/4` from `RP-1` / `RP-5`!).
- What is the EXACT algebraic number `alpha_max(2)` on `C_4`?! Does `m = 2` beat `1/2` on `C_4`, what is its minimal polynomial, AND what is the smallest `m` that reaches `3/4` on `C_4` (is `alpha_sup(4) = 3/4` or does `m = 3` already reach `3/4` or strictly `< 3/4`)?!
- Check `M_k(alpha) = alpha C_k + (1 - alpha) C_k^T` for `k = 3, 4, 5` to discover the general law of `alpha_max(m; C_k)`!

### Attack 4: Independent Adversarial Audit of Round 1 (`122/122` Checks) + Lean 4 Blueprint Tightening
- Independently re-verify Round 1's `verify_rev_polytope_exact_q.py` (R4 3-mode `-I -B`, `-I -O -B`, `-I -B -W error`, zero shared code sanity checks on `RP-1..RP-5`).
- Check every claim in Round 1's `REV_POLYTOPE_THEORY_AND_WHY_PEEL.md` for hidden edge cases (e.g., `d_i = 0` boundary, degenerate zero rows, `S >= 0` vs `S > 0` strictness, `N = 2` edge case, `RP-5` strict `< 1 - 1/k` vs `<= 1 - 1/k` for nonnegative vs strictly positive `S_h`).
- Produce a **ZERO-GAP Exact-Q Verifier** (`verify_strike12_round2_exact_q.py`, pure stdlib `fractions.Fraction` + `int`, 0 bare asserts, 0 floats, R4 3-mode verified) AND a **crystal-clear Round 3 Zero-Mathlib Lean 4 Blueprint** (`ROUND2_AUDIT_AND_LEAN_BLUEPRINT.md`) ready to hand straight to Opus 5.6!

## Required Outputs
Save all outputs in your working directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike12_rev_polytope/round2_astra/`:
1. `verify_strike12_round2_exact_q.py` (R4 3-mode PASS, 0 bare asserts, 0 floats, planted faults caught)
2. `ROUND2_AUDIT_AND_LEAN_BLUEPRINT.md` (complete proofs of Attacks 1-4 + exact Lean 4 module plan)
3. `SUMMARY_STRIKE12_ROUND2.md` (<= 35 lines: exact verdict on Attack 1 asymmetric SOS closure, Attack 2 `N = 5` `F_5` vs `T_5` breakthrough/counterexample, Attack 3 `C_4`/`C_5` exact `alpha_max(2)` law, Attack 4 audit fixes, R4 SHA-256 receipt, and Round 3 Lean readiness).

Strict rules: CPU-ONLY (do NOT touch the GPU!). Do NOT push any git branches or PRs yet (Round 3 Opus 5.6 will ship the unified Lean 4 + Python certificate PR to `Foundation-0/quotient-lp-bounds`).
