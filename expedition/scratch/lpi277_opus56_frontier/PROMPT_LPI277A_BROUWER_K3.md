You are attacking a brand-new, genuinely open frontier problem in spectral graph theory (zero prior-art overlap; pure mathematics only):

### Target Problem: Sharp Universal Non-Split Brouwer Gap at `k = 3` (and General `k`)
For any simple graph `G` with `m(G)` edges and Laplacian eigenvalues `mu_1(G) >= mu_2(G) >= ... >= mu_n(G) = 0`, define:
`S_k(G) = sum_{i=1}^k mu_i(G)` and `gap_k(G) = m(G) + k(k+1)/2 - S_k(G)`.

Ordinary Brouwer's conjecture (`gap_k(G) >= 0` for all `G` and `k`) is known (settled for all `k` in 2026), and split graphs attain `gap_k(G) = 0` for every `k` (e.g. `K_k + E_p` / threshold graphs).
At `k = 2`, we just established the sharp universal threshold for ALL non-split simple graphs:
`inf { gap_2(G) : G non-split } = 2 - sqrt(2) ~ 0.5857864376` (strictly never attained; approached by `Q_{p,0} = C_4 + p` pendants at one vertex as `p -> infty`).

**Your Mission (Open Frontier Discovery at `k = 3` and general `k >= 3`):**
1. **Exact Extremal Family Discovery (`k = 3`, and test `k = 4, 5` too!):**
   - Remember Cooper's join invariance (`gap_k(G v K_1) = gap_k(G)` for `1 <= k <= h`? Wait: check exact join invariance of `gap_3` under `K_1` join — adding an apex vertex `K_1` increases `m` by `n`, adds eigenvalue `n+1`, and shifts all other nonzero eigenvalues by `+1`, so for `k=3` check `gap_3(G v K_1) - gap_3(G)` carefully! If `gap_3(G v K_1)` shifts or stays invariant, compute the EXACT formula!).
   - Search systematically across ALL candidate non-split extremal families for `k = 3`:
     - `C_4` + pendants (`Q_{p,0}` and multi-vertex pendants), `C_5` + pendants, `2K_2` + pendants, `K_1 v Q_{p,0}` (apex join!), `K_2 v Q_{p,0}`, `K_r v H` for small non-split `H`, `(C_4 + p pendants) v K_1`, split graphs + 1 extra edge / minus 1 edge (`K_a v (E_b + e)`, etc.), complete multipartite graphs, threshold-plus-non-split perturbations!
   - Compute exact closed-form limits `lim_{p->infty} gap_3(G_p)` (algebraic numbers via exact characteristic polynomials!) AND test small graphs up to `n = 10` (`nauty`/C++ generator or exact search) to find the TRUE candidate infimum `c_3 = inf { gap_3(G) : G non-split }`!
   - **BE BRUTALLY HONEST:** Does `c_3` equal `2 - sqrt(2)` again (via join invariance `K_1 v Q_{p,0}`!), OR is `c_3` strictly SMALLER than `2 - sqrt(2)`, OR does `c_3 = 0` (meaning non-split graphs CAN approach `gap_3 -> 0`, which would be a stunning dichotomy between `k = 2` and `k >= 3`!!)?!
2. **Falsify or Prove (`Laws 2-4`):**
   - If `c_3 = 0` (an infinite family of non-split graphs with `gap_3(G_p) -> 0` or even `gap_3(G) = 0`!): PROVE IT RIGOROUSLY with exact characteristic polynomials, Lean 4 (`0` imports, `0` sorry, `0` custom axioms) certificate, AND determine the EXACT boundary of `k` where `inf_{G non-split} gap_k(G)` is `> 0` vs `= 0` (and characterize equality cases `gap_k(G) = 0` among non-split graphs if any exist!).
   - If `c_3 > 0` (a sharp strictly positive universal constant `c_3` at `k = 3`, e.g. `2 - sqrt(2)` or another algebraic constant!): try to PROVE `gap_3(G) > c_3` (or `>= c_3`) for ALL non-split graphs using join/apex peeling + degree cutoffs + twin-class quotient + exact integer `LDL^T` Sylvester-inertia certification (`work/bfs_k3_exact.cpp`), OR isolate the exact obstruction / strongest provable theorem (e.g., exact characterization of the `K_r v Q_{p,0}` family + exact theorem for all graphs in the sharp regime)!
3. **Artifacts to Produce inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/brouwer_k3`:**
   - `BrouwerK3Sharp.lean`: zero-import, zero-sorry, zero-custom-axiom Lean 4 formalization of every exact algebraic/join/asymptotic theorem proved (check `lean BrouwerK3Sharp.lean` exits `0` with `#guard_msgs` axiom checks).
   - `verify_brouwer_k3.py`: exact `int`/`fractions.Fraction` verification script (ZERO floats, ZERO bare `assert`s, identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`).
   - `work/` C++ exact search/certifier if applicable (compiled with `g++ -O3 -std=c++20 -Wall -Wextra -Werror`).
   - `REPORT_BROUWER_K3.md`: crisp, honest mathematical report stating exact theorem(s), exact candidate/proved `c_k` for `k = 1, 2, 3, 4, ...`, exact counterexamples/families, exact verification outputs, and zero em/en dashes.

Stay strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/brouwer_k3`. Do NOT use WebSearch and do NOT list parent directories.
