You are attacking a famous, genuinely open frontier conjecture in spectral graph theory (pure mathematics only):

### Target Problem: Elphick-Farber-Goldberg-Wocjan (2016) Positive Square Energy Conjecture (`s^+(G)` / `s^-(G)`)
For any connected simple graph `G` on `n` vertices with adjacency eigenvalues `lambda_1 >= lambda_2 >= ... >= lambda_n`, define the positive and negative square energies:
`s^+(G) = sum_{lambda_i > 0} lambda_i^2`, `s^-(G) = sum_{lambda_i < 0} lambda_i^2` (note `s^+(G) + s^-(G) = 2 m(G)`).

**Famous Open Conjecture (Elphick, Farber, Goldberg, Wocjan 2016, *Linear Algebra Appl.* 494:108-115; still OPEN for general connected graphs as of 2026!):**
For every connected simple graph `G` on `n` vertices:
`min(s^+(G), s^-(G)) >= n - 1`
(equality holds for complete bipartite graphs `K_{a,b}` where `s^+ = s^- = a*b >= n - 1` for trees `K_{1,n-1}` and stars, and for `K_n` where `s^- = n - 1` and `s^+ = (n-1)^2`).

Recent partial progress (Abiad et al. 2024/2025, Elphick-Linz 2024): proved for bipartite graphs, regular graphs (except possibly some small/specific cases), graphs with `lambda_2 <= 0`, `m >= ...`, etc., while the general conjecture — especially `s^-(G) >= n - 1` for non-bipartite graphs with few negative eigenvalues and `s^+(G) >= n - 1` for graphs with few positive eigenvalues — remains OPEN!
Also closely connected open sibling conjecture: **Bollobas-Nikiforov (2007)** `lambda_1^2 + lambda_2^2 <= 2 (1 - 1/omega(G)) m(G)` (open for general clique number `omega >= 3`; `omega = 2` triangle-free case proved by Lin-Ning-Wu 2021!).

### Your Mission (Pure Frontier Breakthrough Attack)
1. **Adversarial Counterexample Hunt FIRST (Fast C++ Search + Structural Perturbations):**
   - Can `s^+(G) < n - 1` or `s^-(G) < n - 1` EVER occur on ANY connected graph?
   - Run targeted fast C++ optimization/search (twin-class quotients, blowups of small graphs with huge cliques + sparse tails, strongly regular / Paley / split / threshold / windmill / pineapple / cone-over-blowup graphs, simulated annealing / tabued local search on weighted blowups `H(w_1,...,w_k)`) searching aggressively for:
     (a) ANY counterexample to `s^+(G) >= n - 1` or `s^-(G) >= n - 1`, OR
     (b) ANY connected graph with `min(s^+, s^-) / (n - 1)` dangerously close to `1` (identifying ALL near-extremal families beyond `K_n` and `K_{1,n-1}`!), OR
     (c) ANY counterexample to the **weighted / blowup** or **Bollobas-Nikiforov `omega >= 3`** (`lambda_1^2 + lambda_2^2 <= 2(1 - 1/omega)m`) conjecture!
2. **Exact Structural & Algebraic Proof Breakthrough:**
   - If you find a **counterexample** to ANY of these open conjectures: certify it in **exact zero-float integer/rational arithmetic** (`fractions.Fraction` + symmetric integer `LDL^T` Sylvester-inertia / Sturm / trace bounds) AND formalize the certificate in zero-import, zero-sorry Lean 4!
   - If NO counterexample exists, push for a **genuine new provable theorem (`N2` candidate!)** closing a major open regime of `s^+(G) >= n - 1` or `s^-(G) >= n - 1` (for example:
     - Exact sharp characterization of `s^-(G) >= n - 1` for ALL graphs with bounded positive inertia `n_+(G) <= 2` or `n_+(G) <= 3` or ALL chordal / split / threshold / cograph / bounded-twin-width / `P_4`-free / `2K_2`-free graphs!
     - OR a new exact **Schur-complement / Cauchy-interlacing / trace-rank inequality** proving `s^-(G) >= n - 1` or `s^+(G) >= n - 1` for a large genuinely open class!
     - OR resolving the exact **weighted blowup / Motzkin-Straus continuous relaxation** of `s^+(G)/(n-1)` and `s^-(G)/(n-1)` — proving whether the continuous blowup infimum is `1` or strictly `< 1`!! Wait: if the continuous blowup infimum is strictly `< 1`, THAT INSTANTLY CONSTRUCTS A FINITE COUNTEREXAMPLE TO ELPHICK-FARBER-GOLDBERG-WOCJAN!! Check the continuous blowup problem `inf_w s^-(H(w)) / sum w_i` IMMEDIATELY — that's a massive lever!).
3. **Artifacts to Produce inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/pos_sq_energy`:**
   - `work/` C++ exact blowup & graph search code (compiled `-O3 -std=c++20 -Wall -Wextra -Werror`).
   - `SquareEnergyBounds.lean`: zero-import, zero-sorry, zero-custom-axiom Lean 4 formalization of every exact algebraic/structural theorem or counterexample certificate proved (`lean SquareEnergyBounds.lean` exits `0` with `#guard_msgs`).
   - `verify_square_energy.py`: exact `int`/`fractions.Fraction` verifier (ZERO floats, ZERO bare `assert`s, 3-mode R4 parity `-I -B`, `-I -O -B`, `-I -B -W error`).
   - `REPORT_SQUARE_ENERGY.md`: brutally honest report separating verified exact theorems/counterexamples from numerical search bounds, zero em/en dashes.

Stay strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/pos_sq_energy`. Do NOT use WebSearch and do NOT list parent directories.
