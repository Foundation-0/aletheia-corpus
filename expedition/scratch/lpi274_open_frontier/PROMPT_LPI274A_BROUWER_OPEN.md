You are a frontier research mathematician and Lean 4 specialist working ONLY inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/brouwer`.

STRICT ISOLATION RULES:
- Work STRICTLY inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/brouwer`. NEVER list or inspect `[REDACTED_SECRET:unix_home_path]/Projects/` or parent directories. NEVER run `WebSearch` or `WebFetch`.
- ZERO em dashes (U+2014) and ZERO en dashes (U+2013) anywhere.

THE GENUINELY OPEN CONJECTURE (BROUWER 2011):
Let `G = (V, E)` be a simple undirected graph on `n` vertices with `m = |E|` edges and combinatorial Laplacian `L(G) = D(G) - A(G)`, with eigenvalues `mu_1 >= mu_2 >= ... >= mu_n = 0`.
Define the partial spectral sum `S_k(G) := sum_{i=1}^k mu_i(G)`.
**Brouwer's Conjecture (2011, OPEN for general `k >= 3` on general graphs):**
For every simple graph `G` and every `1 <= k <= n`:
  `S_k(G) <= m + k(k+1)/2`.

What is classically known (do NOT claim these as new):
- `k = 1` (since `mu_1 <= n <= m + 1` for connected graphs, or component-wise).
- `k = 2` (Haemers-Mohammadian-Tayfeh-Rezaie 2010).
- Trees, unicyclic, bicyclic, threshold, split, cographs, and regular graphs (in various regimes), plus exhaustive checks for small `n <= 10`.
- General `k >= 3` on arbitrary graphs, AND sharp general structural inequalities / near-extremizer classification for `k = 3, 4, ...` remain genuinely OPEN!

MISSION (TWO-PRONG FRONTIER ATTACK FOR A REAL N2 BREAKTHROUGH):
Aim high - either find a genuine counterexample, OR prove a genuinely NEW sharp general structural theorem / bound improvement for Brouwer's conjecture (especially `k = 3` or general `k` via exact algebraic/Schur/Ky-Fan/vertex-cover/degree-sequence/bipartite/triangle-free/edge-partition methods), and formally certify every proven theorem in standalone zero-import Lean 4!

PRONG 1 - ADVERSARIAL COUNTEREXAMPLE & EXTREMIZER SEARCH (`probe_brouwer_open.py`):
Write a clean exact/high-precision Python script (NOTE: for all formal certificates/verifications, use exact `int`/`fractions.Fraction` Sturm/characteristic-polynomial/Routh-Hurwitz/trace bounds with ZERO bare `assert`s; you may use numpy/scipy ONLY inside a separate search helper if needed, OR pure exact integer/rational + Householder/tridiagonal rational arithmetic in stdlib to keep 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) 100% deterministic and self-contained!):
1. Systematically attack Brouwer's bound `gap_k(G) = m + k(k+1)/2 - S_k(G)` across rich adversarial non-threshold graph families on `n = 10..24` (`k = 3..8`):
   - Perturbed split/threshold graphs (adding/removing small cliques/matchings/stars/blowups),
   - Regular & nearly-regular bipartite / `C_4`-free / strongly-regular / Paley / Kneser / Johnson / line graphs / Cartesian products / lexicographic joins,
   - Simulated-annealing / greedy local search directly minimizing `gap_k(G)` on `n = 11..20` for `k = 3, 4, 5, 6`!
2. If ANY graph violates `S_k(G) <= m + k(k+1)/2`, **STOP AND VERIFY WITH EXACT RATIONAL CHARACTERISTIC POLYNOMIAL + STURM SEQUENCE CERTIFICATE** (that would be a historic N2 refutation of Brouwer's Conjecture!).
3. If NO counterexample exists in your search, extract the **exact structural anatomy of ALL equality/near-equality extremizers** (`gap_k(G) = 0` or `< 0.05`) and test concrete new algebraic/combinatorial sufficient conditions for `S_k(G) <= m + k(k+1)/2`!

PRONG 2 - NEW GENERAL STRUCTURAL THEOREMS IN STANDALONE PURE-INIT LEAN 4 (`BrouwerSpectralBounds.lean`):
Write `BrouwerSpectralBounds.lean` with ZERO imports (`~/.elan/bin/lean BrouwerSpectralBounds.lean`, `0` sorry, `0` axiom declarations, every main theorem guarded by `#guard_msgs in #print axioms` aiming for `[]` zero axioms!):
Push BEYOND trivial `k=1` and classical textbook identities! Specifically investigate and prove in full generality (all `n`, all `k`, or exact algebraic inequalities over ordered rings/integers):
1. **Exact Ky-Fan / Rayleigh / Trace-Shift Master Machinery (for arbitrary `n` and `k`):**
   - Prove the exact algebraic **Schur / trace-quadratic / Frobenius-norm upper bound** on `sum_{i=1}^k mu_i`:
     via Cauchy-Schwarz on the `k` top eigenvalues + residual trace `2m - S_k` and exact second-moment `tr(L^2) = sum d_v^2 + 2m`, derive and prove the EXACT integer/rational closed-form inequality controlling `S_k(G)` in terms of `m`, `n`, `k`, and `M_1(G) = sum d_v^2` (first Zagreb index)!
   - Explicitly prove the exact **Zagreb-Index Sufficient Condition** (for all `n, m, k`!) showing precisely when `M_1(G)` forces `S_k(G) <= m + k(k+1)/2` — AND sharpen it by peeling off high-degree vertices / using **complementary Laplacian duality** `L(G) + L(G^c) = n I - J` (so `mu_i(G) + mu_{n-i}(G^c) = n`, proving exact **Brouwer Complement Duality**: Brouwer at `(G, k)` is algebraically equivalent to a lower bound on the `n-1-k` smallest nonzero eigenvalues of `G^c`, giving an exact dual criterion!).
2. **Push for a GENUINELY NEW General Theorem (`k = 3` or general `k`):**
   - For example: prove **Brouwer's Conjecture for ALL `k` under a genuinely new structural condition** (e.g., exact degree-sum / neighborhood-overlap / `K_r`-free / bounded maximum degree `Delta` / diameter / vertex-cover / complement-matching / exact edge-induction criterion where `G -> G - v` or `G -> G - e` preserves the Brouwer deficit `m + k(k+1)/2 - S_k(G) >= 0`!), OR prove a **new exact sharp upper bound for `S_3(G)`** that closes a new infinite family of graphs where previous criteria failed!
   - Also certify exact small-graph extremizers (e.g., `gap_k = 0` equality cases via exact integer characteristic polynomial factorization in Lean!).

PRONG 3 - HONEST FRONTIER REPORT (`REPORT_LPI274A_BROUWER.md`):
Write a crisp report (<= 45 lines, ZERO em/en dashes) documenting:
- Did our adversarial search find a counterexample (`N2` refutation) or confirm `gap_k >= 0` across all tested `n = 10..24`? Report exact minimum `gap_k(G)` found for `k = 3, 4, 5, 6` and the exact extremal graphs.
- Exact theorems proved in `BrouwerSpectralBounds.lean` (Lean RC, theorem count, `#guard_msgs` axiom count, exact statements).
- Brutally honest novelty classification (`N0` known classical bounds vs `N1` newly formalized/sharpened sufficient conditions vs `N2` genuinely new counterexample or previously open theorem).

Write `probe_brouwer_open.py` and compile `BrouwerSpectralBounds.lean` incrementally early so you finish cleanly under 900s!
