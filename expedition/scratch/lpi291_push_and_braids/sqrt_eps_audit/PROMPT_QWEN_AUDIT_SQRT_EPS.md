# Independent Cross-Family Audit: Square-Root Edit-Distance Stability Proof (`ed(G) = O_n(eps^{1/2} N^2)`)

Perform a **hostile, line-by-line mathematical audit** of a candidate proof claiming to upgrade the near-equality edit-distance stability bound for graphs of odd girth `>= n` (`n = 7` and `n = 9`) from `O_n(eps^{1/3} N^2)` to **`O_n(eps^{1/2} N^2)`**.

## Context & Proved Baseline Input
Already proved & certified (do NOT re-prove this baseline; take it as the given Theorem 3):
- Let `n in {7, 9}` and let `G` be an `N`-vertex graph with odd girth `>= n` and `D_2(G) = (1 - eps) N^2 / n^2` (`eps >= 0`), where `D_2(G)` is the minimum number of edges whose deletion makes `G` bipartite.
- Theorem 3 (already proved with exact rational certificates):
  `(1/N) * sum_{v in V(G)} (deg_G(v)/N - 2/n)^2 <= M_n * eps`
  with `M_7 = 650` and `M_9 = 2942`.
- At `eps = 0`, `G` is a balanced blow-up of `C_n` (class sizes `N/n`, requiring `n | N`), so `ed(G) = 0`.
- Here `ed(G)` denotes the minimum number of edge additions/deletions required to turn `G` into a balanced blow-up of `C_n` (with `n` independent classes whose sizes differ by at most `1`, and complete bipartite graphs between consecutive classes around `C_n`).

## Candidate Proof to Audit Line by Line
> Set `h = n * sqrt(2 M_n eps)`.
> - Case 0 (`eps = 0`): `ed(G) = 0`.
> - Case 1 (`h > 1/(2 n^2)`): Since `ed(G) <= N^2/2` (changing at most half of all pairs, or wait — check if `ed(G) <= N^2/2` ALWAYS holds for EVERY graph `G`, including small `N`!!), we get `ed(G) <= N^2/2 < n^2 h N^2`.
> - Case 2 (`eps > 0` and `h <= 1/(2 n^2)`):
>   1. **Chebyshev deletion to find a shortest `n`-cycle:** Let `B = {v in V(G) : |deg_G(v)/N - 2/n| > h}`. By Chebyshev's inequality applied to Theorem 3, `|B| / N <= (M_n eps) / h^2 = 1 / (2 n^2)`. Let `H = G - B`.
>   2. **Why `H` is non-bipartite and has a shortest odd cycle of length `n`:**
>      - If `H` were bipartite, deleting all edges incident to `B` makes `G` bipartite, so `D_2(G) <= |B| * N <= N^2 / (2 n^2)`. Since `h <= 1/(2 n^2)` implies `eps <= 1 / (8 M_n n^6) < 1/2`, we have `D_2(G) = (1 - eps) N^2 / n^2 > N^2 / (2 n^2)`, contradiction!
>      - Every vertex `v in H` has `deg_H(v) >= deg_G(v) - |B| >= (2/n - h - 1/(2 n^2)) N >= (2/n - 1/n^2) N`.
>      - Let `C` be a shortest odd cycle in `H`, of length `ell >= n`. Every vertex in `H` has at most `2` neighbors on `C` (check this claim!! Is it true for a shortest odd cycle of length `ell`, including vertices ON `C`?!). Summing `deg_H(u)` over `u in C` gives `ell * (2/n - 1/n^2) N <= 2 |H| <= 2 N`, hence `ell <= 2 / (2/n - 1/n^2) = n / (1 - 1/(2n)) < n + 1` (for `n >= 2`), so `ell = n`!
>   3. **Count BACK in `G` around this `n`-cycle `C`:**
>      - Since `C` lies in `H = G - B`, every vertex `u in C` satisfies `|deg_G(u) - 2N/n| <= h N`.
>      - Since `G` has odd girth `>= n`, `C` is a shortest odd cycle in `G` as well, so EVERY vertex `v in V(G)` has at most `2` neighbors on `C` (CHECK THIS CAREFULLY!!).
>      - Let `E = {v in V(G) : |N_G(v) cap C| <= 1}` be the vertices lacking two neighbors on `C`. Summing `deg_G(u)` over `u in C`:
>        `2 N - |E| >= sum_{u in C} deg_G(u) >= n (2/n - h) N = 2 N - n h N`, hence `|E| <= n h N`! (CHECK THIS INEQUALITY!!)
>      - Every vertex `v in V(G) \ E` has EXACTLY `2` neighbors on `C`. Because `G` has odd girth `>= n`, those two neighbors MUST be at distance `2` along `C` (CHECK THIS!! Could they be at distance `4` when `n = 9`?! WAIT A SECOND — CHECK `n = 7` AND `n = 9`!! If `n = 9` and `v` is adjacent to vertices `0` and `4` on `C_9`, `0 - v - 4 - 5 - 6 - 7 - 8 - 0` is a `7`-cycle — ODD AND SHORTER THAN `9`!! What about `0` and `3`? `0 - v - 3 - 2 - 1 - 0` is a `5`-cycle!! Check ALL pairs `(0, d)` on `C_7` and `C_9`!).
>      - This partitions `V(G) \ E` into `n` classes `A_0, ..., A_{n-1}` (vertices with the same pair of neighbors `{c_{i-1}, c_{i+1}}` on `C`), and odd girth `>= n` forbids any edge within `A_i` or between non-consecutive `A_i, A_j` (CHECK THIS FOR BOTH `n = 7` AND `n = 9`!!).
>   4. **Class sizes & moving vertices:**
>      - Let `q_i = |A_{i-1}| + |A_{i+1}|`. Since `c_i in A_i` sees ONLY `A_{i-1} cup A_{i+1}` inside `G - E` plus at most `|E|` vertices in `E` (wait — each `v in E` has at most ONE neighbor on `C`, so `sum_i |N_G(c_i) cap E| <= |E|`!), check the claimed bound:
>        `sum_i |q_i - 2N/n| <= n h N + |E| <= 2 n h N`!
>      - From `sum_i |q_i - 2N/n| <= 2 n h N`, check whether the odd-cycle linear system `q_i = a_{i-1} + a_{i+1}` gives `|a_i - N/n| <= n h N` (check the EXACT inverse matrix L1 norm of the `C_n` adjacency matrix for `n = 7` and `n = 9`!!).
>      - Check the claimed integrality fact `sqrt(eps) N >= 1` for `eps > 0`! (WAIT: IS `sqrt(eps) N >= 1` ACTUALLY TRUE?! If `D_2(G) = (1 - eps) N^2 / n^2` and `D_2(G)` is an INTEGER, then `eps N^2 / n^2 = N^2/n^2 - D_2(G) >= 1/n^2` ONLY IF `n^2 D_2(G) < N^2`, which gives `eps N^2 >= 1` -> `sqrt(eps) N >= 1`! CHECK THIS CAREFULLY — what if `N` is not divisible by `n`? Then `N^2 - n^2 D_2(G) >= 1` STILL holds because both are integers and `D_2(G) < N^2/n^2`!! Check!)
>      - Check the rebalancing vertex-move count `<= n(n+1) h N` and missing-edge count via Cauchy-Schwarz (`sum_x |deg_G(x) - 2N/n| <= sqrt(M_n eps) N^2 <= h N^2`) and the final explicit constant:
>        `ed(G) <= [n(n+1) + (n+2)/2] * h * N^2` (and compare against Case 1 `n^2 h N^2`)!

## Required Output
Be BRUTALLY rigorous. Check EVERY SINGLE LINE, EVERY CONSTANT, EVERY EDGE CASE (small `N`, `N mod n != 0`, `n = 7` vs `n = 9`, `ed(G) <= N^2/2`, `|q_i - 2N/n|`, matrix inversion of `C_n` adjacency, double counting of edges vs half-sum, vertices in `E`, vertices on `C`).
Write:
1. `AUDIT_SQRT_EPS_STABILITY.md` (clean public prose, NO em/en dashes, NO `[REDACTED_SECRET:unix_home_path]` paths) with verdict: **`PASS`**, **`PASS_WITH_EXPLICIT_CONSTANT_FIX`** (give the exact repaired airtight constant & proof!), or **`FAIL`** (give the exact minimal counterexample/gap!).
2. `RECEIPT_SQRT_EPS_AUDIT.md` (`<=18` lines) summarizing verdict, exact verified constants `C_7, C_9` for `ed(G) <= C_n sqrt(eps) N^2` (if PASS), and any catches.
