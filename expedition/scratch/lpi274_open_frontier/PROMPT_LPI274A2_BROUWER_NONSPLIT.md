You are a frontier spectral graph theorist and Lean 4 specialist working ONLY inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/brouwer`.

STRICT ISOLATION RULES:
- Work STRICTLY inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/brouwer`. NEVER list or inspect `[REDACTED_SECRET:unix_home_path]/Projects/` or parent directories. NEVER run `WebSearch` or `WebFetch`.
- ZERO em dashes (U+2014) and ZERO en dashes (U+2013) anywhere.

CONTEXT (BUILDING DIRECTLY ON YOUR VERIFIED `LPI-274A` DISCOVERY):
In your previous run (`BrouwerSpectralBounds.lean` + `probe_brouwer_open.py`), 107M annealing moves found:
- Every graph with Brouwer gap `< 0.05` was a split graph (threshold graphs achieve `0`).
- Every non-split minimizer across `n - k >= 7` matched `K_{k-2} join (C_4 + p pendants at one vertex)`, approaching `2 - sqrt(2) = 0.5857864...` from above!
- You proved `hub_peeling`, `hub_recursion`, `brouwer_k_hubs` (requiring `d_a >= (k+1)(k+2D)`), and `brouwer_high_degree_cover` in Lean 4 (with 19/20 guards using `[propext, Classical.choice, Quot.sound]` from `grind`).

MISSION (THREE SURGICAL GOALS - AIM FOR A GENUINELY PUBLISHABLE `N2` RESULT!):

GOAL 1 - ADVERSARIALLY TRY TO FALSIFY THE `2 - sqrt(2)` NON-SPLIT GAP CONJECTURE (`test_nonsplit_gap.py`):
Remember Földes-Hammer (1977): a graph is **split** iff it contains NO induced `2 K_2`, `C_4`, or `C_5`!
Test ALL THREE minimal non-split obstructions (`2 K_2`, `C_4`, `C_5`) AND all their joins/blowups/pendant attachments:
- Specifically compute EXACT rational characteristic polynomials + exact root enclosures for:
  1. `K_{k-2} join (2 K_2 + p pendants)` (all attachment patterns: pendants on 1 vertex, 2 endpoints of one edge, 2 non-adjacent vertices, all 4 vertices, isolated vertices, stars, cliques!),
  2. `K_{k-2} join (C_5 + p pendants)` (all attachment patterns!),
  3. `K_{k-2} join (C_4 + p pendants)` (all attachment patterns + two adjacent/opposite vertices + multiple hubs!),
  4. `K_a join (H + K_b)` / `K_a join (H + p K_1)` where `H in {2 K_2, C_4, C_5, P_5, K_{2,3}, C_6, K_3 + K_2}` for `k = 2, 3, 4, 5, 6`, `p = 0..200`!
  5. Also run targeted C simulated annealing specifically seeded with `2 K_2`-containing and `C_5`-containing non-split graphs on `n = 8..28`, `k = 2..8`!
- **CRITICAL QUESTION:** Does `2 K_2` (e.g., `K_{k-2} join (2 K_2 + p K_1)` or `2 K_2 + p pendants`!) **BEAT `2 - sqrt(2)`**?! Wait: think about `2 K_2`!! On `n = 4`, `2 K_2` has eigenvalues `2, 2, 0, 0`, `m = 2`: at `k = 2`, `S_2 = 4`, `m + 3 = 5`, `gap = 1`; what about `K_1 join (2 K_2 + p K_1)`?! At `k = 2`: eigenvalues of `K_1 join (2 K_2 + p K_1)` are `n`, `3, 3, 1, ..., 1, 0` -> `m = 2 + (p+4) = p+6`, `n = p+5`, `S_2 = (p+5) + 3 = p+8`, `m + 3 = p+9`, `gap = 1`! What about attaching pendants to ONE vertex of `2 K_2`? Or `K_{k-2} join (2 K_2 with a star)`? Or `K_a join (K_2 + K_2 + ...)`?! TEST EVERY SINGLE ONE RIGOROUSLY!!
- Either FIND a genuine non-split family with `gap_k < 2 - sqrt(2)` (report exact algebraic limit!) OR certify that `2 - sqrt(2)` survives every `2 K_2`, `C_4`, `C_5` obstruction family AND derive the exact closed-form minimal limit across all three Földes-Hammer obstructions!
- Make `test_nonsplit_gap.py` exact (`int`/`Fraction` certificates, `0` floats, `0` bare asserts, 3-mode R4 byte-identical).

GOAL 2 - PROVE THE EXACT ANALYTIC LIMIT + DRAMATICALLY SHARPEN `hub_peeling` IN ZERO-AXIOM LEAN 4 (`BrouwerSharpBounds.lean`):
Write a clean standalone zero-import Lean 4 file `BrouwerSharpBounds.lean` (`~/.elan/bin/lean BrouwerSharpBounds.lean`, `0` sorry, `0` imports, AVOID `grind` so every main theorem uses `[]` or `[propext]` ONLY — ZERO `Classical.choice`!):
1. **Exact Analytic Formula for the `C_4 + p`-Pendant Family (all `k >= 2`, all `p >= 1`):**
   - Prove the exact integer characteristic polynomial factorization of `L(K_{k-2} join (C_4 + p pendants))` (its nontrivial factor is a **cubic** or **quadratic** in `mu`!), and prove algebraically for ALL `p >= 1` and ALL `k >= 2` that its Brouwer gap is STRICTLY greater than `2 - sqrt(2)` (i.e., `gap_k(p)^2` or rational polynomial witness showing `gap_k(p) > 2 - sqrt(2)` AND `gap_k(p) -> 2 - sqrt(2)` as `p -> infinity` with explicit `O(1/p)` rate!).
   - If Goal 1 finds an even smaller non-split family, prove THAT family's exact characteristic polynomial & limit too!
2. **SHARPEN `hub_peeling` & `brouwer_k_hubs` (REAL THEOREM UPGRADE!):**
   - Look at why `brouwer_k_hubs` previously needed `(k+1)(k+2D)` neighbors: can you tighten the quadratic `k^2 + 2kD` requirement down to a **SHARPER** explicit bound (e.g., by tighter Cauchy-Schwarz / Rayleigh decomposition / keeping exact `-e(B)` and `d_a` terms without crude slack)?
   - AND prove a **NEW general class theorem** (e.g., exact characterization of when `K_1 join H` satisfies Brouwer at `k` in terms of `H` at `k - 1`, proving **Exact Join-Induction Theorem**: if `H` satisfies Brouwer at `k - 1` with `|V(H)| = n - 1`, wait — `L(K_1 join H)` has eigenvalues `n` and `mu_i(H) + 1`, so `S_k(K_1 join H) = n + S_{k-1}(H) + (k - 1)`, while `m(K_1 join H) = m(H) + (n - 1)` and `k(k+1)/2 = (k-1)k/2 + k`!!
   - **WHOA!! STOP AND DO THAT ALGEBRA RIGHT NOW!!**
     - `S_k(K_1 join H) = n + S_{k-1}(H) + (k - 1)`
     - `m(K_1 join H) + k(k+1)/2 = (m(H) + n - 1) + (k-1)k/2 + k = n + m(H) + (k-1)k/2 + (k - 1)`!!
     - **THE `n` AND `(k - 1)` CANCEL IDENTICALLY!!**
     - **`gap_k(K_1 join H) == gap_{k-1}(H)` EXACTLY FOR EVERY GRAPH `H` AND EVERY `k >= 2`!!**
     - WAIT A SECOND!! CHECK THAT!!
       - `gap_k(K_1 join H) = (m(H) + n - 1 + k(k+1)/2) - (n + S_{k-1}(H) + k - 1)`
       - `= m(H) + k(k+1)/2 - k - S_{k-1}(H) = m(H) + (k-1)k/2 - S_{k-1}(H) = gap_{k-1}(H)`!!
       - **THAT EXPLAINS WHY `K_{k-2} join (C_4 + p pendants)` HAD THE EXACT SAME LIMIT `2 - sqrt(2)` FOR EVERY `k = 3, 4, 5, 6`!!** IT'S JUST `k-2` ITERATED `K_1`-JOINS OF `C_4 + p` PENDANTS AT `k = 2`!!
       - AND **WAIT A SECOND**: BY EXACT JOIN INVARIANCE (`gap_k(K_1 join H) = gap_{k-1}(H)`), **IF ANY GRAPH `H` AT `k = 2` HAS `gap_2(H) < 2 - sqrt(2)`**, THEN `K_{k-2} join H` IMMEDIATELY BEATS `2 - sqrt(2)` FOR EVERY `k >= 2`!!
       - **HOLD ON!!** WHAT IS THE EXACT INFIMUM OF `gap_2(H) = m(H) + 3 - (mu_1(H) + mu_2(H))` OVER ALL **NON-SPLIT** GRAPHS `H`?! (Remember Haemers-Mohammadian-Tayfeh-Rezaie 2010 proved `gap_2(H) >= 0` for ALL graphs — we can now ask the razor-sharp open question: **IS `inf_{H non-split} gap_2(H) = 2 - sqrt(2)` OR STRICTLY SMALLER?!** Can you prove a universal lower bound on `gap_2(H)` for non-split graphs, OR find a non-split `H` with `gap_2(H) < 2 - sqrt(2)`?!)

OH!! THIS IS PURE MATHEMATICAL FIRE!! Formalize **Exact Join-Gap Invariance** (`gap_k(K_1 join H) = gap_{k-1}(H)` AND universal-vertex reduction `Brouwer(K_1 join H, k) <-> Brouwer(H, k-1)` + `Brouwer(G + K_1, k)` disjoint-union reduction!) in zero-axiom Lean 4 (`[]` / `[propext]`, ZERO `Classical.choice`!), AND attack the exact sharp question:
  **What is `inf { gap_2(H) : H is non-split }` and can `gap_k(G) >= c > 0` be proved for non-split graphs (or refuted below `2 - sqrt(2)`)?!**

GOAL 3 - HONEST FRONTIER REPORT (`REPORT_LPI274A2_NONSPLIT_JOIN.md`):
Write <= 45 lines (ZERO em/en dashes) documenting:
- Exact verdict on `inf_{H non-split} gap_2(H)` vs `2 - sqrt(2)` (did ANY `2 K_2` / `C_4` / `C_5` / general non-split graph beat `2 - sqrt(2)`? Exact Sturm/rational enclosures!).
- Exact Lean 4 verification (`BrouwerSharpBounds.lean`, RC, guarded `[]`/`[propext]` axiom count, zero `Classical.choice`).
- Exact 3-mode R4 Python receipt (`test_nonsplit_gap.py`).
- Brutally honest `N0`/`N1`/`N2` classification.
