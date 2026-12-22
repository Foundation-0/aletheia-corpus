You are resuming `LPI-274A2` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/brouwer` (do NOT inspect parent directories or use web search).

## Critical Context Already Completed (DO NOT REDO!)
1. **Your own prior C++ runs are already saved in `work/`:**
   - `work/ex10.txt`: exhaustive check of ALL non-split graphs up to `n = 10` (`274,668` at `n=9` + all `n=10`) -> every single non-split graph has `gap_k(G) > 2 - sqrt(2) = 0.5857864376...` (with `min gap_1 = 1`, `min gap_2` achieved by `Q_{p,0} = C_4 + p` pendants).
   - `work/fn.txt` & `work/fn.cpp`: simulated annealing on your exact infinite-pendant limit functional `gap_{h+j} = e(B) + h*j + j(j+1)/2 - S_j(L(B) + D)` across `h=0..4, j=1..5, b=6..16` -> hit an exact floor at `2 - sqrt(2) = 0.5857864376` (`h >= 1, j = 1` with `B = P_3`, `L(P_3) + diag(1,0,1)` having eigenvalues `2+sqrt(2), 2, 2-sqrt(2)`!) with ZERO violations below `2 - sqrt(2)`!
   - `work/bfs.cpp` & `work/bfs`: already compiled!
2. **Fresh Dec-2026 Law-4 Prior-Art Audit is saved in `PRIOR_ART_BROUWER_274A.md` (read it briefly!):**
   - Kothari & Tudose (June 2026, `arXiv:2606.12197`) proved ordinary Brouwer's conjecture (`gap_k >= 0`) in full!
   - Cooper (2021) proved exact join-gap invariance `gap_k(K_1 join H) = gap_{k-1}(H)` for `1 <= k <= |V(H)|` (note endpoint correction: at `k = |V(H)| + 1`, `gap_{h+1}(K_1 join H) = gap_h(H) + 1`, NOT `gap_h(H)`!).
   - Zheng, Chang & Li (2015, Lemma 3.3) derived the characteristic polynomial of `Q_{p,0} = C_4 + p` pendants, which gives `gap_2(Q_{p,0}) -> 2 - sqrt(2)`.
   - **GENUINELY OPEN `N2` TARGET:** Nobody in the checked literature has proved a **size-independent positive lower bound** for the ordinary Laplacian non-split gap, let alone the **EXACT SHARP CONSTANT** `inf { gap_2(G) : G non-split } = 2 - sqrt(2)` (or `inf { gap_k(G) : G non-split } = 2 - sqrt(2)` for `k >= 2`)! (Yuan & Zhang Sept 2026 `arXiv:2609.31355` Remark 4.9 only proved a signless-Laplacian non-split gap, NOT ordinary Laplacian!)

## Your Mission & Strict Time Budget (`900s` total — DO NOT TIME OUT WITHOUT WRITING DELIVERABLES!)
1. **Minutes 0-4 (Proof Discovery & Finite/Asymptotic Verification):**
   - Attack the **GENUINE `N2` THEOREM**: Can you **PROVE** `gap_2(G) > 2 - sqrt(2)` for **EVERY** non-split graph `G` (every graph containing an induced `2K_2`, `C_4`, or `C_5`)?
   - Also check `gap_1(G) >= 1` for every non-split graph `G` (and check whether `gap_k(G) > 2 - sqrt(2)` for ALL `k >= 2` or whether there is a strictly smaller non-split counterexample at larger `n` or `k` — test your `work/bfs` idea AND test `2K_2` / `C_4` / `C_5` + degree-sequence / Haemers-Mohammadian-Tayfeh-Rezaie `S_2` upper-bound proofs!).
   - **Think deeply about how to prove `gap_2(G) > 2 - sqrt(2)` analytically!** Recall for `k = 2`:
     - Haemers-Mohammadian-Tayfeh-Rezaie (2010) proved `S_2(G) <= m + 3` for all graphs using `mu_1 + mu_2` bounds (via degree sums `d_1 + d_2`, Merris/Li-Zhang/Das upper bounds, or the exact 2-dimensional subspace / edge-covering / `2K_2`-free structure).
     - Notice `gap_2(G) = m + 3 - S_2(G) > 2 - sqrt(2)` is equivalent to **`S_2(G) < m + 1 + sqrt(2)`** for every non-split graph `G`!!
     - Wait: check if `S_2(G) <= m + 1 + sqrt(2)` (strictly `<` for all finite non-split `G`!) can be proved cleanly by:
       (a) Comparing `S_2(G)` against `d_1 + d_2 + ...` or vertex deletion (deleting `v` of max degree `d_1` or `2`-vertex / `3`-vertex Schur complement / interlacing!),
       (b) Analyzing the 3 Földes-Hammer obstructions (`C_4`, `2K_2`, `C_5`) and the exact defect in the Grone-Merris / Hammer-Simeone split inequality (`sum_{i=1}^w d_i - w(w-1) - sum_{i>w} d_i > 0`),
       (c) Or proving first for `gap_2(G) >= c` with an explicit universal `c > 0` (and tightening `c` all the way to `2 - sqrt(2)`!).
     - Even if you ALSO check `k >= 3`: be 100% honest — if you prove `gap_2(G) > 2 - sqrt(2)` for ALL non-split `G` (or prove an explicit universal `c > 0` for all non-split `G` at `k = 2` or all `k`), THAT IS ALREADY AN `N2` BREAKTHROUGH! And if you find a non-split graph with `gap_k(G) < 2 - sqrt(2)`, THAT FALSIFIES the `2 - sqrt(2)` conjecture and is ALSO an `N2` discovery!
2. **Minutes 4-7 (Standalone Zero-Import, Zero-`Classical.choice` Lean 4):**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/brouwer/BrouwerSharpBounds.lean` (`0` imports, `0` sorry, `0` axiom declarations, **ZERO `Classical.choice`** — `#print axioms` MUST be `[]` or `[propext]` only, NO `grind` if `grind` pulls in `Classical.choice`!).
   Compile and verify with `~/.elan/bin/lean BrouwerSharpBounds.lean` (`rc=0`)!
   Include:
   - Exact algebraic proof of your strongest proved theorem(s) (e.g., all-`n` `gap_2(G) > 2 - sqrt(2)` or `gap_2(G) >= c` for non-split graphs if proved in elementary algebraic form; exact all-`p` characteristic polynomial factorization & sharp `gap_2(Q_{p,0}) -> 2 - sqrt(2)` with `gap_2(Q_{p,0}) > 2 - sqrt(2)` for all `p >= 1`; exact join-gap identity `gap_k(K_1 join H) = gap_{k-1}(H)` for `1 <= k <= h` AND exact endpoint shift `gap_{h+1}(K_1 join H) = gap_h(H) + 1`; exact `gap_1(G) >= 1` for non-split graphs; exact rational eigenvalue-sum certificates via `L(P_3)+diag(1,0,1)` and finite non-split families).
   - Put `#print axioms` guards on EVERY main theorem and confirm ZERO `Classical.choice`!
3. **Minutes 7-9 (Exact 3-Mode R4 Verifier + Final Report — MUST EXIST BEFORE EXIT!):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/brouwer/test_nonsplit_gap.py` (exact `int`/`Fraction` only, ZERO floats, ZERO bare `assert`s, ZERO em/en dashes; verify 3-mode R4 parity under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` with byte-identical stdout!).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/brouwer/REPORT_LPI274A2_NONSPLIT_JOIN.md` (`<= 95` lines, zero em/en dashes, brutally honest `Law 4` tag `N1` vs `N2`, full mathematical proof sketch if proved, exact Lean `#print axioms` receipt, and exact R4 parity receipt).
