# Mandatory SOP-25 x SOP-27 Why-Peel & Finite-n Unlock Analysis (`qldpc_break150`)

**CRITICAL EXECUTION RULE:** NEVER call `self.wait`; run synchronous bash commands only.

## Input Files
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/ASTRA_PLAY2_QLDPC_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/deliverable/RESULTS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/deliverable/src/`
- Check also `scratch/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/deliverable/QLDPC_RECTANGULAR_BREAKTHROUGH.md` (if present) and any local `qldpc` challenge notes.

## Required Work (Apply SOP-25 Expectation-Mismatch + SOP-27 Recursive Why-Peel + T1-T4 False-Bedrock Sieve)
1. **Stage A -> Stage B Bare-Operator Distillation (Law 5):**
   - Strip away QLDPC leaderboard vocabulary and isolate the exact algebraic operators behind:
     (a) the `20 x 41` cyclic-layered `13^i mod 41` classical code (`[820, 41, 300]` / `[820, 40, 280]`) and its symmetric hypergraph product `HGP(H, H^T)` with `kd^2/n = (K D / N)^2`,
     (b) the `P=127` pair-deleted bivariate/group-algebra code `[[1270, 254]]` (`25 <= d <= 32`, `125 <= kd^2/n <= 204.8`).
2. **T1-T4 False-Bedrock Sieve on the `225.00` and `186.56` Scores:**
   - Explicitly test the expectation mismatch: in a symmetric HGP of a `[N, K, D]` classical code, `kd^2/n = (K D / N)^2 = R^2 delta^2 N^2` grows quadratically in `N` (linearly in `sqrt(n)`)!
   - Why is `[[1344800, 3362, 300]]` impressive vs trivial (e.g., compare `R * delta = K D / N^2` and `kd^2 / n^{3/2}` or `kd^2 / (n sqrt(n))`, plus the exact certification of `d = 300` at `N = 820`)?
   - What is the TRUE physical/mathematical frontier metric (scale-invariant `kd^2 / n` at bounded `n <= 1600`, or `kd^2 / n` for constant-rate `k = Theta(n)` vs `k = Theta(sqrt(n))` HGP)? Certify the bedrock cleanly without handwaving.
3. **CONCRETE COMPUTATIONAL UNLOCK PROBE 1 — Lifted Product Quotient of the `20 x 41` `13^i mod 41` Code!**
   - The base `820 x 820` matrix `H` already has an exact cyclic `Z_41` block symmetry (20 layers of 41 bits with shifts `13^i mod 41`, or equivalently a `20 x 20` protograph over `F_2[Z_41]`, or check its actual block structure!).
   - Write a small exact Python script (`python3 -I -B`, in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/whypeel_probes/`) to compute the **lifted product `LP(A, B)`** over `F_2[Z_41]` (or smaller cyclic lifts `Z_L` with `L in {13, 17, 19, 23, 29, 31, 37, 41}`) of that exact `13^i`-type protograph / sub-protograph!
   - Compute exact `n, k, w_X, w_Z` and upper/lower distance bounds for any `n <= 4000` (especially `n <= 1600`!) lifted products derived from this exact cyclic-shift symmetry! Can quotienting the `Z_41` symmetry turn `[[1344800, 3362, 300]]` into a genuine **`n <= 1600` Break-150 or Break-65 winner**?!
4. **CONCRETE COMPUTATIONAL UNLOCK PROBE 2 — Closing `P=127` (`[[1270, 254]]`, `25 <= d <= 32`)!**
   - Analyze the structure of the newly discovered weight-32 logical witness of `P=127` (which blocks it hits, its `Z_127` support pattern, why it lives on 9 blocks).
   - Estimate the exact computational cost / algorithmic lever (e.g., `Z_127` automorphism orbit factoring, meet-in-the-middle, SAT/MaxSAT/CP-SAT, or weight-25..27 targeted search) to either:
     (a) find a weight `<= 27` logical witness (falsifying Break-150 for `P=127`), OR
     (b) certify `d >= 28` (which immediately breaks `kd^2/n >= 156.8 > 150.0` at **`n = 1270`**!!).
   - Run a fast (`<= 60s`) targeted randomized/structured search (e.g., local stabilizer flips around the weight-32 witness + low-weight block combinations) to see if weight `< 32` (especially `<= 27`) drops immediately!
5. **Cross-Pillar Convergence Check (`SOP-16` / `SOP-19`):**
   - Check bare-operator links to our other active Play 2 threads (e.g., `EIM-1` `E60` Singing Lear 3-tensor code, `FMM` `M_4(Z)` conflict graphs, `CodingHomology` Lean formalization). No vocabulary smuggling — exact operators only.
6. **Output:**
   - Write your complete, falsifiable Why-Peel + Unlock report to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/SOP27_WHY_PEEL_PLAY2_QLDPC.md`
   - Include a crisp top `## Executive Summary & Next-Strike Recommendation` (`<= 25L`) stating exact numbers, whether `P=127` weight `< 32` was found, whether `Z_41` lifted product broke `150`/`65` at finite `n`, and the single highest-+EV next strike.
