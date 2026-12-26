# Round-3 SOP-27 Future-Back Unlock & Multi-Hub Simultaneous Peel Strike: Non-Split Brouwer Gap at `k = 3` (Combo 2)

You are performing a focused **Round-3 `SOP-27` Deep Why-Peel + Future-Back Unlock Verification** on our Combo 2 breakthrough (`Foundation-0/math0#308`, `studies/nonsplit-brouwer-k3-stability/`), directly testing the unverified "Observation for the next round" at the end of `SOP27_WHY_PEEL_BROUWER_K3.md`!

**Primary files to read first:**
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/brouwer_k3/SOP27_WHY_PEEL_BROUWER_K3.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/brouwer_k3/REPORT_BROUWER_K3.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/brouwer_k3/verify_brouwer_k3.py`

**Hard verification & hygiene constraints:**
- **ZERO em dashes (`U+2014`) and ZERO en dashes (`U+2013`)** anywhere in your markdown or code.
- **Exact arithmetic ONLY** (`int`, `fractions.Fraction`) for all certified theorems/counterexamples (`0` floats, `0` bare `assert`s, verified `3x -I` bit-identical across `-I -B`, `-I -O -B`, `-I -B -W error`).
- **Honest Law 4:** Never claim `c_3 > 0` unless every single case is airtight and verified. If simultaneous multi-hub peeling (`t <= 3`) hits a sharper residual wall (e.g., bounded-degree `Delta <= 38` finite-window gap or `t = 3` simultaneous peel degeneracy), certify THAT exact wall cleanly!

## Mandatory Objectives

1. **Verify or Refute the Automatic Spectral-Separation Lemma (`nu_3 <= 76`):**
   - Check the proof sketch at the bottom of `SOP27_WHY_PEEL_BROUWER_K3.md`: if `gap_3(G) < 2 - sqrt(2)`, at most 3 vertices have degree `> 38`. Let `H` be the set of hubs with `deg(v) >= D_0` (`|H| = t in {1, 2, 3}`). Deleting the remaining `<= 2` hubs from `B = G - u` and applying Cauchy/Laplacian interlacing: does `nu_3(B) <= 76` (or exact tight bound `2 * 38 = 76` via `lambda_max(L) <= 2 Delta`) hold rigorously? Check whether `deg_B(x)` can still be `<= 38` for all remaining vertices after deleting the other `<= 2` hubs, and verify whether edge-deletion monotonicity (`L(G) >= L(G - e)`) + vertex deletion interlacing gives an exact rigorous upper bound on `nu_{4-t}(G - H)`!

2. **Simultaneous Multi-Hub Peeling (`t = 1, 2, 3`) Future-Back Inversion (`SOP-27`):**
   - When `H` has `t in {1, 2, 3}` hubs (all vertices of degree `> 38`, or above an optimal threshold `M`), peel ALL `t` hubs **simultaneously** (not one at a time!).
   - Compute the exact rank-`t` Schur/Rayleigh-Ritz perturbation bound on `S_3(G) - e(G) - 6` when `G - H` has maximum degree `<= M` (hence `lambda_max(L(G - H)) <= 2 M`).
   - **Critical Question:** Does simultaneous `t`-hub peeling (`t = 1, 2, 3`) eliminate the `O(D)` twin-hub boundary obstacle AND prove `gap_3(G) >= delta_0 > 0` for ALL graphs with `Delta(G) >= D_crit` (reducing the ENTIRE open conjecture `c_3 > 0` to bounded-degree graphs `Delta(G) < D_crit`, or even better, proving an explicit finite `N` or `Delta` threshold)?
   - Check carefully for ANY hidden failure mode (e.g. `t = 3` hubs forming a triangle / `P_3` / independent set, large common neighborhoods between hubs creating a `K_{3, m}` or split-plus-one-edge near-extremal structure!). Remember `SOP-25`: test adversarial near-split families (`K_3 + bar{K}_m` + 1 edge, `P_3` hubs + large shared independent set, `K_{2, m}` + pendant, etc.) FIRST before claiming a bound!

3. **Recursive "Why?" Peel (5 Layers + T1-T4 False-Bedrock Sieve) & Strict Law-5 Cross-Pillar Audit:**
   - Peel WHY `k = 3` (`c_3 > 0`) resists single-hub peeling vs simultaneous `t`-hub peeling (all the way to the exact Schur/interlacing / threshold-graph / split-graph bedrock, passing T1-T4).
   - Compare strictly under Law 5 (`EXACT_ISOMORPHISM` / `STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION` / `REJECTED_VOCAB_SMUGGLING`) against Combo 1 (Erdos odd-girth `>= 7` 3-colouring lift) and Combo 3 (`posdiff` extreme-vector decision trees).
   - List `>= 4` concrete falsifiable open questions with small-scale falsifiers.

## Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/brouwer_k3/SOP27_WHY_PEEL_BROUWER_K3_R3_ASTRA.md` (complete Round-3 treatise + simultaneous multi-hub theorem or exact certified obstruction + T1-T4 + Law 5 + `>= 4` open questions; zero em/en dashes).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/brouwer_k3/verify_brouwer_k3_r3_multihub.py` (exact `int`/`Fraction` R4 verifier, `0` floats, `0` bare `assert`s, verified `3x -I` bit-identical across `-I -B`, `-I -O -B`, `-I -B -W error`).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/brouwer_k3/WHY_PEEL_BROUWER_R3_SUMMARY.md` (`<= 22` lines receipt for coordinator).
