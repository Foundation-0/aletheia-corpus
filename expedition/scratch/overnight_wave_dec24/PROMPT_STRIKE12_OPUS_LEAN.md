ALETHEIA-SCOPE: pure-lean

# Pure Combinatorial Polytope & Markov Algebra Zero-Mathlib Lean 4 Formalization: The Reversible-Mixture Polytope (`F_N = cl(conv(R_N)) = T_N` for All `N`), Sharp Asymmetric Rank-2 Law, and Exact Balanced-Cycle Hierarchy

You are Round 3 (Zero-Mathlib Lean 4 Formalization Architect, `claude-opus-5-6 --thinking high`) completing a 3-model Frontier Trio proving a landmark combinatorial polytope theorem for reversible Markov chains.

## Ground-Truth Round 1 & Round 2 Proofs & Verifiers (READ FIRST!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike12_rev_polytope/round2_astra/SUMMARY_STRIKE12_ROUND2.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike12_rev_polytope/round2_astra/ROUND2_AUDIT_AND_LEAN_BLUEPRINT.md` (CRITICAL: contains the complete unconditional proofs of ALL four results, ALL Round 1 corrections, and 4 already-tested `Init` Lean 4.37.1 identities!)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike12_rev_polytope/round2_astra/verify_strike12_round2_exact_q.py` (`28,583` exact-Q checks PASS, `9/9` planted faults caught)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike12_rev_polytope/FINDINGS.md` and `REV_POLYTOPE_THEORY_AND_WHY_PEEL.md` (background & exact `N=3, 4` receipts; ALWAYS defer to Round 2 wherever Round 2 corrected a subtle edge case, such as `(0,1,1)` violating reciprocal support and strictness for nonnegative heads with positive degrees!)

**SCOPE NOTE:** This library is 100% pure discrete mathematics, combinatorial polytope theory, and finite Markov matrix algebra over `Rat` (zero Mathlib, zero external libraries). Keep ALL Lean files, comments, `README.md`, and PR text strictly within pure mathematics (reversible stochastic matrices, Edmonds spanning-forest / oriented-subgraph polytopes, algebraic inequalities, balanced cycles). Do NOT mention neural networks, attention heads, or ML anywhere in committed files or PR body!

## Target Repository, Branch, & Module Plan
Create a clean temporary git worktree off `origin/main` of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/quotient-lp-bounds` at `/tmp/wt_strike12_rev_polytope_lean` on branch `feat/reversible-mixture-polytope-lean`.
First inspect `certificates/grand_braid_tropical_gauge/` on `origin/main` (or existing `certificates/`) to match repo conventions cleanly without conflicting with any other PR.

Build a self-contained zero-Mathlib Lean 4.37.1 library in `certificates/reversible_mixture_polytope/`:
1. `RevPolytope/Basic.lean`:
   - Reversible stochastic matrices `P = D^{-1} S` (`S = S^T >= 0`, row sums `d_i > 0`), oriented loopless 2-cycle-free subgraphs `E` on subsets `U` (`|U| >= 2`), polytopes `F_N`, `T_N`, `C_N`, and balanced directed cycles `M_k(a) = a C_k + (1 - a) C_k^T`.
2. `RevPolytope/OrientedBarrier.lean`:
   - **Universal Oriented-Subgraph / Spanning-Forest Barrier (ALL `N >= 2`):** Every reversible stochastic matrix `P = D^{-1} S` (`S = S^T >= 0`, `d_i > 0`) satisfies `sum_{(i,j) in E} P_{ij} <= |U| - 1` (and **STRICT** `< |U| - 1` whenever `|U| >= 3` and `E` is a directed cycle or strong tournament, even for nonnegative `S >= 0` with positive degrees `d_i > 0` — prove the exact strictness condition from Round 2!).
   - Universal closure containment `cl(conv(R_N)) subset T_N subset C_N`, and **Height-Graded Reversible Witness Theorem** (`S_{u, f(u)}(1/K) = K^{-h(u)}`) proving every forest-functional vertex of `F_N` lies in `cl(R_N)`, hence `F_N subset cl(conv(R_N)) subset T_N`.
3. `RevPolytope/AllNIntegrality.lean`:
   - **THE LANDMARK GENERAL THEOREM (`F_N = cl(conv(R_N)) = T_N` for ALL `N >= 2`!):** Formalize Round 2's **Tight-Set Contraction with Labeled Ports** (`Lemma A`: labeled spanning-forest / functional-digraph instances, `Lemma B`: projected constraints and slack between contracted blocks, and inductive vertex integrality / convex decomposition proving EVERY `P in T_N` is a rational convex combination of forest-functional `{0,1}` vertices of `F_N`, hence `F_N = cl(conv(R_N)) = T_N` for EVERY finite `N >= 2`!!).
   - Also formalize the explicit separation `T_N < C_N` for ALL `N >= 4` via `x^*` (`max 3-cycle = 2`, `max 4-cycle = 3`, strong 4-tournament sum `15/4 > 3`, extended via `x^* (+) I_{N-4}`), PLUS the `N = 3` identity `F_3 = T_3 = C_3` (25 vertices, 11 facets) and `N = 4` / `N = 5` exact certificates (and why arbitrary forest splitting fails on the half-weight triangle!).
4. `RevPolytope/AsymmetricRank2Triangle.lean`:
   - **UNCONDITIONAL ASYMMETRIC CLOSURE OF `C_3` RANK-2 SUPREMUM `(1 + 2*sqrt(2))/7`:**
     - Formalize Round 2's 5-step elementary algebraic proof on EVERY asymmetric slice (`S_1, S_2 >= 0` with positive degrees, `w P_1 + (1 - w) P_2 = a C_3 + (1 - a) C_3^T`): exact reciprocal-support identity, the decisive algebraic identity `4 a B = (2 a (a - w) - d^2)^2 + d^2 (7 a^2 - 2 a - 1)` (`d = 1 - a`), and the two cyclic AM-GM bounds proving **`7 a^2 - 2 a - 1 < 0`** strictly for EVERY genuine 2-term mixture!
     - Prove sharpness: explicit genuine rational family approaching `(1 + 2*sqrt(2))/7` from below (including Round 2's genuine rational witness strictly above `204/373` — NOT the invalid `(0,1,1)` corner!), PLUS the exact rank-3 family approaching `2/3` (`m = 3` attains `2/3` as unattained supremum, while `m = 1` attains exact `1/2`!).
5. `RevPolytope/GeneralCycleHierarchy.lean`:
   - **EXACT BALANCED `C_4`, `C_5`, AND GENERAL `C_k` RANK-2 LAW:**
     - Prove the exact `C_4` hierarchy: rank-1 exact `1/2`, rank-2 sharp supremum **`4/7`** (from `3 t^2 + 2 t^3 = 1` factoring as `(t + 1)^2 (2 t - 1) = 0 -> t = 1/2`!), rank-3 sharp supremum **`2/3`**, rank-4 onward sharp supremum **`3/4`**!
     - Prove the **General Rank-2 Law for ALL `k >= 3`** (`n = k - 1`): if `0 < t < 1` satisfies `n t^{n-1} + (n - 1) t^n = 1`, then any 2-term reversible convex mixture on `M_k(a) = a C_k + (1 - a) C_k^T` satisfies `a < 1 - 1 / (2 + (n - 1) t / n)` (or the equivalent exact polynomial inequality over `Rat` with zero floating point!), AND prove the matching lower-bound family approaching that exact supremum!
     - Prove the exact `C_5` rank-2 (`3 t^4 + 4 t^3 = 1`), rank-3 (`s^6 + 3 s^3 + 3 s = 1`), rank-4 (`3/4`), and rank-5 (`4/5`) laws, PLUS the general theorem that **at least `k` reversible terms are required to approach `1 - 1/k` on `C_k`** (`< 1 - 1/k` for every finite `m`, and strictly bounded below `1 - 1/k` for every `m < k`!).
6. `RevPolytope.lean` (root aggregator), `Audit.lean`, `README.md`, and `SHA256SUMS`.

## Strict Build, Verification, Hygiene, & PR Rules
1. **Lean Serialization Lock:** Wrap EVERY `lake build` and `leanchecker` command in `flock /tmp/aletheia_lean_build.lock ...`!
2. **Zero-Mathlib, Zero Warnings, Zero Cheating:**
   - `lake build` MUST exit `0` with **ZERO compiler warnings**.
   - `flock /tmp/aletheia_lean_build.lock "$HOME/.local/bin/leanchecker" --fresh RevPolytope` MUST exit `0`.
   - `Audit.lean` MUST confirm ONLY standard 3 axioms (`propext`, `Classical.choice`, `Quot.sound`), `0` `sorry`, `0` `native_decide`.
   - **Planted Fault Tests (temp copy only, never committed):** Verify `sorry`, custom `axiom`, `native_decide`, and at least 3 corrupted constants (e.g., `7 a^2 - 2 a - 1 <= 0` replaced by wrong polynomial, `4/7` replaced by `4/6`, `15/4 > 3` broken) fail build/audit cleanly.
   - **Fresh Clone Re-Check:** Verify `sha256sum -c SHA256SUMS`, `lake build`, and `leanchecker --fresh` on a fresh clone of your pushed commit!
3. **External Writing & Hygiene Gate (STRICT):**
   - Plain-English, first-principles opening in `README.md` and PR body explaining the polytope theorem and balanced-cycle hierarchy without jargon, followed by exact theorem tables and verification receipts.
   - **ZERO** em dashes (`—`). Use commas, colons, parentheses, or periods.
   - **ZERO** internal IDs (`Strike`, `Round`, `Wave`, `LPI-*`, `SOP-*`, `EXP-*`, `KG-*`, `AUDIT-*`, `Track S*`, `CS-*`, `RP-*`).
   - **ZERO** local filesystem paths (`[REDACTED_SECRET:unix_home_path]`), **ZERO** model/vendor names, **ZERO** secrets, **ZERO** ML/attention terminology.
4. **Push & Open PR + Clean Up Worktree:**
   - Push `feat/reversible-mixture-polytope-lean` to `Foundation-0/quotient-lp-bounds`, open PR (`gh pr create`), confirm `OPEN` and `MERGEABLE`, and delete `/tmp/wt_strike12_rev_polytope_lean`.
   - Write summary (<= 30 lines) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike12_rev_polytope/lean_opus/SUMMARY_STRIKE12_LEAN.md`
     with PR URL, commit SHA, exact theorem & declaration counts, `leanchecker --fresh` RC, axiom audit, planted fault results, and any further tightenings/corrections discovered during formalization.
