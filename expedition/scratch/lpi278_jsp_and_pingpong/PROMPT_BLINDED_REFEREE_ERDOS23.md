# Blinded Mathematical & Formal-Verification Referee Audit

You are an independent, strictly adversarial mathematical referee auditing a standalone theorem package in the current directory containing:
- `REPORT_ERDOS23.md`
- `Erdos23Bounds.lean`
- `verify_erdos23.py`

## Audit Tasks (Read-Only)
1. **Statement & Reduction Audit (`REPORT_ERDOS23.md` + `Erdos23Bounds.lean`):**
   - Check whether the 3-colouring reduction (`1 = edge`, `2 = non-edge with common neighbour`, `0 = non-edge at distance >= 3`) on a triangle-free graph truly forbids `{1,1,1}`, `{0,1,1}`, and (when `C_5`-free) `{1,2,2}`.
   - Check EVERY boundary/edge case: small `N`, disconnected graphs, isolated vertices, `D_2(G)` vs normalized `F = D_2(G)/N^2`, finite-`N` blow-up error terms (`O(1/N)` vs exact finite-`N` inequality!).
   - **CRITICAL CHECK:** Does the finite-`N` theorem statement in `REPORT_ERDOS23.md` (`D_2(G) <= N^2/49` for ALL `N`, and `D_2(G) <= N^2/25` when `#C_5 <= N^5/60000`) hold **literally for every finite `N`**, OR does it only hold **asymptotically** (or via blow-up limit `G(t)` as `t -> infinity`)? CHECK THE EXACT BLOW-UP ARGUMENT! Specifically: does `D_2(G(t)) / (tN)^2 = D_2(G) / N^2` hold exactly (or `>=` / `<=`)? Check whether blowing up a graph preserves triangle-freeness, `C_5`-freeness, `#C_5 / N^5` (wait: does blowing up a vertex into an independent set of size `t` keep `D_2(G(t)) = t^2 D_2(G)`? Wait: in a blow-up, can an optimal bipartite cut split a blown-up vertex class?! Check the concavity/convexity of `D_2` under blow-up carefully: `D_2(G(t)) <= t^2 D_2(G)` or `>=`?!).
2. **Formal Proof Audit (`Erdos23Bounds.lean`):**
   - Check what `Erdos23Bounds.lean` ACTUALLY proves: does it prove the algebraic flag-SDP polynomial identity and PSD block positivity, AND does it formalize the graph-to-flag bridge, OR does the Lean file prove ONLY the finite rational algebraic identity while the graph bridge lives in `REPORT_ERDOS23.md`? Report the EXACT scope of the Lean formalization with zero inflation!
   - Check for `sorry`, `axiom`, `native_decide`, vacuous hypotheses, or subtle definition mismatches between the Lean theorems and the prose theorems in `REPORT_ERDOS23.md`.
3. **Numerical / Exact Certificate Audit (`verify_erdos23.py`):**
   - Inspect the exact rational arithmetic, PSD verification, `F <= 1/49` and `F <= 1/25` inequality checks, and the 38-weight order-6 obstruction check (`93/2000`). Confirm whether there are any silent floats, missing edge cases, or unverified steps.

## Required Output Format
Write your final response directly (read-only mode; do not edit files) in under 45 lines with:
- **VERDICT:** `PASS` / `PASS_WITH_SCOPE_TIGHTENING` / `FAIL`
- **Finite-N vs Blow-up Rigor Check:** exact mathematical verdict on `D_2(G(t))` vs `t^2 D_2(G)` and `#C_5(G(t))` vs `t^5 #C_5(G)`!
- **Exact Lean Scope:** exact list of what `Erdos23Bounds.lean` proves vs what remains prose-only.
- **Concrete Issues / Tightening Required** (ranked P0 / P1 / P2).
