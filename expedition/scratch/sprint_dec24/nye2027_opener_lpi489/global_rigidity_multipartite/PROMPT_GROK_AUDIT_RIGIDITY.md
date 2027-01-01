# Independent Zero-Shared-Code Adversarial Audit: Multipartite Global Rigidity (All Dimensions)

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/global_rigidity_multipartite/MULTIPARTITE_GLOBAL_RIGIDITY_BREAKTHROUGH.md`.

Do NOT reuse or import `oracle_global_rigidity.py` — write your own independent zero-shared-code falsifier `grok_rigidity_falsifier.py` (or compiled C helper if helpful) using a fresh prime (e.g. `p = 1000000007` or `998244353`) and independent random rational/finite-field frameworks + exact equilibrium stress-matrix rank computation (`rank(Omega)` over `F_p` for generic linear combinations of stress basis elements, verifying `max rank(Omega) == rho` and `GGR iff rho == N - d - 1`).

## Adversarial Attack Checklist
1. **Try to BREAK Theorem 1's 7-branch formula for $\rho$ and Corollary 2 (Hendrickson counterexamples):**
   - Explicitly target the sharpest boundary cases:
     - Star-vs-triangle ties like `K_{12,9,6,2}` in `d=13` and `K_{9,6,2}` in `d=6` vs `K_{9,6,3}` in `d=7`,
     - Skew-even vs skew-odd transitions,
     - `k = 5, 6, 7, 8` unbalanced partitions with `theta > sigma > 0` or `sigma == theta`,
     - Bipartite boundary `N = \binom{d+2}{2}` (`GHT` / Connelly–Gortler),
     - Low dimensions `d = 1, 2, 3, 4` and high dimensions `d = 15..25`,
     - Single-edge addition/deletion stability (`+1` brace jumping `rho = 0` to full `N-d-1`).
   - Test at least 200 adversarial graphs independently across `F_p` with zero shared code from Astra's oracle.
2. **Line-by-Line Proof Audit of Sections 1–5:**
   - Hunt for ANY hidden gap, unproved lemma, sign error, edge-case omission (e.g. `k=2`, `b=0`, `t < 0`, `z_{ij} <= 0`, `N = d+2`), or circularity in the Gale-coordinate / `Sym^2` / rank-sensitive upper-bound proof!
   - Specifically verify whether the lower bound (achieving rank $\rho$ with a single stress matrix in the linear span of stresses) is completely rigorous or has a Bertini/Zariski-openness gap.
3. **Novelty & Scope Check (`N0`/`N1`/`N2`):**
   - Compare carefully against known literature (Connelly 2005, Gortler–Healy–Thurston 2010, Jackson–Jordán, Whiteley, Bolker–Roth 1980, Connelly–Gortler, Dewar–Nixon–et al., and `Foundation-0/math0#625`): what exact parts are genuinely new vs known?
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/global_rigidity_multipartite/GROK_AUDIT_GLOBAL_RIGIDITY.md` with verdict `SURVIVED` / `PARTIAL_NEEDS_PATCH` / `FALSIFIED`, exact oracle counts (`PASS/FAIL`), any minimal counterexample or proof patch needed, and Lean 4 formalization readiness.
