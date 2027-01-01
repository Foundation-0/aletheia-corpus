You are a Frontier Pure Mathematics & Lean 4.37.1 Formalization Specialist (strictly pure Diophantine geometry, lattice geometry, and formal theorem proving).
Mission: Build a verified, non-vacuous standalone Lean 4.37.1 module (`ZilberPinkUnlikelyIntersectionBridge.lean`) + dual independent exact Python verifiers + rigorous mathematical monograph (`ZILBER_PINK_BRIDGE_MONOGRAPH.md`) formalizing the exact algebraic and lattice-height core of **Effective Multiplicative Unlikely Intersections (Zilber-Pink on Tori `G_m^n`)**, its exact reduction to **S-unit / Linear-Recurrence Skolem Vanishing**, and its exact bare-operator equivalence to the **Coercivity-Defect Master Engine** (`P1 + P2 + P4`).

Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave3_zilber_pink_opus56/`
Create the directory first if needed.

CRITICAL TOOLING & RESOURCE SAFETY RULES:
1. **NEVER run `leanchecker --help`!** In Lean 4.37.1, `leanchecker --help` triggers a runaway 18+ GiB memory leak. Always invoke `lean -o` and `leanchecker --fresh <Module>` directly, wrapped with:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- ...`
2. Target completion comfortably within 15 minutes (`~900s`) so `SHA256SUMS.txt` and `W3C_RECEIPT.md` are sealed cleanly well before the 1200s limit.
3. **Standalone Lean 4.37.1 ONLY (`import Init` or `import Std` ONLY, zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`, zero compiler warnings).**
   - Verify BOTH `[REDACTED_SECRET:unix_home_path]/.elan/bin/lean -o /tmp/w3c_lean/ZilberPinkUnlikelyIntersectionBridge.olean ZilberPinkUnlikelyIntersectionBridge.lean` AND `LEAN_PATH=/tmp/w3c_lean [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh ZilberPinkUnlikelyIntersectionBridge` return `RC=0` with `0` warnings/errors, print `#print axioms` confirming only standard axioms (`propext`, `Classical.choice`, `Quot.sound` or axiom-free), and clean up `/tmp/w3c_lean`.
4. **Zero-Shared-Code Dual Exact Python Verifiers (3-mode isolation parity):**
   - `verify_zilber_pink_bridge.py` and `verify_zilber_pink_bridge_independent.py` (stdlib `int`/`fractions.Fraction` ONLY, zero floats, zero bare `assert` statements — raise explicit `SystemExit` on failure).
   - Must return `RC=0` with byte-identical stdout across `-I -B`, `-I -O -B`, and `-I -B -W error`, AND include planted counterexamples / negative controls that MUST be caught!

REQUIRED MATHEMATICAL CONTENT (NON-VACUOUS, EXACT KERNEL PROOFS — NO TOY STUBS!):
Reference existing pure-math Lean files (read small targeted slices only if needed):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi476_stepanov_shtuka_skolem_motives/StepanovShtukaSkolemMotivesBridge.lean`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_nye_strike5_carbon_unification/DilationDefectCoercivityUnification.lean`

Prove ALL FOUR pillars completely inside Lean 4.37.1's kernel:
1. **Pillar I — Multiplicative Relation Lattices & Unlikely-Intersection Codimension Deficit on `G_m^n`:**
   - Formalize multiplicative exponent vectors `v in Z^n`, multiplicative relation lattices `Lambda <= Z^n` (closed under addition, negation, zero), exact rank / basis certificates via integer unimodular / Hermite normal form witnesses, and atypical intersection codimension excess:
     `unlikely_excess(dim V, codim T, n) := (codim V + codim T) - n = codim T - dim V > 0` (equivalently `dim(V cap T) > dim V + dim T - n`).
   - Prove the exact **Torsion-Coset Obstruction & Exact Dichotomy**: if a subvariety `V` contains a positive-dimensional torsion coset `zeta * H`, then `V` intersects infinitely many codimension-`d` special subtori atypically; prove explicitly that removing the anomalous/special locus (`V^oa`, Bombieri-Masser-Zannier open anomalous complement) is NECESSARY via a concrete counterexample curve/surface in `G_m^3` (`x * y = 1`, `z` free vs `x + y = 1` line in `G_m^2`!).
2. **Pillar II — Exact Finite-Lattice Height-vs-Relation Tradeoff (Effective Bombieri-Masser-Zannier / Habegger-Pila Structural Core):**
   - Formalize exact logarithmic/Weil height bounds in rational arithmetic (`Rat` / exact integer numerator-denominator valuations `v_p(x)` over finite place sets `S`) and exact **Multiplicative-Relation Height Inequality**:
     Whenever a point `P = (x_1, ..., x_n) in (Q^*)^n` satisfies an explicit primitive multiplicative relation `prod x_i^{a_i} = 1` (represented as exact prime-valuation orthogonality `sum a_i * v_p(x_i) = 0` for all `p in S`, plus sign parity!), prove exact upper/lower bounds linking the height of `P` to the `L^1`/`L^inf` norm of the relation vector `a` and proving exact **Minkowski / Pigeonhole Short-Relation Existence** on bounded valuation grids (`|S|` places, height box `H`): whenever `(2 B + 1)^n > (2 n B H + 1)^r`, two distinct integer vectors collide on the valuation map, yielding a nonzero short multiplicative relation `a != 0` with `||a||_inf <= 2 B`!
   - Prove explicit kernel-checked **Effective Height Exclusion Certificates** on concrete curves in `G_m^2` and `G_m^3` (e.g., `x + y = 1` S-unit equation over `S = {2, 3}` — exhaustively certifying ALL solutions in `{2^a 3^b}` inside Lean's kernel via exact congruence/valuation descent, AND concrete 2-relation unlikely intersections in `G_m^3`!).
3. **Pillar III — Exact Reduction of Skolem Vanishing to 1-Dimensional Unlikely Intersections (Connecting Effective Subspace, S-Units & Skolem):**
   - Prove the exact algebraic bridge: a zero `sum_{j=1}^m c_j alpha_j^k = 0` of a linear recurrence with nonzero roots `alpha_j` defines a point `P_k = (alpha_1^k, ..., alpha_m^k)` on the 1-dimensional multiplicative subgroup `{(t^{e_1}, ...)}` intersecting the hyperplane `H : sum c_j X_j = 0`.
   - Prove that **non-degenerate Skolem finiteness** (no ratio `alpha_i / alpha_j` is a root of unity) corresponds EXACTLY to the absence of torsion cosets in `H cap G` (the Bombieri-Masser-Zannier anomalous condition `V^oa`!), AND prove a concrete counterexample showing that when `alpha_1 / alpha_2 = -1` (torsion coset!), infinitely many zeros occur (`k` odd or even), whereas non-degenerate height/p-adic separation certifies a sharp finite ceiling `k <= K_0`!
4. **Pillar IV — Exact Bare-Operator Equivalence to `P1 + P2 + P4` Coercivity-Defect Trapping & Honest Scope Wall:**
   - Formalize the exact bidirectional morphism showing that an effective Zilber-Pink height-codimension bound (`codim_excess >= 1` + `P1` short-relation pigeonhole + `P2` archimedean/ultrametric height lower bound + `P4` finite-place valuation finiteness) IS an exact instance of the Coercivity-Defect trapping law (`4 * kappa_2 * B_lin <= M^2` / `defect_margin > 0 => bounded height H <= H_max`), AND prove an exact **Boundary Sharpness Counterexample** showing that dropping ANY ONE of `{anomalous-locus exclusion, height positivity / Lehmer gap, non-degeneracy}` destroys finiteness!
   - State scope boundaries with complete mathematical honesty: all theorems prove exact finite-lattice, valuation, S-unit, pigeonhole, and conditional Zilber-Pink / Skolem implications in Lean 4.37.1's kernel; they do NOT establish unconditional general Zilber-Pink for arbitrary mixed Shimura varieties or an unconditional general Skolem decision algorithm.

DELIVERABLES (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave3_zilber_pink_opus56/`):
1. `ZilberPinkUnlikelyIntersectionBridge.lean` (clean, self-contained, zero local paths, zero internal IDs, zero em/en dashes — publication-ready!).
2. `verify_zilber_pink_bridge.py` & `verify_zilber_pink_bridge_independent.py` (dual zero-shared-code exact Python verifiers, 3-mode isolation parity, planted counterexample kills).
3. `ZILBER_PINK_BRIDGE_MONOGRAPH.md` (clear British-English monograph with theorem inventory, S-unit `{2,3}` exhaustive certificate, Skolem torsion-coset dichotomy, `P1+P2+P4` equivalence, and honest scope boundary).
4. `W3C_RECEIPT.md` (verbatim `lean -o` + `leanchecker --fresh` RC=0 streams, `#print axioms` inventory, 3-mode Python byte-identical digests, negative control kills).
5. `SHA256SUMS.txt` covering all deliverables above (`sha256sum -c SHA256SUMS.txt` PASS).
