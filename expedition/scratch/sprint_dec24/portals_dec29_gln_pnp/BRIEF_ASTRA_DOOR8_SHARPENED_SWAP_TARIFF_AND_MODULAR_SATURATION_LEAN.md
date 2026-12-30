# BRIEF: Door 8A — Sharp Arithmetic Tensor Complexity Tariff Constant (`72 -> 36 -> Optimal c*`) & Exact Modular Saturation Theorem in Pure-`Init` Lean 4.33.1 + Exact-$\mathbb{Q}$ LP Oracle

## Context & Direct Motivation
Our Round 2 audit of `constantterm/gln`'s arithmetic tensor complexity lower bound (`ASTRA_ROUND2_GLN_PINGPONG_REPORT.md` §4–5 & `FALSE_BEDROCK_PEEL_GLN_ROUND2_ASTRA.md`) uncovered TWO razor-sharp, 100% standalone mathematical breakthroughs embedded in the heart of the `Seed.claim` → `World L` → `ShtukaOf` spine:

1. **Sharpening `SwapArrayLowerBound` (`SupportingFunctionalsPrice/Main.lean`):**
   - `gln` proves a quadratic swap tariff bound $x \ge \left(\frac{\gamma^3 \log 2}{72}\right)\rho^2$ from the $n \times n$ subdivided wire-price grid ($d_{0n}+d_{n0}\ge 1+\gamma$, $d_{00}+d_{nn}\le 1$, adjacent step $\le 1/n$, broken row paths $\le 1$).
   - Round 2 discovered a **factor-2 strengthening from $\frac{\gamma^3 \log 2}{72}$ to $\frac{\gamma^3 \log 2}{36}$** (from tightening $d_{ij} \le 1$ instead of $d_{ij} \le 2$!) AND raised Round-3 Challenge 1: **What is the TRUE EXACT SHARP CONSTANT $c^*(\gamma, n)$ in the finite projected LP ($n = 2, 3, 4, 5, 6, 8$, $\gamma \in (0, 1]$) and in the asymptotic continuum limit $n \to \infty$?!** Can `72 -> 36` be sharpened even further (e.g. `18`, `16`, `8`, or exact quadratic-program / Monge-grid optimum), OR is `36` (or some exact rational $p/q$) tight?!
2. **Exact Modular Saturation Theorem vs Extreme-Point Counterexample (`Cube/Volumes/Main.lean`):**
   - Round 2 proved that **extremality alone fails** to force Boolean modularity $\delta(Z) + \delta(Z^c) = \delta(\mathrm{univ})$ (explicit counterexample: extreme rank `(1,1)`!), whereas **simultaneous complementary caps ($\delta(Z) \le c(Z)$ and $\delta(Z^c) \le c(Z^c)$) + attained tight total $\delta(\mathrm{univ}) = \dots$** forces exact proportionality / modularity algebraically!
   - Furthermore, the continuum / discrete swap-displacement integral $\Delta = \int_0^\infty (m e^{-a} - 1)_+\,da = m - 1 - \log m > 0$ (for $m > 1$) is the exact positivity engine turning a single $m > 1$ gate-row cost into a strictly positive modular rank volume!

## Primary T⁰ Sources On Disk (READ THESE FIRST!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/ASTRA_ROUND2_GLN_PINGPONG_REPORT.md` (§3, §4, §5, §9!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/FALSE_BEDROCK_PEEL_GLN_ROUND2_ASTRA.md` (Round-3 Handoff Challenges 1 & 2!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/astra_round2_oracle/verify_gln_seed_and_tariff.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/astra_round2_oracle/sources/GaussianModel/Foundations/CostComplexityMeasures/SupportingFunctionalsPrice/Main.lean`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door4_extremal_rigidity/ExtremalRigidityShtuka.lean` (for matching Lean 4.33.1 pure-`Init` style & `autoImplicit false` compatibility with `Foundation-0/math0`!)

## Workspace
Put ALL scripts, Lean 4 proofs, exact LP receipts, and the final report in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door8_tariff_and_saturation/`

## Mission (100% Standalone, Exact-$\mathbb{Q}$ R4 3/3 + Pure-`Init` Lean 4.33.1 ZERO `sorry`!)

### Part 1 — Exact Optimization of the Subdivided Wire-Price Grid (`72 -> 36 -> Exact Optimum c*`)
1. Write a standalone, exact-$\mathbb{Q}$ (`fractions.Fraction` / `int`, ZERO floats, ZERO bare `assert`s) solver `verify_tariff_and_saturation.py`:
   - Reproduce the exact `SupportingFunctionalsPrice` grid axioms on $(n+1) \times (n+1)$ wire prices $d_{ij}$ (including the exact broken-row-path inequalities, symmetry, triangle/adjacent-step $\le 1/n$, $d_{0n}+d_{n0} \ge 1+\gamma$, $d_{00}+d_{nn} \le 1$).
   - **Test BOTH:** (i) whether the exact `exists_rows` constraints genuinely force $d_{ij} \le 1$ (validating `72 -> 36` cleanly!), AND (ii) **exact primal + dual LP optimization** of the maximum worst-case cell excess $\max_{i,j} (d_{i,j+1}+d_{i+1,j}-d_{ij}-d_{i+1,j+1}) / \min(d_{ij}, d_{i+1,j+1})$ AND the telescoping sum $\sum_{i,j} H_{ij}$ for $n = 2, 3, 4, 5, 6, 8$ and $\gamma \in \{1/4, 1/2, 3/4, 1\}$!
   - Explicitly test Round-3 Challenge 1 (`n=2, γ=1`, movable prices -> verify exact rational optimum $t = 2/5$ with primal witness AND exact Farkas dual certificate!) and compute the exact closed-form asymptotic optimum $c^*(\gamma)$ as $n \to \infty$!
   - Also check the **exact connection to `Foundation-0/quotient-lp-bounds`**: formulate the cell-telescoping dual as a 2-cochain / discrete curvature potential on the $n \times n$ grid!

### Part 2 — Exact Modular Saturation & Swap-Displacement Positivity
1. Formalize and exhaustively test the exact Boolean-algebra / lattice modular-saturation theorem:
   - **Positive theorem:** Under simultaneous complementary upper caps ($\mu(Z) \le c(Z)$ and $\mu(Z^c) \le c(Z^c)$) + subadditivity ($\mu(A \cup B) \le \mu(A) + \mu(B)$) + tight total ($\mu(\mathrm{univ}) = c(Z) + c(Z^c)$), prove exact equality $\mu(Z) = c(Z)$ and exact modularity $\mu(Z) + \mu(Z^c) = \mu(\mathrm{univ})$!
   - **Sharp counterexample (extremality alone fails):** Formalize the exact finite counterexample (e.g., extreme rank `(1,1)` / 2-atom subadditive cone without complementary caps) proving that maximizing $\mu(\mathrm{univ})$ over a compact subadditive polytope does NOT force modularity without the complementary cap!
   - **Exact Algebraic Positivity Certificate for Swap-Displacement (`m - 1 - log m > 0` for $m > 1$):** Using rational Padé / Taylor / Riemann-sum lower bounds (pure $\mathbb{Q}$!), prove the exact elementary lower bound $m - 1 - \log m \ge \frac{(m-1)^2}{2m} > 0$ for all $m > 1$ (and verify tightness near $m = 1^+$!).

### Part 3 — Machine-Verified Pure-`Init` Lean 4.33.1 Proof (`SharpTariffAndSaturation.lean`)
Compile `SharpTariffAndSaturation.lean` using the exact local Lean 4.33.1 toolchain (`$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean` or check `math0/lean/lean-toolchain`) with `-DwarningAsError=true` and `set_option autoImplicit false`, pure `Init` only, **ZERO `sorry`**, **ZERO custom axioms**:
1. Prove the **exact 2D grid telescoping identity** on arbitrary $n \times n$ rational/integer grids:
   $$\sum_{i=0}^{n-1}\sum_{j=0}^{n-1} \bigl(d(i, j+1) + d(i+1, j) - d(i,j) - d(i+1,j+1)\bigr) = d(0, n) + d(n, 0) - d(0, 0) - d(n, n)$$
   (pure `Init`, zero axioms or standard axioms only!).
2. Prove the **sharpened factor-2 (`72 -> 36`) wire-price bound** (and any even sharper bound discovered in Part 1!) directly in Lean 4 from the explicit grid hypotheses!
3. Prove the **exact `n=2, γ=1` primal & dual certificate ($t = 2/5$)** in Lean 4 (pure `Init`, exact rational arithmetic!).
4. Prove the **Simultaneous-Complementary-Cap Modular Saturation Theorem** AND the **Explicit Non-Modular Extreme-Point Counterexample** in Lean 4!
5. Print `#print axioms` for EVERY proved theorem and record full verification receipt (`VERIFICATION.txt`) + 3/3 R4 byte-identical Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s, zero floats)!

## Hard Rules
- Never touch GPU (`CUDA_VISIBLE_DEVICES=""`), keep memory tiny, do NOT run `lake build` (use plain standalone `lean` on pure `Init` just like Door 4 so it takes `< 5s`!).
- End `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door8_tariff_and_saturation/DOOR8_TARIFF_AND_SATURATION_REPORT.md` with `# VERDICT: DOOR8_TARIFF_AND_SATURATION_CERTIFIED`.
