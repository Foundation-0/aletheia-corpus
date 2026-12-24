# Technical Report: Breaking the Unrestricted Finite-Product `Q2 < 100` Wall (`C < 87`, Binary `C < 63`) and the General-Dimension Krein Curvature–Rigidity & Bandelt–Dress Metric Hierarchy

**Workspace:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon-records-spectral/`
**Toolchain:** Pinned Lean `v4.36.0` + Mathlib (`fc4f59e`), `-DwarningAsError=true`, `leanchecker -v` kernel replay, pure exact-$\mathbb{Q}$ Python oracle (`fractions.Fraction`, 3× R4).

---

## Executive Summary

We deliver two completely new, self-contained, zero-`sorry`, kernel-verified Lean `v4.36.0` headline results (three standalone `Foundation-0/math0#200` headliner theorem entries):

1. **HEADLINER 1 (`Q2Sub100Record.lean`, [N2] Breakthrough World Record):**
   - **Unrestricted Heterogeneous Finite-Product `Q2 < 87`:** On every finite heterogeneous product probability space `∏_{i ∈ ι} (A i, p i)` (arbitrary finite nonempty alphabets `A i`, arbitrary heterogeneous marginals `p i` including zero-mass atoms), every Efron–Stein degree-$\le 2$ function `f` with `∀ x, |f x| ≤ B` and `∀ i, nativeInfluence A p f i ≤ M` satisfies
     $$\operatorname{Var}(f)^2 \le \left(2\sqrt{3}(1 + \sqrt{2}) + \frac{24}{25}\right)^2 B^2 M \approx 86.920042\,B^2 M < 87\,B^2 M < 100\,B^2 M.$$
     This **settles the open unrestricted sub-100 target** (`unrestricted_sub100_unconditional`) and sharpens the prior world record (`d3lefts/d3lefts`, $C \approx 105.41623981998771$) by **$> 18.496$ units** (`heterogeneous_q2_sub87_unconditional`, `heterogeneous_q2_le_87_unconditional`, `common_alphabet_q2_sub87_unconditional`, `constant_sub87_strict`).
   - **Heterogeneous Binary/Boolean Finite-Product `Q2 < 63`:** When `∀ i, Fintype.card (A i) ≤ 2` (arbitrary heterogeneous Bernoulli marginals including degenerate `0` and `1`), a 4-point rational square-domain `[0, 1]²` switching identity cuts the section budget from $2(1+\sqrt{2})B$ to $4B$, sharpening the constant to
     $$\operatorname{Var}(f)^2 \le \left(4\sqrt{3} + \frac{24}{25}\right)^2 B^2 M \approx 62.2236\,B^2 M < 63\,B^2 M$$
     (`section_budget_binary_square`, `binary_heterogeneous_q2_sub63_unconditional`, `constant_sub63_strict`).
   - **Exact Sharpness & Controls:** Exact degree-1 sharp constant $C = 1$ (`heterogeneous_q1_sharp_one`, achieved by 1-bit witness `degree1_sharpness_witness`), degree-2 2-bit OR lower bound $C \ge 9/8 > 1$ (`degree2_lower_bound_nine_eighths`), and pointwise simplex switching sharpness control $G(s,t) = 2(1+\sqrt{2})(s-t) - (3+2\sqrt{2})(s^2-t^2)$ achieving $4(1+\sqrt{2})$ (`simplex_section_budget_sharpness`).

2. **HEADLINER 2 (`GeneralDimensionKreinHierarchy.lean`, [N2] Structural Unification & Obstruction Hierarchy):**
   - **Arbitrary-Dimension Krein Curvature–Rigidity Calculus:** Lifts `SignedDefectCalculus` from fixed 2D `ℤ²` to arbitrary finite dimension `Fin n → R` over any strictly ordered commutative ring `[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]` with arbitrary diagonal signature `σ : Fin n → R`: signature-free parallelogram flatness `midDefect σ x y z = 0` (`flat_rigidity_general`), arbitrary $m$-point Schoenberg–Gram identity (`gram_flat_general`, `schoenberg_zero_sum_general`), PSD positivity iff $\sigma \ge 0$ vs indefinite PSD failure while preserving exact flatness (`schoenberg_psd_of_sig_nonneg`, `indefinite_breaks_psd_keeps_flatness`), `Finset`-indexed confinement / CAT(0) flatness / Jordan flux balance (`confinement_finset`, `cat0_conserved_flat_finset`, `defect_balanced_finset`, `offline_forces_opposing_finset`), radical kernel `KreinKer σ` characterization + explicit quotient `KreinQuot σ` descent + strict separation of isotropic cone from radical (`kreinKer_trivial_iff`, `isotropic_cone_strictly_larger_than_radical`, `midDefect_quot_eq_zero`), and non-compact embedded Pell boosts in every indefinite plane of dimension $n \ge 2$ (`planeBoost_fullNorm`, `indefinite_boost_noncompact_general`).
   - **Six-Witness Finite Metric-to-Krein Obstruction Hierarchy (`metric_to_krein_curvature_rigidity_master`):** Strictly separates every tier of finite metrics:
     1. Tripod $K_{1,3}$ (`tripodDist`): metric, tree (4-point condition), cut-cone, **non-Hilbert** ($\det(\text{starKernel}) = -4 < 0$, Schoenberg sum $+6 > 0$), **non-flat in every signature** ($\operatorname{midDefect} = -8$).
     2. Euclidean unit square (`euclidSquarePts`): embeds isometrically in Hilbert $\mathbb{R}^2$, **non-tree** ($2\sqrt{2} > 2$).
     3. Cycle $C_4$ (`c4Dist`): metric, cut-cone (2 splits), **non-tree** (perturbation-stable slack $\varepsilon < 1/2$, `c4_stability`), **non-Hilbert** ($+8 > 0$).
     4. Octahedron $K_{2,2,2}$ (`octDist`): metric (216 triples), exact cut-cone (4 triangle splits of weight $1/2$, zero split-prime residue), **non-tree**, **non-Hilbert** ($+8 > 0$).
     5. 5-point $K_{2,3}$ (`k23Dist`): metric (125 triples), **strictly Bandelt–Dress split-prime** (every nontrivial bipartition has isolation index $0$), **violates cut-cone negative type** ($w = (-1,-2,1,1,1) \implies +2 > 0$), **non-Hilbert** ($+8 > 0$).
     6. 6-point $K_{3,3}$ (`k33Dist`): metric (216 triples), **strictly Bandelt–Dress split-prime** (all 31 nontrivial bipartitions have isolation index $0$), **violates symmetric cut-cone negative type** ($w = (-1,-1,-1,1,1,1) \implies +6 > 0$), **non-Hilbert** ($+8 > 0$).

---

## Headliner 1 — Mathematical Mechanism (`Q2 < 87` & Binary `Q2 < 63`)

### Prior-Art Audit & Law-4 Honest Novelty Classification
- **Prior Art Audited:** `d3lefts/d3lefts` (`ActualSourceQ223802Terminal.lean`, `InfinitePiQ2NativeHeterogeneousTerminal.lean`, `Q299ConditionalAndNoGo.lean`, `ActualSourceOwnedGraph.lean`, `ActualSourceSectionBudgetSharp.lean`) and `facebookresearch/atlas-lean` (`atlas.json`: 0 matches for `efron`, `hoeffding`, `q2`, `105.416`, `bandelt`, `octahedr`, `schoenberg`, `krein`).
- **What Prior Art Proved (`[N0]` Baseline):** `d3lefts/d3lefts` proved $C = (2\sqrt{3}(1+\sqrt{2}) + \text{owner/SOS term})^2 \approx 105.4162398$ using pointwise pair-amplitude owner cover $\sum c_i \le 8B$ and local fourth-moment SOS constant $\beta \approx 0.23802$, leaving `unrestricted_sub100_unconditional` explicitly `"not_proved"`.
- **Our Original Contributions (`[N2]` New Theorems):**
  1. **Knockout 1 — Popoviciu Hilbert-Norm Owner Cover (`∑ c_i ≤ 4B`, halving `8B`):** Instead of bounding `|pairFn i j a b| ≤ pairDelta i j` pointwise, we prove coordinatewise Popoviciu variance on the mean-zero kernel `a ↦ pairFn i j a b`:
     $$\| \operatorname{pairFn}_{ij}(\cdot, b) \|_{L^2(p_i)} \le \frac{1}{2} \Delta_{ij} \qquad (\texttt{pairFn\_hilbert\_norm\_le\_half\_delta}).$$
     Crucially, the shifted-Hilbert fourth-moment inequality ONLY needs the Hilbert norm $\|W_{ij}(b)\|_{H_i} \le c_i$, NOT the pointwise $L^\infty$ norm! Greedy matching peeling on $w_{ij} = \frac{1}{2}\Delta_{ij}$ (`greedy_matching_cover`) combined with uniform sign-vector averaging over $\{±1\}^m$ (`matching_delta_sum_le_four_B`, proving $\sum_{k=1}^m \Delta(u_k, v_k) \le 4B$) immediately yields $\sum_i c_i \le 4B$ (`exists_hilbert_owner_cover_4B`), **cutting the entire additive owner term in half**.
  2. **Clean Inductive Shifted-Hilbert Fourth-Moment Closure (`shifted_hilbert_moments`):** By `Finset.induction_on J`, independent mean-zero increments $W_j(X_j)$ with $\|W_j(b)\|_{H_i} \le c$ satisfy $E[\|Z\|^2] = a^2 + s$ and $E[\|Z\|^4] \le 3(a^2+s)^2 - 2a^4 + 4acs + c^2 s$ with zero quad-sum index machinery.
  3. **Exact 2-Square Rational SOS at $\beta = 6/25$ (`shifted_holder_sos_6_25`):**
     - **Step 1 ($A = 59/50, k = 707/500, r_0 = 221/500$):**
       $$(3 + \tfrac{59}{50} x + x^2) - Q(\theta, x) = (\theta x - \tfrac{707}{500}\theta^2)^2 + \tfrac{151}{250000}\theta^4 + \Big(\tfrac{1707}{250}\theta^3 - 4\theta + \tfrac{59}{50}\Big)x \ge 0$$
       via exact cubic certificate $\tfrac{1707}{250}\theta^3 - 4\theta + \tfrac{59}{50} = \tfrac{1707}{250}(\theta - \tfrac{221}{500})^2(\theta + \tfrac{442}{500}) + \tfrac{114761}{62500000}\theta + \tfrac{24758546}{31250000000} > 0$.
     - **Step 2 ($r = 1 - \tfrac{6}{25}x \in [0, 1]$):**
       $$\left(\frac{6}{25}\right)^2\Big[3 - r^2\big(3 + \tfrac{59}{50}x + x^2\big)\Big] = (1-r)\Big[r(r - \tfrac{77}{100})^2 + \tfrac{321}{1250}(r - \tfrac{4201}{5136})^2 + \tfrac{20323}{20544000}\Big] \ge 0.$$
     Together with elementary double Cauchy–Schwarz $(L^1, L^2, L^4)$ Hölder $t^6 \le u^2 q$ (`weighted_holder_l1_l2_l4`), this gives $t \le \sqrt{3}u + \frac{6}{25}c$. Summing against $\sum c_i \le 4B$ gives additive constant $\frac{24}{25} = 0.96$ (versus $\sim 1.904$ before!).
  4. **Binary Square-Domain 4-Point Rational Switching Identity (`section_budget_binary_square`):** For binary alphabets (`card (A i) ≤ 2`), the upward-flip and downward-flip coordinate sets $S_+, S_-$ are disjoint, enabling independent switching probabilities $(s, t) \in [0, 1]^2$. The exact identity
     $$3\big(G(\tfrac{1}{2}, 0) - G(0, \tfrac{1}{2})\big) + \big(G(\tfrac{1}{2}, 1) - G(1, \tfrac{1}{2})\big) = \sum_i |f(x^{\oplus i}) - f(x)| \le 8B$$
     annihilates all quadratic cross-terms $(s^2, st, t^2)$ identically and halves via Popoviciu to $\sum s_i(x) \le 4B$, giving $C = (4\sqrt{3} + 24/25)^2 < 63$.

### Negative Controls & Scope Boundaries
- **Planted-Error Rejection:** Testing $\beta = 23/100$ in `exact_q_oracle.py` fails Step 2 at $x = 12/5$ (negative value `-663/15625`), confirming tightness near $\beta = 6/25$.
- **Why Pointwise `|f| ≤ B` Cannot Be Replaced by $L^2$/Grothendieck Norms on Heterogeneous Spaces:** For tiny-atom Bernoulli laws ($p = \varepsilon$, $f(1,1) = B$), $\|T\|_{\infty \to 1} = 4\varepsilon^2 B \ll \varepsilon B = \operatorname{Var}/\sqrt{M}$, confirming that pointwise boundedness is structurally needed when coordinate marginals can be arbitrarily small.
- **Honest Scope:** Our Lean theorems hold unconditionally for ALL finite heterogeneous product spaces (including common-alphabet and arbitrary zero-mass marginals). Lifting to countably infinite product measures (`InfinitePi`) via martingale truncation is straightforward analytically and left as a separate measure-theoretic extension; the sharp optimal constant for degree 2 remains open in $[9/8, 86.9201]$.

---

## Headliner 2 — Mathematical Architecture (General-Dimension Krein Hierarchy)

### Prior-Art Audit & Honest Novelty Classification
- **Prior Art Audited:** Local `SignedDefectCalculus.lean` (fixed 2D `ℤ²`, $a x^2 + b y^2$), `SignedDefectDazeBridge.lean`, `DazeContinuumSeam.lean` (`starKernel_det`), `S3_HeadlineAttack.lean` (`Fin 4` $C_4$ stability).
- **Original Contributions (`[N2]`):**
  1. **Arbitrary-Dimension Ring-Generic Krein Calculus:** Full lift from `ℤ²` to `Fin n → R` over any `[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]` with arbitrary `σ : Fin n → R`, adding arbitrary-$m$ Schoenberg–Gram identity/PSD dichotomy, radical `KreinKer σ` & explicit `KreinQuot σ` quotient descent, strict separation of isotropic cone vs radical, `Finset`-indexed confinement/Jordan flux balance, and embedded Pell boost non-compactness in any indefinite plane of any dimension $n \ge 2$.
  2. **Corrected & Complete 6-Witness Bandelt–Dress / Cut-Cone / Schoenberg Hierarchy:** During exact-$\mathbb{Q}$ verification we discovered and corrected a common misconception: the 6-point octahedral metric $K_{2,2,2}$ is **not** split-prime — it decomposes exactly into 4 antipodal triangle splits of weight $1/2$ (zero split-prime residue, hence in the cut cone $\mathcal{C}$ yet neither tree nor Hilbert!). Meanwhile, both 5-point $K_{2,3}$ and 6-point $K_{3,3}$ ARE strictly Bandelt–Dress split-prime (isolation index $0$ on all nontrivial bipartitions) AND violate cut-cone negative type (`k23_not_inCutCone`, `k33_not_inCutCone`). All six witnesses are kernel-certified in `GeneralDimensionKreinHierarchy.lean` and unified in `metric_to_krein_curvature_rigidity_master`.

---

## Verification Receipts

- **`GeneralDimensionKreinHierarchy.lean`** (1,398 lines, 66 theorems, 0 forbidden tokens):
  - `lean -DwarningAsError=true`: **EXIT 0**
  - `leanchecker -v GeneralDimensionKreinHierarchy`: **EXIT 0**
  - All 25 `#print axioms` checks: strictly `⊆ [propext, Classical.choice, Quot.sound]`.
- **`Q2Sub100Record.lean`** (3,523 lines, 49 theorems, 0 forbidden tokens):
  - `lean -DwarningAsError=true`: **EXIT 0**
  - `leanchecker -v Q2Sub100Record`: **EXIT 0**
  - All 17 `#print axioms` checks: strictly `⊆ [propext, Classical.choice, Quot.sound]`.
- **`exact_q_oracle.py`** (388 lines, `fractions.Fraction` only):
  - 3× R4 (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`): **BIT-IDENTICAL PASS**.
  - Self-AST audit: `float_literals = 0`, `bare_asserts = 0`, `banned_imports = []`, `banned_calls = []`, `raw_int_div = 0`.
  - Planted-error rejection (`beta = 23/100` rejected) & Euclidean square control (`energy = 0`): **PASS**.
