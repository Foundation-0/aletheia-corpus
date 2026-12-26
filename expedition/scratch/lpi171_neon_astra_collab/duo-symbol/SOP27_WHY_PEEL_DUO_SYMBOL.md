# SOP-27 Retrodictive Why-Peel & False-Bedrock Sieve (T1–T4): Hilbert-Book Signed-Inertia Stack

**Scope:** Layer-by-layer retrodictive peel of `REPORT_duo-symbol.md`, `DuoSymbolMaster.lean`, and all 20 local Lean 4.36.0 modules (`Apex.lean`, `Book.lean`, `BookMaster.lean`, `BookMetric.lean`, `BookMinimum.lean`, `BookPath.lean`, `BookStar.lean`, `BookSupport.lean`, `DuoSymbolMaster.lean`, `FoldDefect.lean`, `FoldStar.lean`, `Fourteen.lean`, `PickDet.lean`, `PickInertiaWinding.lean`, `PickPhase.lean`, `SignedBarrier.lean`, `StarBorder.lean`, `StarInertia.lean`, `StarPick.lean`, plus the new bonus tightening module `TiltedSharp.lean`) together with `DazeCounting.lean` (**21/21 modules covered = 100%**).

---

## 0. Verdict Tally & Executive Summary

| Probe Target | Sub-Claim / Mechanism | Verdict | Core Finding |
|---|---|---|---|
| **(a1)** Signed-arm lower bounds | $2 + 8\sqrt{r} < n_{\min}(r)$ and ($r \ge 12$) $2r + \frac{2r}{r - 2\sqrt{r} - 1} < n_{\min}(r)$ (`SignedBarrier.lean:82`, `DuoSymbolMaster.lean:60`) | **`TRUE_BEDROCK`** (for $r \le 7$, exact!) / **`FALSE_BEDROCK_SUSPECT`** (for tightness at $r \ge 8$) | Minimal-axiom stripping shows it uses only Reshetnyak 1-sided Lipschitz + superadditivity on opposite arms + $r+1$ test directions ($e_j, \mathbf{1}$). Exact at $r \in \{1..7\}$, but blind to $\mathbf{1}^\perp$ mixed tests at $r \ge 8$. |
| **(a2)** General upper bound $n_{\min}(r) \le 8r + 3$ | `StarPick.lean:180`, `DuoSymbolMaster.lean:38` | **`FALSE_BEDROCK_SUSPECT` (SHATTERED & CRACKED)** | Artifact of restricting correlations to the axis-only box $[-1, 0]$ on $x = \mathbf{1}$. Dropping to tilted rows in the negative orthant (`TiltedSharp.lean:177,267,561`) crushes $8r+3 \to 3r$ ($r \ge 10$) and to $8\lfloor r/3\rfloor + 3(r\bmod 3) + 5 \le \frac{8}{3}r + 5 < 3r$ ($r \ge 19$), while closing **five new exact minima** $n_{\min}(3)=16$, $n_{\min}(4)=19$, $n_{\min}(5)=20$, $n_{\min}(6)=22$, $n_{\min}(7)=24$ in Lean 4.36.0! |
| **(a3)** Exact minima $n_{\min}(1)=11, n_{\min}(2)=14$ | `DuoSymbolMaster.lean:97,104`, `BookMinimum.lean:22`, `StarBorder.lean:49`, `Fourteen.lean:13` | **`TRUE_BEDROCK`** (now extended to $r \in \{1..7\}$ via `TiltedSharp.lean:286-345`) | Complete cone witnesses + signed lower barrier match identically for $r = 1,2,3,4,5,6,7$: $n_{\min}(r) = 11, 14, 16, 19, 20, 22, 24$. |
| **(b1)** Ordered-fold identity & saturation $2\Delta_{\mathrm{int}} = (8r+2)^2$ | `FoldDefect.lean:72`, `FoldStar.lean:63`, `DuoSymbolMaster.lean:177,267` | `Fold.conservation`: **`TRUE_BEDROCK`**; `2Δ_int = (8r+2)²`: **`FALSE_BEDROCK_SUSPECT`** | `conservation` is universal for all `CatZeroCone`s. In contrast, $(8r+2)^2$ is just $(n-1)^2$ evaluated at the non-optimal odd count $n=8r+3$ on *normalized* unit arms; under unequal prime-log dilations `logArm` (`DuoSymbolMaster.lean:200`), right-associated folding is order-dependent and does not enter `Fold.internal`. |
| **(b2)** Four-way inertia–rank–winding equality & prime-log weights | `PickDet.lean:105,129`, `StarInertia.lean:71,104`, `PickPhase.lean:27`, `PickInertiaWinding.lean:39`, `DazeCounting.lean:36` | Algebraic four-way equality for finite Blaschke products: **`TRUE_BEDROCK`**; "prime-log" & zeta-winding framing: **`FALSE_BEDROCK_SUSPECT`** | Cauchy–Blaschke–Vandermonde `det F ≠ 0`, Grassmann–Sylvester `weighted_index`, and finite-product `uniform_turn` are rock-solid (`PURE_MATHLIB` + faithful `NegIndex`). Primality supplies only $\log p_i > 0$ (any nonzero weights $\ell_i \ne 0$ work by Sylvester congruence); `DazeCounting.lean:47` (`count_squeeze`) is decoupled from any analytic Rouché comparison with $\zeta(s)$. |
| **(c1)** Dual-cone minimax $P_Q(x,y) = \min_{t \ge_Q y, \|t\|=\|y\|} \langle x, t\rangle$ for non-polyhedral $Q$ | `BookPath.lean:9,19,79`, `BookSupport.lean:12,52,73`, `BookMetric.lean:37,70`, `Book.lean:31,66` | Minimax law on closed convex cones: **`TRUE_BEDROCK`**; `[ProperSpace H]` requirement: **`FALSE_BEDROCK_SUSPECT`** | **Nothing breaks for non-polyhedral closed convex cones** (Lorentz/SOC, PSD cone $S_+^d$ satisfy `Seam` verbatim!). `[ProperSpace H]` (`BookPath.lean:7`) is finite-dimensional convenience; weak compactness of closed balls in any Hilbert space still attains $\min_{p \in Q}(\|x-p\| + \|y-p\|)$. |
| **(c2)** Dropping convexity, scaling (cone), or Hilbert definiteness (indefinite/Krein ambient) | `BookPath.lean:79-103`, `BookSupport.lean:16-36`, `BookMetric.lean:37-60` | **`TRUE_BEDROCK` (genuine structural obstructions)** | Dropping convexity breaks `Seam.normal` (`BookPath.lean:79`) and Reshetnyak gluing; dropping cone scaling breaks `‖turn x y p‖ = ‖y‖` (`BookSupport.lean:36`) and `low_scale` (`BookSupport.lean:62`); making the ambient inner product **indefinite (Krein/Lorentzian)** catastrophically destroys `dist_triangle`, coercivity in `attained`, and the sign of `directional` (`BookPath.lean:71`). Indefinite signature must emerge *across* positive-definite Hilbert sheets, never inside them. |

**Summary Verdict Counts:** **6 `TRUE_BEDROCK`** components, **5 `FALSE_BEDROCK_SUSPECT`** components (1 already **shattered and replaced** by Lean 4.36.0 theorems in `TiltedSharp.lean`).

---

## 1. Full Architecture Dependency Peel & Law-3 Trust-Boundary Audit

Every module in the stack peels cleanly down to Mathlib (`RealInnerProductSpace`, `Matrix`, `Polynomial`, `Filter.Tendsto`) plus two small foundational interfaces (`CatZeroCone` and `DazeCounting`).

### Layer 0 — Bare Axioms & External Foundations
1. **`CatZeroCone`** (imported from `Lib.CatZero.Basic` / `Lib.CatZero.Opposite`, self-contained in PR as `CatZeroCone.lean`): bare operator axioms `inner_eq`, `inner_smul_left`, `inner_add_inner_le`, `inner_coneAdd_self_le`, `IsOpposite`. Trust tag: `CUSTOM_DEF_FAITHFUL` (standard Bridson–Haefliger / Berg–Nikolaev / Reshetnyak axioms; non-vacuously inhabited by `Apex`, `Book`, `HalfLine`, `Prod`).
2. **`DazeCounting.lean:12-60`**: `phase`, `phase_coordinates`, `phase_velocity`, `velocity_negative`, `full_turn` (explicit calculus of $-\pi - 2\arctan(u/d)$), plus standalone `count_squeeze` (`DazeCounting.lean:47`) and `lattice_hit` (`DazeCounting.lean:53`). Trust tag: `PURE_MATHLIB` (non-vacuous).

### Layer 1 — Pure Algebraic & Analytic Core (`PURE_MATHLIB`, Zero Cone Dependence)
- **`StarBorder.lean:11-100`**: `pivot`, `shear`, `pivot_remainder` (exact $8k\,s_n$ algebraic identity), `pivot_nonneg` ($n \le 10$), `pivot_eleven` ($-1/9$ witness); `cone_pivot_nonneg` (`StarBorder.lean:84`) bridges to `CatZeroCone`.
- **`StarPick.lean:13-220`**: `Arms`, `corr`, `schur`, `liftTest`, `star_residual`, `star_negative`, `invProd`, `regular`, `feature`, `feature_formula`, `inverse_pick_star`, `starSolve_right`, `schur_eq`, `sharp_arms` (`8r+3` inside $[-1,0]$), `orthant_negative`, `arm_count`.
- **`Fourteen.lean:6-42`**: `pyCorr` (Pythagorean $(3,4,5)$ rows), `fourteen` ($S = -\frac{1}{25} I_2$), `pick_fourteen`, `py_unique` (uniqueness inside the 2-axis + 1-exchanged-pair ansatz).
- **`PickDet.lean:6-135`**: `den`, `num`, `factors`, `evalDet`, `vand_step`, `eval_step`, `coeff_det`, `feature_determinant`, `det_ne` (exact cleared Cauchy–Blaschke–Vandermonde determinant, repeated $d_k > 0$ allowed).
- **`PickPhase.lean:8-40`**: `phaseSum`, `speed`, `phase_derivative`, `uniform_turn` (uniform-height limit $-2\pi r$).
- **`StarInertia.lean:10-134`**: `NegIndex` (`IsGreatest` over strictly negative subspaces — `CUSTOM_DEF_FAITHFUL`, equivalent to Sylvester negative index by `index_of_projection`), `starQ`, `borderQ`, `solveMat`, `complete_square`, `weighted_index`.
- **`PickInertiaWinding.lean:11-90`**: `pick`, `pick_neg`, `FourWay`, `master`, `master_general`, `master_fourteen`, `prime_weights`.

### Layer 2 — Concrete CAT(0) Geometry, Gluing & Curvature Defect
- **`FoldDefect.lean:9-76`**: `total`, `row`, `gram`, `excess`, `internal`, `cross`, `conservation` (`FoldDefect.lean:72`).
- **`Apex.lean:11-285`**: 6-sheet apex gluing (`Apex.cone`), `prodCone`, `halfLine`, concrete 11-arm witness `Eleven.witness` (`Apex.lean:273`).
- **`FoldStar.lean:10-75`**: `product_opposite`, `same_split` (antipodal obstruction ruling out pure `WithLp 2 (X × Y)` for $r \ge 2$), `flat_signed`, `starGram`, `even_zero`, `star_defect`.
- **`BookPath.lean:9-105`**: `Seam H`, `attained`, `gap`, `low`, `Dominates`, `support`, `directional`, `normal`.
- **`BookMetric.lean:9-108`**: `Book Q κ`, `inc`, `shared`, `path`, `metric`, `complete` (`[Fintype κ]` + `[ProperSpace H]`), `pair`, `both`.
- **`BookSupport.lean:8-92`**: `turn`, `unfold_at`, `support_at`, `low_add`, `low_scale`, `low_turn`.
- **`Book.lean:13-88`**: `SumExists`, `same`, `across`, `exists_sum`, `Book.cone : CatZeroCone (Book Q κ)`.
- **`BookStar.lean:10-101`**: `orthant`, `Space`, `pad`, `polar`, `far`, `arm`, `test`, `unit`, `opposite`, `iso`, `linear`, `test_pair`.

### Layer 3 — Barriers, Masters & New Tightening (`TiltedSharp.lean`)
- **`SignedBarrier.lean:8-289`**: `score`, `shift`, `col_shift`, `row_bound`, `optimize`, `combined_barrier` (Regime I + Regime II), `flat_row`, `cone_barrier`.
- **`BookMaster.lean:11-65`**: `Realized`, `realize`, `pyRows`, `fourteenCone`, `axisRows`, `generalCone`.
- **`BookMinimum.lean:11-56`**: `feasible` ($r=2$), `sharp_fourteen`.
- **`DuoSymbolMaster.lean:20-281`**: `feasibleDim`, `general_feasible` ($8r+3$), `feasible_lower_bounds`, `sharp_eleven`, `sharp_fourteen`, `TestLaw`, `test_law`, `ordered_odd`, `logArm`, `PrimeGeometry`, `prime_log_fourteen`, `prime_log_general`.
- **`TiltedSharp.lean:23-610` (NEW BONUS MODULE)**: `feasibleDim_of_rows`, `tilted_residual_neg`, `tilted_feasible`, `feasible_three_r`, `feasible_three_r_plus_seven`, `sharp_three` ($16$), `sharp_four` ($19$), `sharp_five` ($20$), `sharp_six` ($22$), `sharp_seven` ($24$), `block3_quad_lower`, `block_cs`, `block_coeff_ineq`, `block_residual_neg`, `feasible_sub_three` ($8\lfloor r/3\rfloor + 3(r\bmod 3) + 5 \le \frac{8}{3}r + 5$ for $r \ge 19$).

---

## 2. T1–T4 False-Bedrock Sieve on the Three Core Probes

### Probe (a): The Signed-Arm Gap $2 + 8\sqrt{r} < n_{\min}(r) \le 8r + 3$

1. **T1 — Minimal-Axiom Stripping (Stage A → Bare Operator):**
   Peeling `DuoSymbolMaster.lean:60-95` and `SignedBarrier.lean:249-289` reveals that `feasible_lower_bounds` uses **zero** properties of `Book`, completeness, or Blaschke kernels. It strips cleanly to three bare algebraic conditions on the correlation matrix $c_{ji} = \langle u_i, Y e_j\rangle$:
   - Row norm bound $\sum_{j=1}^r c_{ji}^2 \le 1$ (from Reshetnyak 1-sided Lipschitz `inner_sub_inner_le` applied to $p_j = \max(c_{ji}, 0)$, $m_j = \max(-c_{ji}, 0)$ on the isometric orthant, `SignedBarrier.lean:249`).
   - Pairwise opposite bound $c_{ji} + c_{jl} \le 0$ for $i \ne l$ (from `inner_add_inner_le` on $u_i \∔ u_l = 0$, allowing at most ONE positive entry per coordinate $j$, `SignedBarrier.lean:21`).
   - Strict Schur negativity tested on **only $r + 1$ vectors**: the $r$ basis vectors $e_1, \dots, e_r$ (summed into `diag`) and the single all-ones vector $\mathbf{1}$ (`joint`, `SignedBarrier.lean:87-88`).

2. **T2 — Constraint-Drop Counterfactual Inversion (Shattering $8r + 3$):**
   Why did `DuoSymbolMaster.lean:38` stop at $8r + 3$? Because `StarPick.lean:180` (`sharp_arms`) enforced the axis-only box $c_i \in [-1, 0]$ for the single vector $x = \mathbf{1}$ (giving $4$ copies of $-e_j$ plus $4r+3$ zero arms, minimizing $m^2/(m-2)$ at $m=4 \implies 8$).
   **Dropping the axis-only constraint** immediately exposes $8r + 3$ as **`FALSE_BEDROCK_SUSPECT` — now formally shattered in `TiltedSharp.lean`:**
   - **Tilted-Orbit Bypass (`TiltedSharp.lean:74,177`):** Take $2r$ axis arms ($-e_j$ twice each), $r$ symmetric tilted arms $a_j = -(b e_j + c\sum_{k \ne j} e_k)$ with $b = \frac{s + (r-1)\delta}{r}$, $c = \frac{s-\delta}{r}$, $0 < \delta < s < \sqrt{r}$, $s^2 + (r-1)\delta^2 \le r$, and $z = n - 3r$ zero arms. The residual splits **identically** into two orthogonal nonpositive squares:
     $$\operatorname{residual}\!\left(\|x\|^2, Ax\right) \;=\; -\frac{\delta^2}{2r}\big(r\|x\|^2 - (\mathbf{1}\cdot x)^2\big) \;-\; \frac{s^2(n-2) - r(2+s)^2}{2r(n-2)}(\mathbf{1}\cdot x)^2 \;<\; 0$$
     whenever $n \ge 3r$ and $n > r + 4\sqrt{r} + 6$ (`tilted_feasible`). Since $(r + 4\sqrt{r} + 6) - (2 + 8\sqrt{r}) = (\sqrt{r} - 2)^2$ is tangent to the Regime-I barrier at $r = 4$ and stays below the next integer ceiling throughout $r \in \{2,3,4,5,6,7\}$, this single theorem immediately proves:
     $$n_{\min}(3) = \mathbf{16}, \quad n_{\min}(4) = \mathbf{19}, \quad n_{\min}(5) = \mathbf{20}, \quad n_{\min}(6) = \mathbf{22}, \quad n_{\min}(7) = \mathbf{24},$$
     and **$n_{\min}(r) \le 3r$ for all $r \ge 10$** (`TiltedSharp.lean:267-345`).
   - **Sub-$3r$ Block Bypass (`TiltedSharp.lean:352,561`):** Partition $\operatorname{Fin} r$ into $m = \lfloor r/3\rfloor$ blocks of size 3 and $t = r \bmod 3$ singletons. Each 3-block uses **8 exact rational rows** built from the $(5,12,13)$ Pythagorean triple ($-e_0, -e_0, -e_1, -e_1, -e_2, -\frac{5}{13}e_0-\frac{12}{13}e_2, -\frac{5}{13}e_1-\frac{12}{13}e_2, -\frac{6}{13}(e_0+e_1)$), with row norms $\le 1$, **uniform column sum $-37/13$**, and exact sum-of-squares excess (`TiltedSharp.lean:370`):
     $$Q_3(x) - 2\|x\|^2 - \frac{40}{169}(x_0+x_1+x_2)^2 = \frac{25(x_0-x_1)^2 + \frac{1}{13}(13(x_0+x_1)+36x_2)^2 + \frac{706}{13}x_2^2 + 4(x_0+x_1+x_2)^2}{338} > 0.$$
     Each leftover singleton uses $(-1, -1, -11/13)$ (matching the **exact** column sum $-37/13$ with excess $121/169 > 120/169$), and **5 diagonal arms** $-\frac{1}{\sqrt{r}}\mathbf{1}$ crush the $\mathbf{1}$-mode for every $r \ge 19$ (`3613 r - 14430\sqrt{r} - 3990 > 0`), proving:
     $$n_{\min}(r) \;\le\; 8\lfloor r/3\rfloor + 3(r\bmod 3) + 5 \;\le\; \frac{8}{3} r + 5 \;<\; 3r \qquad (\forall\, r \ge 19).$$

3. **T3 — Higher-Order Unextracted Residuals:**
   The remaining asymptotic gap is now narrowed from $[2, 8]$ to **$2 \le \liminf_{r\to\infty} n_{\min}(r)/r \le \limsup_{r\to\infty} n_{\min}(r)/r \le 8/3$**. Two unextracted residuals remain:
   - *Upper side (higher-rank block frames):* Numerical optimization shows $b = 4$ admits $10 = 2b+2$ nonpositive unit rows with $\lambda_{\min}(A^\top A) \approx 2.115 > 2$ (slope $5/2$) and $b = 5$ admits $12 = 2b+2$ rows with $\lambda_{\min} \approx 2.038 > 2$ (slope $12/5$), pointing to $\lim_{r\to\infty} n_{\min}(r)/r = 2$.
   - *Lower side ($\mathbf{1}^\perp$ multi-vector bottleneck):* At $r = 8$, Regime I gives $2 + 8\sqrt{8} = 24.63 \implies n \ge 25$, while `tilted_feasible` achieves $26$; converged gradient optimization over $r=8, n=25$ stalled at $\lambda_{\max}(S) > 0$. Extracting a $\mathbf{1}^\perp$-sensitive trace/frame inequality (beyond the $r+1$ test vectors $\{e_j, \mathbf{1}\}$) is the direct bottleneck bypass for $r \ge 8$.

4. **T4 — Trust Boundary:** `feasibleDim` (`DuoSymbolMaster.lean:20`) requires linear arm pairings on the flat orthant; dropping linearity to general superadditive pairings invalidates `flat_row` (`SignedBarrier.lean:249`). Within `feasibleDim`, all lower bounds and all seven exact minima $r \in \{1..7\}$ are `CUSTOM_DEF_FAITHFUL` and non-vacuous.

---

### Probe (b): Fold Saturation $2\Delta_{\mathrm{int}} = (8r+2)^2$ and the Four-Way Prime-Log Equality

1. **Peel of `Fold.conservation` vs `(8r + 2)²`:**
   - `FoldDefect.lean:53,72` (`norm_sq`, `conservation`) is **`TRUE_BEDROCK`**: for ANY `CatZeroCone` and ANY lists $P, N$,
     $$d(\operatorname{total} P, \operatorname{total} N)^2 + 2\operatorname{cross}(P, N) = \operatorname{gram}(P, P) + \operatorname{gram}(N, N) - 2\operatorname{gram}(P, N) + 2\operatorname{internal}(P) + 2\operatorname{internal}(N).$$
   - For $n$ pairwise-opposite unit arms, `FoldStar.lean:27,48,63` and `DuoSymbolMaster.lean:177` prove $2\Delta_{\mathrm{int}} = n(n-2)$ (even $n$) and $2\Delta_{\mathrm{int}} = (n-1)^2$ (odd $n$). Because every opposite pair cancels to $0$, this value is independent of ordering for *equal-norm* arms — **however**, `(8r + 2)²` (`DuoSymbolMaster.lean:267`) is **`FALSE_BEDROCK_SUSPECT`** for two reasons:
     1. It is simply $(n-1)^2$ evaluated at the suboptimal odd arm count $n = 8r + 3$ (under `feasible_three_r`, $2\Delta_{\mathrm{int}}$ drops to $3r(3r-2)$ for even $r$ or $(3r-1)^2$ for odd $r$; under `feasible_sub_three`, to $\approx \frac{64}{9} r^2$).
     2. Under unequal prime-log dilations `logArm p u i = (log p_i) • u_i` (`DuoSymbolMaster.lean:200`), opposite arms do **not** cancel to $0$ (rather $\ell_1 u_1 \∔ \ell_2 u_2 = |\ell_1 - \ell_2| u_{\max}$), so `‖total (logArm ...)‖²` depends strongly on arm ordering and pairing! `DuoSymbolMaster.lean:243,267` evaluates `Fold.internal` strictly on normalized unit arms, not on `logArm`.

2. **Peel of the Four-Way Equality & Prime-Log Weighting:**
   - **T1 Minimal-Axiom Stripping of Primality:** Look at `PickInertiaWinding.lean:39,84` (`master`, `prime_weights`) and `StarInertia.lean:104` (`weighted_index`). The theorem holds for **any** nonzero real weights $\ell_i \ne 0$; primality of $p_i$ is used *solely* to deduce $\log p_i > 0$ (`DuoSymbolMaster.lean:216`). Hence the "prime-log" coupling is **`FALSE_BEDROCK_SUSPECT` as an arithmetic mechanism** (it is Sylvester diagonal congruence $D_\ell^\top G_{\mathrm{unit}} D_\ell$, completely invariant under any positive rescaling of the rays).
   - **Core Four-Way Equality (`PickDet.lean:105,129`, `StarInertia.lean:71,104`, `PickPhase.lean:27`, `PickInertiaWinding.lean:39`):** **`TRUE_BEDROCK`** for finite Blaschke products $B(u) = \prod_{k=1}^r \frac{u - d_k}{u + d_k}$ ($d_k > 0$, arbitrary multiplicities allowed) sampled at $r$ distinct regular points $u_i > \max_k d_k$:
     $$\operatorname{ind}_-(G_{\mathrm{bord}}(\ell)) - 1 \;=\; \operatorname{ind}_-(K_{1/B}) \;=\; \operatorname{rank}(F) \;=\; -\frac{1}{2\pi}\lim_{T\to\infty}\big(\Phi(ds, T) - \Phi(ds, -T)\big) \;=\; r.$$
     Crucial T2 falsifier: if reciprocal pole-zero pairs ($d_i + d_j = 0$, e.g. $\Theta_{1/2}\Theta_2 = 1$) are allowed, `factors` (`PickDet.lean:14`) hits $(-d_i - d_j) = 0$, collapsing $\det F = 0$ and breaking the rank–inertia link.
   - **Winding–Zeta Boundary:** `DazeCounting.lean:47` (`count_squeeze`) is a pure `ℕ` `omega` arithmetic lemma, never analytically linked to $\zeta(s)$ or a Rouché boundary inequality; treating `uniform_turn` as a zeta zero-count is **`FALSE_BEDROCK_SUSPECT`**.

---

### Probe (c): Dual-Cone Minimax $P_Q(x,y) = \min_{t \ge_Q y, \|t\|=\|y\|} \langle x, t\rangle$ — Non-Polyhedral and Indefinite Stress Tests

Peeling `BookPath.lean:9-105`, `BookSupport.lean:8-92`, `BookMetric.lean:9-108`, and `Book.lean:13-88` exposes exactly which hypotheses are bedrock and which are removable:

1. **Non-Polyhedral Closed Convex Cones ($Q$ non-polyhedral in finite-dim $H$):**
   **NOTHING BREAKS — `TRUE_BEDROCK` ALREADY COVERS ALL NON-POLYHEDRAL CLOSED CONVEX CONES!**
   Inspect `Seam H` (`BookPath.lean:9-14`): its fields are solely `closed`, `zero`, `add`, `scale`. Nowhere does `BookPath`, `BookSupport`, `BookMetric`, or `Book` assume $Q$ is polyhedral, finitely generated, or simplicial. Thus:
   - Second-order / Lorentz ice-cream cones $Q = \{(v, t) : \|v\| \le t\} \subset \mathbb{R}^{d+1}$,
   - Positive semidefinite matrix cones $S_+^d \subset \mathrm{Sym}_d(\mathbb{R})$,
   - Smooth strictly convex cones $Q = \{(v, t) : \|v\|_p \le t\}$ ($1 < p < \infty$),
   ALL automatically satisfy `Book.cone : CatZeroCone (Book Q κ)` and the exact dual-cone minimax law `BookSupport.support_at` (`BookSupport.lean:52`) with **zero code changes**!

2. **Infinite-Dimensional Hilbert Spaces (Dropping `[ProperSpace H]`):**
   **`FALSE_BEDROCK_SUSPECT` (finite-dimensional convenience hypothesis).**
   `[ProperSpace H]` (`BookPath.lean:7`) is used in ONLY ONE lemma: `Seam.attained` (`BookPath.lean:19-30`), via strong compactness `(isCompact_closedBall x R).inter_right Q.closed`. In an arbitrary infinite-dimensional Hilbert space $H$ (such as $L^2$ or Hardy space $H^2$), $p \mapsto \|x - p\| + \|y - p\|$ is convex, continuous, and coercive, and a closed convex cone $Q$ is weakly closed (Mazur's lemma), so weak compactness of closed balls STILL guarantees attainment of $p \in Q$! Every subsequent lemma (`normal`, `unfold_at`, `low_turn`, `Book.cone`) is purely inner-product algebraic and never uses `[ProperSpace H]` again (though `BookMetric.complete` still needs `[Fintype κ]` or uniform sheet separation).

3. **Dropping Convexity (`Q.add`) or Cone Scaling (`Q.scale`) — `TRUE_BEDROCK` Obstructions:**
   - *Non-convex $Q$:* `Seam.normal` (`BookPath.lean:79-103`) forms $r = (1-t)p + tq \in Q$. Without convexity, the first-order normal inequality fails, `turn x y p` violates `Q.Dominates`, and Reshetnyak gluing fails to be CAT(0).
   - *Convex non-cone $Q$ (e.g. $Q = [0,1]\times\{0\}$):* `unfold_at` (`BookSupport.lean:16-20`) plugs $q = 0$ and $q = 2p \in Q$ into `Seam.normal` to force $d(y,p)\langle x-p, p\rangle + d(x,p)\langle y-p, p\rangle = 0$, which yields norm-preservation $\|{\rm turn}(x,y,p)\| = \|y\|$ (`BookSupport.lean:36`). Without scaling closure, $2p \notin Q$ breaks norm-preservation and `low_scale` (`BookSupport.lean:62`): the glued space stays CAT(0) but ceases to be a `CatZeroCone`.

4. **Indefinite Ambient Inner Product (Krein / Lorentzian Space) — `TRUE_BEDROCK` Catastrophic Obstruction:**
   Replacing `[InnerProductSpace ℝ H]` with an indefinite Krein form $[x, y] = \langle Jx, y\rangle$ breaks the entire pipeline at four independent layers:
   1. `BookMetric.metric` (`BookMetric.lean:37`): $[x - y, x - y]$ can be negative or zero for $x \ne y$ (null cone), destroying metric space axioms and `dist_triangle`.
   2. `Seam.attained` (`BookPath.lean:19`): coercive minimization fails along null/timelike rays (reverse triangle inequality in Minkowski signature flips infimum to supremum).
   3. `Seam.normal` (`BookPath.lean:94-103`): both the elementary inequality $ab(a'+b')^2 \le (a+b)(ba'^2 + ab'^2)$ and the quadratic remainder $t^2 [q-p, q-p]$ in `directional` (`BookPath.lean:71`) require $[q-p, q-p] \ge 0$; a negative-signature seam perturbation flips the sign of `directional`, destroying `Dominates` and superadditivity `low_add`.
   4. **Cross-Domain Exact-Operator Transfer Conclusion:** This formal obstruction explains why Hilbert-Book realization works: positive-definite Hilbert sheets glued along a closed convex cone $Q$ **generate** the indefinite Lorentzian $(n-1, 1, 0)$ star metric and rank-$r$ Krein–Pick negative inertia $(0, r, 0)$ *emergently via CAT(0) curvature superadditivity*, bypassing the impossibility of a direct indefinite Krein-Book.

---

## 3. Concrete Next Theorem Targets & Falsifiable Stage-1 Kill Gates

1. **Target 1 — Asymptotic Optimal Slope $\lim_{r\to\infty} n_{\min}(r)/r = 2$ (Higher-Rank Block Theorem):**
   - *Statement:* For every block size $b \ge 3$, construct $2b + 2$ nonpositive unit-norm rows in $\mathbb{R}_{\le 0}^b$ with equal column sums and $A^\top A \succ 2 I_b$, yielding $n_{\min}(r) \le (2 + 2/b) r + O_b(1)$ and hence $\lim_{r\to\infty} n_{\min}(r)/r = 2$.
   - *Stage-1 Falsifiable Kill Gate:* Run exact rational verification on $b = 4$ ($10$ rows) and $b = 5$ ($12$ rows) enforcing equal column sums $A^\top \mathbf{1} = -c_0 \mathbf{1}$ AND $A^\top A \succ 2 I_b$. If the equal-column-sum constraint forces $\lambda_{\min}(A^\top A) \le 2$ for $b = 4$ at $10$ rows, the $2b+2$ uniform-column ansatz is falsified.

2. **Target 2 — Exact Resolution of $n_{\min}(8) \in \{25, 26\}$ and $n_{\min}(9) \in \{27, 28\}$ ($\mathbf{1}^\perp$-Aware Barrier):**
   - *Statement:* Tighten `SignedBarrier.combined_barrier` (`SignedBarrier.lean:82`) by incorporating the $\mathbf{1}^\perp$ orthogonal projection trace $\operatorname{tr}(P_{\mathbf{1}^\perp} A^\top A P_{\mathbf{1}^\perp}) > 2(r-1)$ alongside `diag` and `joint` to determine whether $n_{\min}(8) = 26$ (ruling out $25$) or whether an asymmetric 25-arm witness exists.
   - *Stage-1 Falsifiable Kill Gate:* Solve the exact SDP/bilinear relaxation of $S \prec 0$ over $\|a_i\|_2 \le 1, a_{ij} \le 0$ at $(r, n) = (8, 25)$ and $(9, 27)$ with dual Farkas/SOS certificate; finding a single rational matrix with `ldl_inertia_q(S) == (0, 8, 0)` kills $n_{\min}(8) = 26$, whereas an exact dual multiplier certifies $n_{\min}(8) = 26$.

3. **Target 3 — Infinite-Dimensional Hilbert-Book `CatZeroCone` (`Seam.attained` via Weak Compactness):**
   - *Statement:* Drop `[ProperSpace H]` from `BookPath.lean:7`, `BookMetric.lean:27`, `BookSupport.lean:5`, and `Book.lean:10`, proving `Seam.attained` for any `[CompleteSpace H]` Hilbert space via weak compactness of closed bounded convex sets, enabling direct gluing of infinite-dimensional RKHS / Hardy $H^2$ sheets along non-polyhedral cones.
   - *Stage-1 Falsifiable Kill Gate:* Check whether `BookMetric.complete` (`BookMetric.lean:70`) survives for infinite index sets `κ` when sheets meet only along $Q$: a Cauchy sequence hopping across infinitely many sheets at shrinking distance to $Q$ converges in $Q$, whereas a non-closed union of sheets without uniform angle separation could fail completeness if `Fintype κ` is dropped without a metric-gluing control.
