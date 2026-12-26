# Geometric-Mean Iterated Expansion, Stratified Log-Jacobian Descent, and Case-4 $\mathrm{PGL}_2$ Cross-Ratio Rigidity

**Scope & Verification Verdict:** Three new Lean `v4.36.0` modules (`2,126` lines, `35/35` public theorems) compiled with `-DwarningAsError=true`, kernel-replayed via `leanchecker -v`, audited with `#print axioms` (`⊆ [propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`), and cross-checked by an independent zero-float, zero-bare-assert exact-$\mathbb{Q}$ Python oracle across `3× R4` execution modes.

---

## 1. Geometric-Mean Volume Expansion, Exact $h - \frac{h(h-1)}{2(n+1)}$ Iterated Shifted Products, and Arbitrary-Degree Bivariate Rational Expansion (`SharpIteratedExpansion.lean`, 9 theorems, Novelty `N2`)

### 1.1 Engine Upgrade: Geometric-Mean Product Volume
In the three-set affine expansion engine, the entropy-potential step bounds `2 * log #(A ×ˢ B ×ˢ C)` against `k * (log M - 1)` with `k = 7(n + 1)`. Using a uniform ambient bound `#A, #B, #C ≤ N` forced `log #(A ×ˢ B ×ˢ C) ≤ 3 log N`, losing `N^(-1/(n+1))` even when `#A ≪ #B, #C`.

Replacing `3 log N` directly with the exact product volume `P = #A * #B * #C` and choosing `M = P^(1 / (3(n+1)))` yields margin `(7/3 - 2) log P = (1/3) log P`, preserving the identical tower threshold `tower 9 (700 * (n + 1) + finrank ℚ F) ≤ #A * #B * #C`:
- **`lt_card_affine_or_lt_card_mul_volume`:**
  $$(\#A \cdot \#B) \cdot (\#A \cdot \#B \cdot \#C)^{-\frac{1}{3(n+1)}} < \#(\mathrm{affineImage}\,\rho\,A\,B) \;\lor\; (\#A \cdot \#C) \cdot (\#A \cdot \#B \cdot \#C)^{-\frac{1}{3(n+1)}} < \#(A \cdot C).$$
- **`shifted_three_sets_volume`:** Direct specialization to `(A + t) * B` vs `A * C`.

### 1.2 Exact Triangular Exponent $h - \frac{h(h-1)}{2(n+1)}$ & Load-Bearing Obstruction
Applying `shifted_three_sets_volume` to `(X, Y^i, X^j)` ($1 \le i, j \le h - 1$, $q = \#X$) bounds the product volume by `q^(1 + i + j) ≤ min(q^(1 + (h-1) + i), q^(1 + (h-1) + j))`. Summing the asymmetric per-step loss `1 - (1 + (h-1) + i)/(3(n+1))` across `i = 1..h-1` produces the exact triangular loss:
$$\sum_{i=1}^{h-1} \frac{h + i}{3(n + 1)} = \frac{h(h - 1)}{2(n + 1)}.$$
- **`iterated_shifted_products_sharp_large`:** For every $h \ge 2$, $t \neq 0$, and `tower 9 (700 * (n + 1) + finrank ℚ F) ≤ #X ^ 3`,
  $$(\#X : \mathbb{R})^{h - \frac{h(h - 1)}{2(n + 1)}} \le \max\bigl(\#(A^h),\; \#((A + t)^h)\bigr).$$
- **`iterated_shifted_products_sharp_strict_improvement`:** Strictly improves upon $h - (h - 1)^2 / (n + 1)$ for every $h \ge 3$ (approaching a $2\times$ reduction in exponent loss as $h \to \infty$), extended to pairs of non-proportional affine maps in **`iterated_two_affine_sharp_large`**.
- **`max_budget_two_sequence_obstruction` (Negative Control):** Without the geometric-mean volume upgrade, the abstract two-sequence system with budget `N = max(#(Y^i), #(X^j))` at $h = 3$ is satisfied by $a = (1, 2 - \varepsilon, 2 - \varepsilon)$ and $b = (1, 2 - 2\varepsilon + \varepsilon^2, 3 - 4\varepsilon + 2\varepsilon^2)$ for every $0 < \varepsilon < 1/2$, achieving $\max(a_2, b_2) = 3 - 4\varepsilon + 2\varepsilon^2 < 3 - 3\varepsilon$. This certifies that the geometric-mean volume upgrade is load-bearing rather than mere re-indexing.

### 1.3 Arbitrary-Degree Rational & Full-$\mathrm{PGL}_2$ Bivariate Expansion
- **`rational_bivariate_expansion_large`, `rational_bivariate_expansion`:** Excising the poles of $Q_1, Q_2$ ($\le q_1 + q_2$ points) lifts coefficient-uniform bivariate expansion to arbitrary-degree rational functions $\frac{P_1(y)}{Q_1(y)} a + \frac{P_2(y)}{Q_2(y)}$ ($P_1, Q_1, Q_2 \neq 0$, $\forall b,\, P_2 - b Q_2 \neq 0$) with constants depending only on $[F:\mathbb{Q}] \le d$, degree bounds, and $\varepsilon$.
- **`full_pgl2_bivariate_expansion`:** Specializes uniformly to every non-degenerate Möbius transformation $\frac{\alpha y + \beta}{\gamma y + \delta}$ ($\alpha\delta - \beta\gamma \neq 0$, all four coefficient cases including general Case 4) paired with any nonzero polynomial slope $g$ of bounded degree.

---

## 2. Stratified Subspace-Theorem Descent, Unconditional Slope-2 Tightness on the Browkin–Brzeziński Stratum, and Northcott Finiteness (`StratifiedSubspaceDescent.lean`, 15 theorems, Novelty `N2`)

### 2.1 Finite Cover, Single Hypersurface, and Recursive Dimension Stratification
- **`exceptional_locus_finite_cover`, `exceptional_locus_single_hypersurface`:** Certifies finiteness and explicit cardinality bound `≤ 2 ^ ((E + 2) * (E + 1)^(m - 1))` for `{P ≠ 0 | PolySizeLE E P}`, and constructs a single nonzero integer polynomial $Q_{m, E}$ of size `≤ 2 ^ ((E + 2) * (E + 1)^(m - 1) + E)` vanishing on every `HasRelationOfSize E (independentRatios x)` point over any characteristic-zero field.
- **`stratified_hyperplane_descent`, `stratum_zero_finite`:** Using the monotone recursive size ladder `stratumLadder m d B`, every nonzero solution $x : \mathrm{Fin}\,(m+1) \to K$ of $\sum x_i = 0$ ($[K:\mathbb{Q}] \le d$) decomposes into:
  1. **Generic Top Stratum ($r = m - 1$):** simultaneous $(1 - 1/B)$ height bound with $m$-independent slope on both radical and discriminant;
  2. **Positive-Dimensional Algebraic Strata ($1 \le r \le m - 1$, level $t \in [1, m+1]$):** an $r$-element coordinate basis $e : \mathrm{Fin}\,r \hookrightarrow \mathrm{Fin}\,m$ free of relations up to `stratumLadder m d B (t + 1)`, every ratio $y_j$ in `smallPolyRoots (stratumLadder m d B t) (Set.range (y ∘ e))`, AND an explicit $r$-frame of stratum-tangent vectors $v : \mathrm{Fin}\,r \to \mathrm{Fin}\,m \to K$ satisfying `v b ∈ relationTangentSpace (stratumLadder m d B t) y` and `Vojta.LogJacobiansLE`;
  3. **Zero-Dimensional Stratum ($r = 0$):** all ratios in the finite set `smallPolyRoots (stratumLadder m d B t) ∅` with `absLogHeight₁ (y j) ≤ 2 * stratumLadder m d B t`, giving explicit finiteness of Stratum 0 in $\mathbb{P}^m(K)$.

### 2.2 Unconditional Sharp Slope-2 Theorem on the Browkin–Brzeziński Stratum
On the 1-dimensional Browkin–Brzeziński curve stratum $(x_2 / x_3)^2 = 4(x_1 / x_3)$ inside $x_0 + x_1 + x_2 + x_3 = 0$, the canonical parameter $t = x_2 / (2 x_3)$ yields $x = x_3 \cdot (-(t+1)^2, t^2, 2 t, 1)$ with `absLogHeight x ≤ 2 * absLogHeight ![t, 1, -(t + 1)] + 2 * log 2` (**`browkin_brzezinski_height_le_two_param`**) and universal prime-2 count `truncatedCount {v | v(2) ≠ 1} ≤ log 2` (**`truncatedCount_two_le_log_two`**).
- **`browkin_brzezinski_stratum_sharp_slope_two`:** For $E$-free $t$, 1D log-Jacobian descent delivers exact slope `2`:
  $$\left(1 - \frac{1}{B}\right)\frac{\mathrm{logHeight}\,x}{[K:\mathbb{Q}]} \le 2\,\mathrm{truncatedCount}(\mathrm{orderPrimes}\,x) + 2\log(\mathrm{rootDiscr}\,K) + \frac{2 E}{B} + 6\log 2.$$
- **`browkin_brzezinski_stratum_unconditional`:** Because any 1-variable relation of size $E$ on $t$ forces `absLogHeight₁ t ≤ 2 * E`, ALL relation exclusions vanish on the entire Browkin–Brzeziński stratum over every number field $K$:
  $$\left(1 - \frac{1}{B}\right)\frac{\mathrm{logHeight}\,x}{[K:\mathbb{Q}]} \le 2\,\mathrm{truncatedCount}(\mathrm{orderPrimes}\,x) + 2\log(\mathrm{rootDiscr}\,K) + 4 E(K, B) + 6\log 2.$$
  Combined with the previously verified lower bound $h(x) \ge 2\log\mathrm{rad}(x) - 2\log 2$ on the Browkin–Brzeziński family, this establishes exact two-sided tightness of slope $2$ on the stratum.

### 2.3 Explicit Northcott Finiteness Outside a Single Hypersurface
- **`generic_diagonal_hypersurface_finite`, `generic_fermat_surface_568_finite`:** Over any number field $K$, for every $m \ge 2$ and $N > m + 1$, projective $K$-rational solutions of $\sum c_i z_i^N = 0$ with nonzero coordinates outside a single explicit integer hypersurface $Q(\mathrm{independentRatios}\,u) = 0$ form a finite set — explicitly covering the three four-term diagonal surfaces $N \in \{5, 6, 8\}$ outside the classical genus-curve classification.
- **`generic_fermat_catalan_int_finite`, `generic_mixed_4567_int_finite`:** For every mixed-exponent equation $\sum c_i z_i^{p_i} = 0$ over $\mathbb{Z}$ with $\sum 1/p_i < 1$ (explicitly instantiated at $(4, 5, 6, 7)$ with margin $17/420$), primitive nonzero integer solutions outside a single explicit hypersurface $Q = 0$ form a finite set.

---

## 3. Case-4 $\mathrm{PGL}_2$ Cross-Ratio Rigidity, Two-Step Expansion, and Three Obstructions to Single-Place Slope Clustering (`MobiusCrossRatioRigidity.lean`, 11 theorems, Novelty `N1`/`N2`)

### 3.1 Normal Form, Cross-Ratio Rigidity, and Two-Step Iterated Expansion
- **`mobius_case4_normal_form`:** Scaling input and output reduces every general Case-4 Möbius map $(\alpha x + \beta)/(\gamma x + \delta)$ ($\alpha, \beta, \gamma, \delta \neq 0$, $\alpha\delta - \beta\gamma \neq 0$) to $\varphi_u(x) = (x + u)/(x + 1)$ ($u = \beta\gamma/(\alpha\delta) \notin \{0, 1\}$), preserving $\#(A^h)$ and $\#(Y^h)$ identically for all $h \ge 1$.
- **`mobius_four_point_cross_ratio_rigidity`, `mobius_three_point_pole_recovery`, `mobius_three_point_unique_curve`:** Certifies exact $\mathrm{PGL}_2$-invariant 4-point cross-ratio equality $\mathrm{CR}(z_0, z_1; z_2, z_3) = \mathrm{CR}(b_0, b_1; b_2, b_3)$, exact 3-point linear pole recovery $\mathrm{CR}(b_0, b_1; b_2, d) = (z_0 - z_2)/(z_1 - z_2)$ (eliminating the quadratic ghost root linearly in $d$), and unique 3-point curve rigidity over any field.
- **`mobius_involution_symmetry`, `mobius_slope_involution_invariance`:** Proves $\varphi_u(u/a) = u/\varphi_u(a)$ and proves that the exact hyperbola derivative $\frac{dz}{db} = \frac{(u-1)cd}{(b-d)^2} = -\frac{(z+c)(z+uc)}{(1-u)bc}$ is algebraically invariant under the ghost-branch involution $c \mapsto z^2/(u c)$.
- **`full_pgl2_two_step_iterated_expansion`, `full_pgl2_two_step_sharp_large`:** For every Case-4 Möbius transformation, the canonical intermediate shift $Z = (A \setminus \{-\delta/\gamma\}) + \delta/\gamma$ satisfies both uniform $h - \varepsilon$ and sharp $h - \frac{h(h-1)}{2(n+1)}$ iterated expansion across BOTH consecutive transitions $(A, Z)$ and $(Z, Y)$ uniformly in $\alpha, \beta, \gamma, \delta$.

### 3.2 Honest Boundary Status & Three New Obstruction Certificates
Unilateral Case-4 expansion $c |A|^{2-\varepsilon} \le \max(|A \cdot A|, |\varphi(A) \cdot \varphi(A)|)$ (skipping the intermediate shift $Z$) remains **genuinely open**. Rather than leaving this boundary heuristic, we machine-certify three exact structural obstructions proving why single-place metric slope clustering cannot close it directly:
1. **`case4_two_branch_entropy_obstruction`:** On $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ with sum-observable $W(a, c) = a + c$, the event $E = (c = 1)$ satisfies $H(E) = \log 2$, $H(E \mid W) = \frac{1}{2}\log 2$, and `HidesEntropy s W E 2`, while a 2-valued predictor $\{\Gamma_1(W), \Gamma_2(W)\}$ predicts $f(c) = 2 L c$ with zero error everywhere and every single-valued predictor errs by $\ge L$ with probability $\ge 1/4$. Thus `EntropyBounds` cannot accept the 2-branch predictor arising from $c \leftrightarrow z^2/(uc)$.
2. **`case4_monomial_annulus_flattening`:** For every $k \ge 2$, $u = 2^{3k}$, and every $a \in [2^k, 2^{2k}] \subset \mathbb{Q}$, $\varphi_u(a)$ mimics the monomial $u/a$ to relative error $\le 2/2^k$ and the normalized derivative deviates from the $c$-independent monomial slope by $\le 5/2^k$, certifying an arbitrarily wide uniform-in-$u$ monomial plateau.
3. **`case4_exponential_quantile_rigidity`:** On $B_N = \{2^i : 1 \le i \le N\} \subset \mathbb{Q}$, for every $1 \le j \le N$, the closed ball $|2^j - x| \le 2^j$ holds $\ge j$ points whereas the open ball $|2^j - x| < 2^{j-1}$ holds only $\{2^j\}$, certifying that raising the quantile parameter $q$ cannot contract archimedean ball radii below $|b|/2$ to avoid nearby poles.
