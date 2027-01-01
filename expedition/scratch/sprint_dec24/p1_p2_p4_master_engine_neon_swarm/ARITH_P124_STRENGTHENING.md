# Strengthening the Shared P1 + P2 + P4 Master Engine Across the Arithmetic Conjecture Cluster

This report strengthens the shared `P1 + P2 + P4` engine underlying the `[REDACTED_SECRET:private_org_ref]` arithmetic proof architecture.

Tightening a single bare invariant in `P1` (multi-place weighted persistence), `P2` (coercivity and CAT(0) curvature gap), or `P4` (thin-tail and Lipschitz defect control) improves quantitative bounds across multiple arithmetic conjectures simultaneously.

Every strengthening proved here is paired with exact rational witnesses, independent drop-one counter-models, and an explicit boundary separating unconditional bare-operator proofs from upstream conditional inputs.

## 1. Shared Bottleneck and Unified Quantitative Interface

In `lsernau/abc-lean` (commit `6b1a33c`), six target theorem modules share an exact 490-module import intersection anchored at `AdelicModel.nonempty`.

These cover Riemann, Dirichlet GRH, and Dedekind ERH; Artin, Dedekind, and Brauer; rational and number-field `abc`; Vojta's conjecture; and effective Zilber-Pink.

Upstream `AdelicModel.nonempty` enters at two explicit call sites: prime-sum intersections (`New/Zeta/CastelnuovoSeveri.lean`) and height-scale extraction (`New/WittVanishing/DigitHeight/Scales.lean`). Both routes meet inside `New/Lift/Height/Lipschitz.lean` and `New/Lift/FullNorm/Criterion.lean`.

Previous structural analysis isolated a qualitative uniqueness core (`PillarIntersectionMaster.lean`): cofinal detection (`P1`), a lower coercivity bound (`P2`), a matched upper comparison (`P3`), and an eventual strict gap (`P4`).

That qualitative lemma proves extinction of distinct pairs, yet gives no explicit dependence of the extracted rigidity bound on place weights, coercivity margins, or tail defect rates.

To sharpen the engine quantitatively and align arithmetic, continuum, and motivic instantiations on one interface, fix a type `X` of admissible objects and rational readouts `dist`, `obs`, and `budget` on `X x X x N`, governed by `(omega, gamma, eps)`:

1. **P1 (Weighted Scale and Place Persistence):** `omega > 0`, and for every `x != y` and `N`, there exists `n >= N` with `dist(x, y, n) > 0`.

2. **P2 (Coercivity Lower Bound):** `gamma > 0`, and whenever `dist(x, y, n) > 0`, one has `omega * gamma * dist(x, y, n) <= obs(x, y, n)`.

3. **P4 (Controlled-Defect Upper Bound):** `0 <= eps < omega * gamma`, and on every active scale `n`, `obs(x, y, n) <= budget(x, y, n) + eps * dist(x, y, n)`.

Setting the **master collapse margin** to `M := omega * gamma - eps > 0` yields the universal quantitative estimate on every active scale:

$$M \cdot \mathrm{dist}(x, y, n) \le \mathrm{budget}(x, y, n), \qquad \mathrm{dist}(x, y, n) \le \frac{\mathrm{budget}(x, y, n)}{\omega \gamma - \varepsilon}.$$

Whenever `budget(x, y, n) < M * dist(x, y, n)` eventually (for instance when `budget = 0` from a product formula or holomorphy), persistence `P1` forces `x = y`.

Whenever a discrete integrality floor `x != y => dist(x, y, n) >= delta_min > 0` holds, any finite budget strictly below `M * delta_min` forces `x = y` immediately without taking `n -> infinity`.

**Honest scope.** All theorems proved here are unconditional for the bare operator structures (`BareRankModule`, `BarePlaceModule`, `BareIntegralStructure`, `BareCatZeroCone`, `BareAdelicHeight`, `IsEnvelope`, and `P124System`) and for the finite rational models verified in [verify_arith_p124.py](verify_arith_p124.py).

No unconditional proof of `abc`, Vojta, Zilber-Pink, ERH, Artin, or Dedekind is claimed here; downstream transfer remains conditional on upstream global input hypotheses and semantic definitions.

---

## 2. Lemma 1 (P4 + P1): Joint Modular Contraction Envelope Strengthening

### 2.1 Collapsing Exponential Lipschitz Blowup from `2^k` to `O(k)`

In `Definition/AdelicSlope.lean` (mirroring `New/Lift/Height/Lipschitz.lean:555`), the Pasch-Hausdorff height envelope `H_Lambda` satisfies a submodularity transfer with local fall `T` of Lipschitz constant `G >= 0`:

$$H_\Lambda(x \sqcap y) + H'_{\Lambda'}(x \sqcup y) + \bigl(T(x) + T(y) - T(x \sqcup y) - T(x \sqcap y)\bigr) \le H''_{\Lambda''}(x) + H''_{\Lambda''}(y).$$

Upstream establishes this with $\Lambda''_{\mathrm{old}} = \Lambda + \Lambda' + 3G$ because the proof splits modular contraction into two separate bounds, $d(x \sqcap y, \xi \sqcap \eta) \le d(x, \xi) + d(y, \eta)$ and $d(x \sqcup y, \xi \sqcup \eta) \le d(x, \xi) + d(y, \eta)$.

Under $k$ iterated applications from $(\Lambda_0, G)$ with $\Lambda = \Lambda'$, that separate split doubles the constant at every step: $\Lambda_k^{\mathrm{old}} = 2^k \Lambda_0 + 3(2^k - 1)G$.

However, `Definition/Premodule.lean` (`dist_mapSup_add_dist_infComap_le`) already proves a **joint sum contraction** with zero additional axioms for every matrix $t$:

$$d(t x + y, t \xi + \eta) + d(x \cap t^{-1} y, \xi \cap t^{-1} \eta) \le d(x, \xi) + d(y, \eta).$$

Specialising to $t = I$ (or retaining general $(f, g) = (x \cap t^{-1} y, t x + y)$ for generalised Bost slope envelopes) yields the sharpened transfer directly.

**Theorem 1A (Joint Modular Contraction Envelope, L1 Metric).** Assume $d(f(x, y), f(\xi, \eta)) + d(g(x, y), g(\xi, \eta)) \le d(x, \xi) + d(y, \eta)$, $H$ is $\Lambda$-Lipschitz, $H'$ is $\Lambda'$-Lipschitz, $T$ is $G$-Lipschitz ($\Lambda, \Lambda', G \ge 0$), and the pairwise witness inequality holds on $W$. Then `IsEnvelope` transfers at

$$\Lambda''_{L^1} = \max(\Lambda, \Lambda') + 2G.$$

*Proof.* For any witnesses $(\xi, c), (\eta, c') \in W$, combine the variation bounds on $H$, $H'$, and $T$:

$$(\Lambda + G)\,d\bigl(f(x,y), f(\xi,\eta)\bigr) + (\Lambda' + G)\,d\bigl(g(x,y), g(\xi,\eta)\bigr) + G\bigl(d(x,\xi) + d(y,\eta)\bigr)$$
$$\le \bigl(\max(\Lambda, \Lambda') + G\bigr)\Bigl(d\bigl(f(x,y), f(\xi,\eta)\bigr) + d\bigl(g(x,y), g(\xi,\eta)\bigr)\Bigr) + G\bigl(d(x,\xi) + d(y,\eta)\bigr)$$
$$\le \bigl(\max(\Lambda, \Lambda') + 2G\bigr)\bigl(d(x,\xi) + d(y,\eta)\bigr).$$

Taking the greatest lower bound over $(\xi, c)$ and $(\eta, c')$ gives the envelope inequality at $\Lambda''_{L^1} = \max(\Lambda, \Lambda') + 2G$.

Under $k$-fold iteration from $(\Lambda_0, G)$, growth becomes linear: $\Lambda_k^{\mathrm{new}} = \Lambda_0 + 2kG$ instead of $2^k \Lambda_0 + 3(2^k - 1)G$. At $(\Lambda_0, G) = (1, 1)$ and $k = 10$, the Lipschitz constant drops from `4093` to `21`.

**Exact Witnesses and Zero-Slack Sharpness.**

- *Modular diamond `M3` (`Definition/Witnesses.lean`):* With $\Lambda = \Lambda' = G = 1$, witness list `[(bot, 1), (l0, 5/4), (l1, 5/4), (top, 1)]`, and non-modular `1`-Lipschitz $T$ (`submodularGap = 1/2`), Theorem 1A lowers $\Lambda''$ from `5` to `3`. At the unlisted line `l2`, the envelope drops from `7/2` to `5/2`, while all 25 pairs in `M3 x M3` pass.

- *Boolean 3-cube sharpness witness:* On `{0, 1}^3` with Hamming metric, $G = \Lambda = \Lambda' = 1$, 3-bit XOR parity $T(u) = u_1 \oplus u_2 \oplus u_3$, and $W = \{((1,0,1), 0), ((0,1,1), 0)\}$, every witness inequality holds tightly.

- *Zero slack:* At $(x, y) = ((1,0,0), (0,1,0))$, both sides equal `6` at $\Lambda'' = 3$, whereas any $\Lambda'' < 3$ (tested at `2999/1000`) fails strictly. Thus $\max(\Lambda, \Lambda') + 2G$ is optimal under L1 joint modular contraction.

- *General matrix contraction:* Exhaustive exact checks confirm $d(t A + B, t A' + B') + d(A \cap t^{-1} B, A' \cap t^{-1} B') \le d(A, A') + d(B, B')$ across non-identity matrices over $\mathbb{F}_2^2$ and $\mathbb{F}_3^2$.

### 2.2 Exact L2 Metric Boundary (`NO_FORCED_LINK`)

On quantile sorting filtrations equipped with the CAT(0) L2 distance $d_2$, pointwise min and max obey squared joint contraction $u^2 + v^2 \le a^2 + b^2$ rather than $u + v \le a + b$.

**Theorem 1B (L2 Rational Cauchy-Schwarz Envelope and Counter-Model).** If $u^2 + v^2 \le a^2 + b^2$, then for any rational $q \ge 0$ with $q^2 \ge (\Lambda + G)^2 + (\Lambda' + G)^2$, the envelope transfers at $\Lambda''_{L^2} = q + G$.

For $\Lambda = \Lambda' = G = 1$, choosing $q = 17/6$ ($q^2 = 289/36 > 8$) gives $\Lambda''_{L^2} = 23/6 < 5$, cutting $k$-fold growth from $2^k$ to $(17/12)^k$ (real rate $2^{k/2}$).

**Strict `NO_FORCED_LINK` Boundary:** The L1 constant $\max(\Lambda, \Lambda') + 2G$ fails in L2. In $\mathbb{R}^2$ with Euclidean norm, taking $x = (1, 1)$, $\xi = (0, 0)$, and $y = \eta = (0, 1)$ gives $a^2 = 2$, $b^2 = 0$, $u^2 = 1$, $v^2 = 1$, so $u^2 + v^2 = a^2 + b^2$ holds while $(u + v)^2 = 4 > 2 = (a + b)^2$.

### 2.3 Independent-Rank Tensor Contraction in Deconstructed Fields

In Martin H. Weissman's *The Galois Theory of Deconstructed Fields* (`02-rank-and-metric.tex`, Proposition `prop:continuous-operations`), tensor products satisfy the ambient arity bound $d(X \otimes Y, X' \otimes Y') \le |J|\,d(X, X') + |I|\,d(Y, Y')$.

In any deconstructed field (`06-deconstructed-fields.tex`), independent pairs obey multiplicative rank $\mathrm{rk}(X \otimes Y) = \mathrm{rk}(X)\,\mathrm{rk}(Y)$.

**Proposition 1C (Independent-Rank Tensor Lipschitz Sharpening).** Let $(X, X') \in \mathcal{L}_I^2$ and $(Y, Y') \in \mathcal{L}_J^2$ have disjoint $\Omega$-supports so that $(X, Y)$, $(X', Y')$, $(X, Y')$, $(X', Y)$, and $(X \cap X', Y)$ are independent.

Since $(X \cap X') \otimes Y \subseteq (X \otimes Y) \cap (X' \otimes Y)$, one obtains $d(X \otimes Y, X' \otimes Y) \le \mathrm{rk}(Y)\,d(X, X')$. Combining both triangle routes gives:

$$d(X \otimes Y, X' \otimes Y') \le \min\bigl(\mathrm{rk}(Y)\,d(X, X') + \mathrm{rk}(X')\,d(Y, Y'),\; \mathrm{rk}(Y')\,d(X, X') + \mathrm{rk}(X)\,d(Y, Y')\bigr).$$

Exhaustive exact checks over $\mathbb{F}_2^2$ subspaces yield 560 strict improvements out of 625 quadruples. On lines of rank `1/2`, the coefficient halves (`1` vs `2`), and for $k$-fold independent tensor powers of rank `1/2`, the bound drops from $k$ to $k (1/2)^{k-1}$ (`5/256` vs `10` at $k = 10$).

**Load-Bearing Independence Boundary (`NO_FORCED_LINK`):** Independence is essential. If $Y = X$ shares the same support with $\mathrm{rk}(X) = 1/2$ and $X' = Y' = 0$, then $X \otimes X = X \cap X = X$ has rank `1/2`.

This gives $d(X \otimes X, 0 \otimes 0) = 1/2 > 1/4 = \mathrm{rk}(0)d(X, 0) + \mathrm{rk}(X)d(X, 0)$, whereas Weissman's ambient bound $1/2 + 1/2 = 1$ remains valid.

Separately, global sections $X, Y \in \Gamma(\mathcal{L}_I)$ have integral rank (`eq_of_dist_lt_one`), supplying a hard `P1` persistence floor $X \ne Y \Rightarrow d(X, Y) \ge 1$.

In `P124System`, any finite budget below $M$ immediately forces $X = Y$. Paired with Galois fixed-subgroup approximation (`d(X, hX) <= eps => exists Y in K_I, d(X, Y) <= 2*eps`), any two global sections sharing a common $Y \in \mathcal{K}_I$ collapse to equality for $\varepsilon < 1/4$.

Outside $\Gamma(\mathcal{L}_I)$, rich fractional-rank subspaces of rank $1/n$ ($n \ge 2$) refute any uniform $d \ge 1$ floor.

---

## 3. Lemma 2 (P1 + P4): Discrete Concavity of Truncated Local Indices and Exceptional-Place Decay

In `Definition/PlaceLattices.lean`, an integral structure `L : BareIntegralStructure M P R` defines the depth-$n$ truncated index $I(n) := \mathrm{truncatedIndex}(t, S, n)$ with step increment $\Delta(n) := I(n + 1) - I(n)$.

Previous formalisations proved only the uniform rank window $0 \le \Delta(n) \le \dim(t S)$ (`truncatedIndex_succ_sub_le`), giving the coarse multi-place bound $I_{\mathrm{tot}}(m) - I_{\mathrm{tot}}(n) \le (m - n)(\sum w_{\mathfrak{p}})\dim(t S)$.

**Theorem 2A (Discrete Concavity of `truncatedIndex`, Zero Extra Axioms).** In every `BareIntegralStructure M P R`, for every integral $t$, subobject $S$, and $n \in \mathbb{N}$,

$$\Delta(n + 1) = I(n + 2) - I(n + 1) \le I(n + 1) - I(n) = \Delta(n).$$

*Proof.* Set $J_m := t(\mathrm{lat}(S, m)) + B_m$ and $B_m := \pi^m o^\kappa$. By `basePow_inf_twist_lat` at shift $k = 1$, $\mathrm{lat}(S, n + 1) = o^\iota \cap \pi^{-1}\mathrm{lat}(S, n + 2) \le \pi^{-1}\mathrm{lat}(S, n + 2)$.

Applying the monotone automorphism $\pi = \mathrm{twist}\,1$ yields $\pi\,\mathrm{lat}(S, n + 1) \le \mathrm{lat}(S, n + 2)$. Because `twist 1` commutes with `mapSup`, `infComap`, and $t$ and sends $B_n \mapsto B_{n+1}$, one has $\pi(J_{n+1} \cap B_n) \le J_{n+2} \cap B_{n+1}$.

Since `val_twist` shifts every valuation by the constant $-|\kappa|$,

$$\mathrm{val}(J_{n+1} \cap B_n) - \mathrm{val}(B_{n+1}) = \mathrm{val}\bigl(\pi(J_{n+1} \cap B_n)\bigr) - \mathrm{val}(B_{n+2}) \le \mathrm{val}(J_{n+2} \cap B_{n+1}) - \mathrm{val}(B_{n+2}).$$

Substituting into `truncatedIndex_sub_eq_exact` yields $\Delta(n + 1) \le \Delta(n)$.

Three quantitative corollaries follow directly:

1. **One-Step Global Saturation:** If $I(n_0 + 1) = I(n_0)$, then $0 \le \Delta(m) \le \Delta(n_0) = 0$ for all $m \ge n_0$. Thus a single adjacent depth check certifies $I(m) = I(n_0)$ for every $m \ge n_0$ (exact zero depth tail).

2. **Active-Slope Multi-Place Ceiling:** For every $0 \le n \le m$, once a place saturates ($\Delta_{\mathfrak{p}}(n) = 0$) it drops out of the active ceiling completely:

$$I_{\mathrm{tot}}(m) - I_{\mathrm{tot}}(n) \le (m - n)\sum_{\mathfrak{p} \in s} w_{\mathfrak{p}}\,\Delta_{\mathfrak{p}}(n) \le (m - n)\Bigl(\sum_{\mathfrak{p} \in s} w_{\mathfrak{p}}\Bigr)\dim(t S).$$

3. **Uniform-Budget Exceptional-Place Measure Decay:** Since $I_{\mathfrak{p}}(n) = \sum_{k=0}^{n-1} \Delta_{\mathfrak{p}}(k) \ge n\,\Delta_{\mathfrak{p}}(n-1)$, any uniform height budget $B(Q) := \eta(\mathrm{src}\,Q) + \mathrm{hadamardSize}(Q) - \eta(\ker Q) \ge I_{\mathrm{tot}}(n)$ controls every depth $n \ge 1$ and quantum $\delta > 0$:

$$\sum_{\mathfrak{p} \in s} w_{\mathfrak{p}}\,\Delta_{\mathfrak{p}}(n-1) \le \frac{B(Q)}{n}, \qquad \sum_{\mathfrak{p} \in s : \Delta_{\mathfrak{p}}(n-1) \ge \delta} w_{\mathfrak{p}} \le \frac{B(Q)}{n\,\delta}.$$

In particular, every place with weight $w_{\mathfrak{p}} > B(Q)/(n\delta)$ is forced to saturate strictly before depth $n$.

**Exact Witnesses and Drop-One Counter-Models.**

- *CoreBridge pair at `p = 5`:* `5I` (Smith exponents `(1, 1)`) gives $I = (0, 2, 2, 2)$ and $\Delta = (2, 0, 0)$ (saturated at $n = 1$). By contrast, `[[3, -4], [4, 3]]` (same determinant `25` and Gram matrix `25I`, Smith exponents `(0, 2)`) gives $I = (0, 1, 2, 2)$ and $\Delta = (1, 1, 0)$ (half slope at $n = 0$, saturated at $n = 2$).

- *Exhaustive non-diagonal $\mathbb{Z}_p^2$ grid:* Across all `2,076` nonsingular non-diagonal $2 \times 2$ integer matrices with entries in `[-3, 3]` at $p \in \{2, 3, 5\}$, concavity, one-step saturation, and direct mod-$p$ quotient counts match identically.

- *Non-diagonal 4-way presentation gap at `p = 5`:* For `t = [[3, -4], [4, 3]]` and $U = \mathrm{span}((2, 1))$, the 4-way index gap `(I_Z + I_V) - (I_P + I_Q)` equals `+1` at depth $1$ and `0` at depth $2$ with zero pairings, and is strictly refuted when mismatched pairing `pP = 2` is inserted.

- *Two-place and eight-prime witnesses:* On `twoPlaces` ($p \in \{2, 3\}$, weights `(1, 2)`, $t = 18$), $I_{\mathrm{tot}} = (0, 3, 5, 5)$ and the active slope cap drops `3 -> 2 -> 0`. For $N = 2^4 \cdot 3^3 \cdot 5^2 \cdot 7 \cdot 11$ across 8 primes ($B = 13631/1000$), $\sum w_p \Delta_p(n-1) \le B/n$ forces early saturation at every $n = 1..7$.

- *Counter-models:* Dropping `IsRay` permits $I = (0, 0, 2)$ ($\Delta(0) = 0 < 2 = \Delta(1)$), breaking both concavity and one-step saturation. Dropping $\delta > 0$ permits the profinite continuous-rank sequence $I(n) = 1 - 2^{-n}$, which is concave and bounded by `1` yet never saturates ($n_{\mathrm{sat}} = \infty$).

---

## 4. Lemma 3 (P2): Tree-Orthogonal CAT(0) Bessel and Hierarchical Schur Coercivity

In `Definition/CatZero.lean`, `BareCatZeroCone` formalises the non-associative, non-cancellative cone sum $\dotplus$ over `Q` and proves 1-variable Cauchy-Schwarz. Two-block and tree-indexed coercivity extend this to multi-window digit families and Harder-Narasimhan filtrations without assuming a Hilbert space.

**Theorem 3A (Exact 2-Block CAT(0) Gram-Schur Coercivity).** In any `BareCatZeroCone X`, let $s, e_1, e_2 \in X$ have $2 \times 2$ Gram matrix $G$ with $\det G = \|e_1\|^2\|e_2\|^2 - \langle e_1, e_2 \rangle^2 > 0$, and set $v = (\langle s, e_1 \rangle, \langle s, e_2 \rangle)^T$. Whenever $a^* = G^{-1} v$ satisfies $a_1^*, a_2^* \ge 0$,

$$v^T G^{-1} v \le \|s\|^2 - d\bigl(s, (a_1^* \cdot e_1) \dotplus (a_2^* \cdot e_2)\bigr)^2 \le \|s\|^2.$$

*Proof.* Apply `distSq_coneAdd_le`, `normSq_smul`, and `inner_smul_left` to $d(s, (a_1^* \cdot e_1) \dotplus (a_2^* \cdot e_2))^2 \le \|s\|^2 + (a^*)^T G a^* - 2 (a^*)^T v = \|s\|^2 - v^T G^{-1} v$.

**Theorem 3B (Depth-D Binary Cone-Tree CAT(0) Bessel Coercivity).** Let $e_1, \dots, e_{2^D} \in X$ have $\|e_i\|^2 > 0$ and be aggregated along a depth-$D$ binary cone-sum tree where every merge at level $d \in \{1, \dots, D\}$ obeys $2\langle U, V \rangle \le \theta_d (\|U\|^2 + \|V\|^2)$ with $\theta_d \ge 0$. Set

$$\gamma_{\mathrm{hier}}(D) := \prod_{d=1}^D \frac{1}{1 + \theta_d} > 0.$$

Then for every $s \in X$,

$$\gamma_{\mathrm{hier}}(D) \sum_{i=1}^{2^D} \frac{\max(\langle s, e_i \rangle, 0)^2}{\|e_i\|^2} \le \|s\|^2.$$

Whenever $\sum_{d=1}^D \theta_d < 1$, induction gives the exact rational floor $\gamma_{\mathrm{hier}}(D) \ge 1 - \sum_{d=1}^D \theta_d$.

For geometric level decay $\theta_d = c r^d$ ($0 < r < 1$, $c r / (1 - r) < 1$), matching dyadic block-spin coupling decay on hierarchical trees, $\gamma_{\mathrm{hier}}(D) \ge 1 - \frac{c r}{1 - r} > 0$ holds uniformly as $D \to \infty$, and shrinking any $\theta_d$ strictly raises $\gamma_{\mathrm{hier}}$.

*Proof.* Induction on tree depth using `normSq_coneAdd_eq` bounds the root sum $R$ of scaled leaves $a_i \cdot e_i$ ($a_i \ge 0$) by $\|R\|^2 \le \gamma_{\mathrm{hier}}^{-1} \sum_i a_i^2 \|e_i\|^2$.

Repeated superadditivity `inner_add_inner_le` gives $\langle s, R \rangle \ge \sum_i a_i \langle s, e_i \rangle$. Applying `distSq_eq` and choosing $a_i^* := \gamma_{\mathrm{hier}} \max(\langle s, e_i \rangle, 0) / \|e_i\|^2 \ge 0$ completes the square in `Q`.

**Exact `M3` Non-Hilbertian Boundary (`NO_FORCED_LINK`).** Pairwise orthogonality ($\langle e_i, e_j \rangle = 0$ for $i \ne j$) is insufficient for $k \ge 3$ in a `BareCatZeroCone`.

On the modular diamond `M3`, the three line indicator filtrations $1_{l_0}, 1_{l_1}, 1_{l_2}$ each have $\|1_{l_i}\|^2 = 1/2$ and pairwise $\langle 1_{l_i}, 1_{l_j} \rangle = 0$, yet for $s = 1_\top$ ($\|1_\top\|^2 = 1$),

$$\sum_{i=0}^2 \frac{\langle 1_\top, 1_{l_i} \rangle^2}{\|1_{l_i}\|^2} = \frac{3}{2} > 1 = \|1_\top\|^2,$$

refuting naive $\gamma = 1$. The cause is strict superadditivity: $\langle 1_{l_0} \dotplus 1_{l_1}, 1_{l_2} \rangle = \langle 1_\top, 1_{l_2} \rangle = 1/2 > 0$.

Applying Theorem 3B with merge couplings $\theta_1 = 0$ and $\theta_2 = 2(1/2)/(1 + 1/2) = 2/3$ yields $\gamma_{\mathrm{hier}} = 3/5$. The residual distance $d(1_\top, \frac{3}{5}(1_\top \dotplus 1_{l_2}))^2 = 1/10$ gives exact attainment: $(3/5)(3/2) + 1/10 = 9/10 + 1/10 = 1$.

For geometric coupling $r = 3/4, c = 1/5$, $\sum_{d=1}^\infty \theta_d = 3/5 < 1$ gives the uniform floor $\gamma_{\mathrm{hier}}(D) > 2/5$ for all $D \ge 1$.

---

## 5. Lemma 4 (P1 + P2 + P4): Simultaneous Multi-Cluster Collapse and Honest Obstruction Walls

Plugging Lemmas 1 to 3 into the shared `P124System` triple `(omega, gamma, eps)` yields simultaneous quantitative sharpening across the arithmetic cluster.

**Theorem 4 (Simultaneous Multi-Cluster Monotonicity and Geometric Thin-Tail Cutoff).**

1. *Simultaneous sensitivity:* If $\omega' \ge \omega > 0$, $\gamma' \ge \gamma > 0$, $0 \le \varepsilon' \le \varepsilon$, and $\omega' \gamma' - \varepsilon' > \omega \gamma - \varepsilon > 0$, then $M' := \omega'\gamma' - \varepsilon' > M := \omega\gamma - \varepsilon > 0$, strictly tightening $\mathrm{budget}/M' < \mathrm{budget}/M$ by the factor $M'/M > 1$ across every instantiation simultaneously.

2. *Geometric thin-tail cutoff (`P4`):* If $\mathrm{obs}_{\mathrm{core}}(n) \ge \omega\gamma\,\mathrm{dist}(n)$ and $\mathrm{tail}(n) \le C r^n\,\mathrm{dist}(n)$ ($0 < r < 1$) above baseline defect $\varepsilon_0 < \omega\gamma$, then for every $n \ge n_{\mathrm{cut}} := \min\{n : C r^n < \omega\gamma - \varepsilon_0\}$, the margin $M(n) = \omega\gamma - \varepsilon_0 - C r^n$ is positive.

At $\omega = \gamma = 1$, $\varepsilon_0 = 1/5$, $C = 2$, $r = 3/4$, exact arithmetic gives $n_{\mathrm{cut}} = 4$ (`81/256 < 2/5 < 27/64`).

### 5.1 Downstream Arithmetic Instantiations

| Conjecture cluster | Shared `P124System` role `(omega, gamma, eps)` | Simultaneous strengthening from Lemmas 1 to 3 | Exact rational witness in verifier |
|---|---|---|---|
| `abc` and Vojta | `omega = 1`, `gamma` from HN and rank-1 polar coercivity, `eps` from Witt slope defect and envelope inflation | Tightening `96/r` to `(48(1+j/D)+2/D)/r` lowers `eps_abc`; Lemma 1 collapses `2^k -> O(k)`; Lemma 2 tightens ramification depth caps | At `D = r = 6144, j = 2900`: `eps` drops `749/1536 -> 9125857/18874368`, raising `M = 1 - eps` and shrinking `1/M`; rank-1 polar `det(I + u v^T/t) = 1 + v^T u/t` vs double pole `1/t^2` |
| ERH, Artin, and Dedekind | `omega = \|w_hat(rho)\|`, `gamma = gamma_hier` (Lemma 3), `eps = eps_exc(n) + eps_lip` (Lemmas 1 and 2) | Lemma 1 cuts `k`-window inflation; Lemma 2 bounds exceptional-prime weight by `B/(n*delta)`; Lemma 3 tightens `CastelnuovoSeveri` coercivity; `budget = 0` forces `m = 0` | Upgrading `(1/2, 3/5, 1/5) -> (1/2, 4/5, 1/10)` raises `M` by `3x` (`1/10 -> 3/10`); Weil Gram `[[2,3],[3,10]]` (`det 11`, excess `(x+3y)^2`) vs off-circle `[[2,5],[5,10]]` (`det -5`); `S_3` character `(2, 0, -1)` |
| Effective Zilber-Pink | `LargeOrbits` consumes sharpened height (`Szpiro`) and prime (`FrobeniusDensity`) complexity data `(X, c)` | Tighter `(X, c)` strictly lowers exact maximal admissible orbit degree `N*(X, c)` in `N <= ((X+3)(c+1)(floor(log2 N)+1))^c` | Exact cutoffs: `N*(1, 1) = 48` (`b(32)=48, b(64)=56 < 64`), `N*(1, 2) = 36864`, `N*(3, 2) = 93636` (`X: 3 -> 1` drops cutoff by `2601/1024 > 2.54x`) |
| Deconstructed fields and Shtukas | Global-section integrality `dist >= 1` (Weissman Ch. 6) and Lemma 2 one-step saturation | Finite `budget < M` forces `X = Y`; one-step plateau `I(n0+1) = I(n0)` certifies finite-length stabilisation | `budget = 1/2 < 3/5 = M => 5/6 < 1 => X = Y`; Galois `eps = 1/5 < 1/4 => 4/5 < 1`; `5I` saturates at `n = 1` |

Sharing one common triple `(3/4, 3/5, 1/5) -> (3/4, 4/5, 1/10)` doubles `M` (`1/4 -> 1/2`) and halves `budget/M` across all three arithmetic budgets simultaneously.

### 5.2 Drop-One Necessity and Hard Obstruction Walls (`NO_FORCED_LINK`)

- **Drop `P1`:** Setting $\omega = 0$, or using a delayed active set (`dist(0) = obs(0) = budget(0) = 1` and `dist(n) = 0` for $n \ge 1$), satisfies `P2` and `P4` while distinct objects survive.

- **Drop `P2`:** Setting $\gamma = 0$ (`obs = 0`, `dist = 1`, `budget = 0`) satisfies `P1` and `P4` while `dist = 1` persists.

- **Drop `P4`:** Setting $\varepsilon = \omega\gamma$ ($M = 0$) satisfies `P1` and `P2` at boundary equality `obs = budget + eps * dist` with `budget = 0` and `dist = 1`.

- **Reversibility Wall (`P5`):** Non-cancellation on `M3` (`1_{l0} +_c 1_{l1} = 1_top = 1_{l0} +_c 1_{l2}` with `l1 != l2`) blocks additive inversion of $\dotplus$. Under strict contraction such as the shear multiplier $2^{-k^2}$ (whose inverse $2^{k^2}$ is unbounded), `reversibleDissipativeSplit` excludes any conservative lift or uniformly bounded non-increasing left inverse.

- **Direction-2 Witt Superadditive Tower Wall:** Any product-stable level obeys $p^j l_i + p^i l_j \le l_{i+j}$. Induction proves $l_i \ge i p^{i-1} l_1$; for $l_1 \ge p$, Gibbs weights obey $p^i / (e^{\beta l_i} - 1) \le 1/(\beta i)$, summing harmonically ($H_{16} = 2436559/720720$).

- **Scope of tower constants:** Constant tightenings (including `PlainCount` at `(15, 7)` and `(24, 11)`) lower the innermost exponent yet cannot collapse $\exp(2^{2^{O(n)}})$ to $\exp(2^{\mathrm{poly}(n)})$ without pricing low-coordinate pole conditions outside the Gibbs level (`lvl(1) = 0`, verified stable on `(2, 4), (3, 3), (5, 2)`).

- **Geometric Input Separation:** Sharpening scalar `P1 + P2 + P4` constants tightens height and prime inputs to Vojta and Zilber-Pink, yet does not replace normal-crossings frame bounds, Ax-Schanuel, Siegel reduction, or conjugate-orbit stability.

---

## 6. Verification Summary

The standalone exact rational verifier [verify_arith_p124.py](verify_arith_p124.py) uses zero floats, zero external dependencies, and zero reference-directory assumptions.

Executed in an isolated temporary directory across `-I -B`, `-I -O -B`, and `-I -B -W error`, all three runs match workspace execution byte-for-byte (`582 B` stdout, `0 B` stderr, `0` cache files) and pass `16,537` exact rational checks (`12/12` targeted mutations rejected under `-I -O -B`).
