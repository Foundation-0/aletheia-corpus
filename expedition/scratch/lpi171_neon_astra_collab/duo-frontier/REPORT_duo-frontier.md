# `duo-frontier` Synthesis Report — Live 5-Round Neon ↔ GPT-6.3 Astra Post-`abc` Frontier Breakthrough

**Session:** `LPI-171` (`duo-frontier`) | **Dialogue Archive:** `DIALOGUE_duo-frontier.md` (5 stateful rounds, `tid=01a28fc1-8f85-7303-a64b-e2b5bd872010`, SHA-256 `ae57d74d1e5b42eb3ef7e40752eb9b99b520b9ab24a1f6b35b7e4f4febf7c2a7`)  
**Upstream Pin:** `lsernau/abc-lean` @ `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` (Lean `v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Apache-2.0 `LICENSE` + `NOTICE` preserved; read-only, zero external repo edits).

---

## 1. Unified Cross-Pillar Architecture: One Rank-1-Pole Internal Engine, Two Post-`abc` Frontiers

Rather than writing black-box `abc ⇒ X` wrappers, we bypassed the upstream `Theorems.Abc` / `Theorems.AbcManyTerms` / `Theorems.FourTerm` endpoints and fired directly on the internal **rank-1-pole logarithmic-Jacobian master engine** `New.Vojta.Inequality.LogJacobianBound` (`exists_logJacobiansLE_of_not_hasSmallRelation` + `LEUpToSimplePole`):

```text
Arithmetic derivations (New.Vojta.Derivations)
        │
Rank-one pole determinant estimate (LEUpToSimplePole: |Δ|_w ≤ exp(γ_w) · |π_F|_w⁻¹)
        │
LogJacobianBound (exists_logJacobiansLE_of_not_hasSmallRelation)
        ├── Track 1: FewUnits ──► AffineExpansion (arbitrary slope gauge ρ : F → Fˣ)
        │     ├── ShiftedProducts (uniform max(|A·A|, |(A+t)·(A+t)|) ≥ c |A|^{2-ε})
        │     ├── IteratedShiftedProducts (max(|A^h|, |(A+t)^h|) ≥ c |A|^{h-ε}, 2-shift, 2-affine)
        │     └── PolynomialExpansion (abstract bounded-fibre, coefficient-uniform g(y)a+h(y),
        │                              y(a+y), all 4 elementary single-zero PGL₂ Möbius families)
        │
        └── Track 2: Direct Hyperplane Maximal Minors (V = [I_{m-1} | -1], |Δ_j| = |y_j / ∏ y_i|)
              ├── GenericManyTermAbc (simultaneous 1+ε radical & discriminant slopes ∀ m ≥ 2,
              │                       explicit HasRelationOfSize E, beating C(m,2) & 2m-3 off locus)
              ├── GenericFermatCatalan (∑ 1/p_i < 1 under sharp local primitivity; N=5,6,8 surfaces
              │                         filling FourTerm gap; primitive mixed 4,5,6,7 with margin 17/420)
              └── FrontierNegativeControls (4 kernel-verified sharpness & falsifier theorems)
```

---

## 2. Headline Kernel-Verified Theorems (9 Modules, 72 Public Theorems, 2,379 Lines)

### Track 1 — Uniform Additive-Multiplicative & Nonlinear Expansion (`SumProduct.*`)
1. **Arbitrary-Slope Affine Gauge (`AffineRefinement.lean` + `AffineExpansion.lean`):**
   `SumProduct.lt_card_affine_or_lt_card_mul` upgrades `New.Corollaries.SumProduct` from fixed translation `A + B` to arbitrary intercept-indexed affine maps $\mathrm{affineImage}\;\rho\;A\;B = \{\rho(b) a + b : a \in A, b \in B\}$ for ANY $\rho : F \to F^\times$ with **zero dependence of the tower threshold on $\rho$**.
2. **Uniform Shifted & Iterated Shifted Products (`ShiftedProducts.lean` + `IteratedShiftedProducts.lean`):**
   - `SumProduct.shifted_products`: $\forall d, \varepsilon > 0, \exists c > 0$ uniform over all $[F:\mathbb{Q}] \le d$ and all $t \in F^\times$:
     $$c \cdot |A|^{2-\varepsilon} \le \max\!\Big(|A \cdot A|,\; |(A+t) \cdot (A+t)|\Big).$$
   - `SumProduct.iterated_shifted_products_large` & `iterated_shifted_products`: for all $h \ge 2$, $q = |A \setminus \{0,-t\}|$:
     $$\max\!\Big(|A^h|,\; |(A+t)^h|\Big) \ge q^{h - (h-1)^2/(n+1)} \quad\Longrightarrow\quad c_{h,d,\varepsilon} \cdot |A|^{h-\varepsilon} \le \max\!\Big(|A^h|,\; |(A+t)^h|\Big),$$
     plus `iterated_two_shifts` ($t_1 \neq t_2$) and `iterated_two_affine` ($\alpha_1 \beta_2 \neq \alpha_2 \beta_1$).
3. **Abstract Bounded-Fibre, Nonlinear Bivariate Polynomial & Elementary Möbius Expansion (`PolynomialExpansion.lean`):**
   - `SumProduct.bounded_fibre_expansion`: strips polynomiality to the bare operator — any maps $g, h : F \to F$ with $\le r_g$ zeros of $g$ and fibres of $h$ of size $\le f_h$ force $c_{d, r_g, f_h, \varepsilon} |A|^{2-\varepsilon} \le \max(|A \cdot A|, |\{g(y) a + h(y)\}|)$.
   - `SumProduct.polynomial_bivariate_expansion`: **coefficient-uniform** exponent $2 - \varepsilon$ for all $g \neq 0$, $\deg h \ge 1$ (constant depends only on $(d, \deg g, \deg h, \varepsilon)$).
   - `SumProduct.mul_add_sq_expansion`: optimal $2 - \varepsilon$ exponent for $y(a + y) = y a + y^2$.
   - `SumProduct.mobius_elementary_expansion`: uniform $2 - \varepsilon$ product expansion for **all four** single-zero non-monomial $\mathrm{PGL}_2(F)$ Möbius families ($\alpha\delta - \beta\gamma \neq 0$, exactly one of $\alpha,\beta,\gamma,\delta$ zero).

### Track 2 — Direct `LogJacobianBound` Generic Many-Term `abc` & Fermat–Catalan (`GenericAbc.*`)
4. **Maximal-Minor Hyperplane Engine & Generic $(m+1)$-Term `abc` (`GenericHyperplaneJacobian.lean` + `GenericManyTermAbc.lean`):**
   - `GenericAbc.generic_many_term_abc_explicit`: for every number field $K$, every $m \ge 2$, every $B \ge 2$ with the sharp size condition $m \le 2^{B-1}$, and $E \ge \mathrm{Vojta.inequalityConstant}\,(m - 1 + [K:\mathbb{Q}])\,B$, for every nonzero $x : \mathrm{Fin}\,(m+1) \to K$ with $\sum x_i = 0$ and $\neg \mathrm{Size.HasRelationOfSize}\,E\,(\mathrm{independentRatios}\,x)$:
     $$\left(1 - \frac{1}{B}\right)\frac{\mathrm{logHeight}\,x}{[K:\mathbb{Q}]} \le \mathrm{truncatedCount}(S_x) + \log m + \log(\mathrm{rootDiscr}\,K) + \frac{E}{B}.$$
   - `generic_many_term_abc_epsilon` & `generic_many_term_abc_int_of_eps`: simultaneous **`1 + ε`** slopes on BOTH radical and $\log(\mathrm{rootDiscr}\,K)$, and over primitive integers:
     $$|x_i| \le \exp\!\left(\frac{B}{B-1}\left(\log m + \frac{E}{B}\right)\right)\cdot \mathrm{rad}\!\left(\prod_j x_j\right)^{\frac{B}{B-1}},$$
     strictly beating `Theorems.AbcManyTerms` ($\binom{m}{2} + \varepsilon$) and Browkin–Brzeziński ($2m - 3 + \varepsilon$) outside the explicit bounded-size polynomial locus `HasRelationOfSize E`.
5. **Generic Mixed-Exponent Fermat–Catalan & Excluded Diagonal Surfaces (`GenericFermatCatalan.lean`):**
   - `GenericAbc.generic_fermat_catalan_explicit`: for $\sigma = \sum_{i=0}^m \frac{1}{p_i} < 1$, $1/B + \sigma < 1$, and sharp local primitivity ($\min_i v(z_i) = 0$ outside $S_{\mathrm{bad}}$):
     $$\left(1 - \frac{1}{B} - \sigma\right)\frac{\mathrm{logHeight}\,u}{[K:\mathbb{Q}]} \le \mathrm{truncatedCount}(S_{\mathrm{bad}}) + \log m + \log(\mathrm{rootDiscr}\,K) + \frac{E}{B}.$$
   - `generic_diagonal_hypersurface_explicit` discharges primitivity automatically for equal exponents $N > m + 1$, giving explicit non-Ackermann height bounds for the **three diagonal surface degrees omitted by `Theorems.FourTerm`**:
     - `generic_fermat_surface_five` ($N=5, B=6$, margin $1/30$),
     - `generic_fermat_surface_six` ($N=6, B=4$, margin $1/12$),
     - `generic_fermat_surface_eight` ($N=8, B=3$, margin $1/6$),
     plus primitive integer mixed-exponent `generic_mixed_4567_int` ($x^4+y^5+z^6=w^7$, $B=5$, margin $17/420$).

### Kernel-Verified Sharpness & Negative Controls (`FrontierNegativeControls.lean`)
6. **Four Machine-Certified Boundary/Obstruction Theorems (`Frontier.*`):**
   - **Browkin–Brzeziński sharpness:** $x(k) = ((2^k-1)^2, -2^{2k}, 2^{k+1}, -1)$ is primitive with sum $0$, satisfies `HasRelationOfSize 4` ($V^2 + 4U + 4U^2 + 4UV = 0$, norm $13 \le 2^4$) and `HasRelationOfSize 3` in the $x_3$-chart ($V^2 - 4U = 0$, norm $5 \le 2^3$), and obeys $h(x) \ge 2\log\mathrm{rad}(x) - 2\log 2$, proving `HasRelationOfSize` exclusion is necessary for exponent $< 2$.
   - **Constant-intercept sharpness:** for $A_M = \{2^i : 0 \le i < M\} \subset \mathbb{Q}$, both $|A_M \cdot A_M| \le 2M-1$ and $|\{y a + c\}| \le 2M-1$, proving $\deg h \ge 1$ is sharp.
   - **Non-primitive mixed-power counterexample:** explicit closed-form multiplier $\lambda = s^{210} t^{84} (s^2+t+1)^{300}$ solves $x^4+y^5+z^6-w^7=0$ on the entire Zariski-dense ratio grid $(s^2 : t : 1 : -(s^2+t+1))$ (`crt_nonprimitive_4567_exists`, `crt_ratio_grid_dense`), proving primitivity is essential for unequal exponents.
   - **Möbius Case 4 geometric obstruction & 3-point cancellation:** curves $(1,1)$ and $(2,9/10)$ for $\varphi(a)=(a+1)/(a+2)$ intersect at BOTH $(3/2,1)$ and $(6/5,4)$ (`mobius_case4_two_point_intersection`), while `mobius_three_point_cancellation` proves $z_0(z_2 - z_1) = (R_{01} - R_{02}) c$ over any field.

---

## 3. What Dual Neon ↔ Astra Ping-Pong Discovered That Neither Would Have Seen Alone

1. **Quantifier-swap & bare-operator stripping (Rounds 1–2):** Neon proposed independent telescoping over bad indices $(k_1, k_2)$ and polynomial fibre-pigeonholing; Astra collapsed the telescoping to the sharper logical swap $(\forall i,j,\, P_i \lor Q_j) \implies (\forall i,\, P_i) \lor (\forall j,\, Q_j)$ (giving exact exponent $h - (h-1)^2/(n+1)$) and stripped polynomiality to the abstract `bounded_fibre_expansion` lemma.
2. **Closed-form Zariski-dense primitivity falsifier (Rounds 1 & 4):** Neon initially stated generic mixed-exponent Fermat–Catalan without local primitivity; Astra killed the naive claim on Turn 1 with a CRT Zariski-dense family and then upgraded it on Turn 4 to the exact polynomial multiplier $\lambda = s^{210} t^{84} (s^2+t+1)^{300}$ (zero prime-by-prime CRT needed!).
3. **Exact sign/chart/constant sharpenings (Rounds 1–4):** Astra caught the sign in Browkin–Brzeziński ($x_2^2 - 4 x_1 x_3 = 0$, not $+4$), tightened `degreeDiscrError ℚ E = 1`, proved the sharp size bound $m \le 2^{B-1}$ (unlocking $B = 3$ for $N=8$ and $B = 4$ for $N=6$), and fixed the finite-$k$ constant $-2\log 2$ in `browkin_brzezinski_height_ge_two_log_rad`.
4. **Möbius Case 4 Bézout-2 anatomy (Rounds 1, 2, 5):** Neon proposed full $\mathrm{PGL}_2(F)$ Möbius expansion; Astra proved the 2-point curve intersection counterexample blocking affine straightening; Neon countered with the 3-point cancellation identity eliminating the ghost root $c_2 = z z_0 / (uv c)$; Astra fixed its sign and discovered the anchor-separation counterexample whose exact rational discrepancy the Round 5 oracle nailed down to $\Delta_N = \frac{5(3N-10)}{(N+5)(3N+10)}$ ($N\Delta_N \to 5$, slope gap $= 1$).

---

## 4. Independent Verification Receipts & Scope Honesty

| Gate | Command / Script | Result |
|---|---|---|
| Lean 4.36.0 (`-DwarningAsError=true`) | `bash verify_all.sh` | **9/9 modules PASS** (2,379 lines, 0 warnings) |
| `leanchecker -v` independent kernel replay | `bash verify_all.sh` | **9/9 modules PASS** |
| Public `#print axioms` audit | `bash verify_all.sh` | **72/72 PASS** (`⊆ [propext, Classical.choice, Quot.sound]`) |
| Forbidden token scan (incl. comments) | `bash verify_all.sh` | **0 matches** (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`) |
| Exact-$\mathbb{Q}$ Python oracle (`3× R4`) | `bash verify_oracle_r4.sh` | **3/3 PASS** (`-I -B`, `-I -O -B`, `-I -B -W error`), byte-identical (`3a58afc2167a5e3a59accb25471a80feba8b8491bb3f7a99ff70145d515194d7`), **0 bare asserts**, **0 floats** |
| Residual temp `.olean` cleanup | `/tmp/lpi171_duo-frontier_olean` | **0 residual artifacts** |

**Explicit Open Boundaries (Honest Scope):**
- **Unrestricted Browkin–Brzeziński** ($2m - 3 + \varepsilon$ without excluding `HasRelationOfSize E`) remains open; our Track 2 theorem certifies exponent $1 + \varepsilon$ specifically outside the explicit bounded-size polynomial relation locus.
- **Full Case 4 $\mathrm{PGL}_2(F)$ Möbius expansion** (all four $\alpha,\beta,\gamma,\delta \neq 0$) remains open pending a separated-anchor quadratic-chord clustering lemma; all four single-zero families are kernel-verified.
- **Tower-scale constants** (`tower 9` in Track 1, `Vojta.inequalityConstant` in Track 2) are inherited from `abc-lean` and remain open to sharpening.

### Artifact SHA-256 Manifest
- `AffineRefinement.lean`: `bba81e6b7c3c1c859eb33461a14424c585f718147b38a3c0e86f9acb56e79dcb`
- `AffineExpansion.lean`: `252f31dc8f9fa2a678958961f98d0fd8f3685614e1ba40f77a5097d8c88a17fc`
- `ShiftedProducts.lean`: `1dc455ee39c2a01d85eb5741b2ecd9d55519b91ca1d16fbd38616a7d510f49f0`
- `IteratedShiftedProducts.lean`: `56ffdfff5f427c2e85bd79e8b665fd06a69cc31d467f21646d6cb0af58d982e5`
- `PolynomialExpansion.lean`: `73953a690d37b2e25cfbd2b36a6206ecef201d2551bf1220c9bca9fe79d73b6f`
- `GenericHyperplaneJacobian.lean`: `5e7c27aa823ad0201e21c2db5c3031c7a7e02c7135833b9b5491a6d396a5bf97`
- `GenericManyTermAbc.lean`: `08441151b33f30a747ad061b1c6e37a3c747b29a9f8885d9fef9e95ab9fbb333`
- `GenericFermatCatalan.lean`: `bd3657cc0321cf3929a495a4e77437b65d91d43b8c678ce5f28beac1ea23acd1`
- `FrontierNegativeControls.lean`: `42b127800af628285bd714296130a5e14b6d8e974560f7fea1bdffccf41bf407`
- `oracle_duo_frontier.py`: `34a3f1baed80b3ba9dd77a4cb17b170f2b3c40b7dc84c196f87df478563841cf`
- `verify_all.sh`: `b24e591ac790f1ce7e728affb7ee4b2fda05a11ebc2bce947492f680073d14b3`
- `DIALOGUE_duo-frontier.md` (5 turns): `ae57d74d1e5b42eb3ef7e40752eb9b99b520b9ab24a1f6b35b7e4f4febf7c2a7`
