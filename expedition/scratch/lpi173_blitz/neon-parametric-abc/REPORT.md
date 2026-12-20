# Technical Report: Sub-8.4 Rational `abc`, Universal Parametric `1437/128`, Baker-Free Schinzel–Tijdeman, and Multi-Term Fermat–Catalan Settlements

## 1. Executive Summary

All four Lean `v4.36.0` modules (`72` public theorems, `2,912` lines of Lean, `6` kernel-verified negative controls) and the exact-$\mathbb{Q}$ Python oracle (`162` lines) compile cleanly under `-DwarningAsError=true`, pass `leanchecker -v` with exit code `0`, depend exclusively on standard axioms `[propext, Classical.choice, Quot.sound]`, and contain zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`.

| Module | Theorems | Lines | Dependency Base | Headline Result | Law-4 Tag |
|---|---:|---:|---|---|---|
| `ParametricRationalAbc.lean` | 16 | 323 | `Astra.Slope` | Universal arbitrary-step $k \ge 1$ unification (`91/8` at $k=16$, `181/16` at $k=32$) $\to 1437/128$ + sublinear $\log_2$ elimination | `N1` / `N2` |
| `GibbsBreakthroughAbc.lean` | 32 | 1,345 | Pure stock upstream `abc-lean` | **Unconditional rational `abc` slope $26879/3200 = 8.3996875 < 42/5$** (25.18% below $1437/128$, 30.00% below upstream $12$) + Gibbs sharpness wall | `N2` |
| `MultiTermFermatCatalan.lean` | 12 | 407 | `GenericFermatCatalan` + upstream `abc-lean` | Universal $(m+1)$-term varying-exponent Fermat–Catalan height bound & finiteness (all $m \ge 2$); $x^5+y^6+z^7+w^8=u^9$ and 5-term generalised Beal settled | `N2` |
| `EffectiveSuperellipticPillai.lean` | 12 | 837 | `GibbsBreakthroughAbc` + upstream `abc-lean` | Baker-free uniform-in-$m$ Schinzel–Tijdeman superelliptic height bound & finiteness over every number field $K$; explicit closed-form Generalized Fermat–Catalan, Pillai–Tijdeman, and Catalan–Tijdeman bounds | `N2` |

---

## 2. Module 1 — Universal Parametric Rational `abc` (`ParametricRationalAbc.lean`)

### Verbatim Definitions and Theorems
- `depth n := (2874 * (n + 2) + 511) / 512 - 3`
- `sublinearExponent n := 2 * depth n + ((depth n + 18) * (depth n + 3)).log2 + 55`
- `stepSlopeNum k := 2 * ((2874 * k + 511) / 512) + 2`
- `stepExponent k n := stepSlopeNum k * n / k + stepOffset k`
- **`sublinear_abc_explicit`**: for all $n : \mathbb{N}$ and coprime positive $a + b = c$,
  $$c \le \exp\!\left(2^{2^{\text{sublinearExponent}(n)}}\right)\operatorname{rad}(abc)^{1 + 1/(n+1)}.$$
- **`parametric_step_abc_explicit (k : ℕ) (hk : 1 ≤ k)`**: unifies `S1Rational` ($k = 16$, slope $91/8$), `S6RationalTighter` ($k = 32$, slope $181/16$), $k = 64$ ($361/32$), $k = 128$ ($45/4$), and all $k \ge 1$ in a single theorem.
- **`tendsto_stepSlope`**: $\lim_{k \to \infty} \mathrm{stepSlopeNum}(k)/k = 1437/128$.
- **`abc_slope_1437_128_add_eps`**: $\forall \varepsilon > 0, \exists C, \forall n, \text{rational } abc \text{ holds with exponent } (1437/128 + \varepsilon)n + C$.
- **`sublinear_beats_s1_and_s6`**: `sublinearExponent n < min (23*n/2+82) (91*n/8+84)` and `< min (23*n/2+82) (181*n/16+362)` for all $n \ge 35$.
- **Negative Control (`finite_step_strictly_above_infimum`)**: $(1437/128 : \mathbb{Q}) < \mathrm{stepSlopeNum}(k)/k$ for every $k \ge 1$, proving no finite-step linear envelope can reach the $1437/128$ infimum.

---

## 3. Module 2 — Breaking the `1437/128` Wall to `26879/3200 < 8.4` (`GibbsBreakthroughAbc.lean`)

Built on **100% pure stock upstream `lsernau/abc-lean`** (`New.Vojta.Abc.WittVanishingOnLine`, `New.Vojta.AuxiliaryPolynomial.Main`) with **zero forked files**.

### Three Internal-Engine Mechanisms (T2 Basis Swap Inside Witt Auxiliary Counting)
1. **Exact Harmonic Sandwich for Gibbs Higher-Weight Mean (`meanHigherWeight_sandwich`, `harmonicReal_sub_log_ge`, `meanDeficit_add_meanHigherWeight`, `gibbsMean_sub_le`)**:
   Using the elementary inequalities $1/t - 1/2 \le 1/(e^t - 1) \le 1/t$ for all $t > 0$, we establish
   $$\frac{H_m}{\beta} - p^m \le \mathbb{E}_{\beta}[U] \le \frac{H_m}{\beta}, \qquad H_m = \sum_{j=0}^{m-1} \frac{1}{j+1},$$
   together with $H_m - \log m - \frac{1}{2m} \ge H_{32} - \log 32 - \frac{1}{64}$ for $m \ge 32$, and the identity $\mathbb{E}_{\beta}[(c - U)_+] + \mathbb{E}_{\beta}[U] = c + \mathbb{E}_{\beta}[(U - c)_+]$ with tail bound $\mathbb{E}_{\beta}[(U - L)_+] \le \frac{m}{\beta} e^{-\beta L}$. This replaces upstream's loose $e^{3/2}$ integral loss and captures the Euler–Mascheroni gain $\gamma \approx 0.5772$ directly inside the Gibbs count.
2. **Free Unit-Order Pole Elimination (`hasPoleOrderLE_one`)**:
   For $e = +1$ (scaling $x \mapsto c + U w$), the pole order is literally `poleOrder D D M (fun _ ↦ 1) = 0`, costing **zero** linear conditions in the auxiliary polynomial count (whereas $e = -1$ is genuinely non-free because $(u^{-1})_j$ introduces Witt denominators).
3. **Decoupled Asymmetric Margins & Optimal Chart Radius (`costLE_isAuxiliary_one_var`, `exists_isAuxiliary_asymmetric`, `count_strict_sub_8_4`)**:
   Splitting the lower and upper pole-cost margins independently ($i_1 = 1200$, $i_2 = 2200$) and tuning the Witt slope parameters $b = 6400$, $D = 6400 l + 18400$, $u = 24677$, $j = 26878$, $r = 96 D$ (so $96 D \cdot (h/r) = h$, yielding effective degree $j_{\text{eff}} = 26879$) gives the exact asymptotic slope
   $$\frac{2 \cdot 26879}{6400} = \frac{26879}{3200} = 8.3996875 < \frac{42}{5} = 8.4 < \frac{1437}{128} = 11.2265625 < 12.$$

### Verbatim Headline Theorems
- `depth n := (26879 * (n + 2) - 18400 + 6399) / 6400`
- `exponent n := 2 * depth n + ((depth n + 23) * (depth n + 3)).log2 + 69`
- **`abc_explicit_sub_8_4`**: for all $n : \mathbb{N}$ and coprime positive $a + b = c$,
  $$c \le \exp\!\left(2^{2^{\text{exponent}(n)}}\right)\operatorname{rad}(abc)^{1 + 1/(n+1)}.$$
- **`abc_explicit_linear_42_5`**: $c \le \exp\!\left(2^{2^{\lfloor 42n/5 \rfloor + 3100}}\right)\operatorname{rad}(abc)^{1 + 1/(n+1)}$ for every $n : \mathbb{N}$.
- **`exponent_beats_s1_s6_upstream`**: strictly beats `S1Rational`, `S6RationalTighter`, and upstream $12n + 89$ for **every** $n \ge 4$.
- **`exponent_strictly_below_1437_128`**: `exponent n < (1437 / 128 : ℝ) * n` (zero additive offset!) for every $n \ge 40$.
- **Negative Control (`gibbs_asymmetric_sharpness_wall`)**: proves that *any* two-centre asymmetric Gibbs certificate $2(\mathbb{E}(L) + P) < \mathbb{E}(U)$ must satisfy $2L + 2P < U + H_m/\beta + m e^{-\beta U}/\beta$, demonstrating that $26879/3200$ sits near the intrinsic theoretical Gibbs ceiling of this two-centre architecture.

---

## 4. Module 3 — Universal Varying-Exponent Multi-Term Fermat–Catalan (`MultiTermFermatCatalan.lean`)

### Prior-Art Check (Law-4)
`duo-frontier/GenericFermatCatalan.lean` proved only a single-exponent height inequality (`generic_fermat_catalan_int`) for fixed exponents `p` and fixed precision `B`, with no finiteness theorem, no varying-exponent result, and no 5-term settlements.

### Verbatim Headline Theorems
- **Elementary Recursive Egyptian-Fraction Gap (`egyptian_gap_aux`, `egyptian_gap_real`)**:
  For every $m$ and positive $p_0, \dots, p_m$ with $\sum_{i=0}^m 1/p_i < 1$,
  $$1 - \sum_{i=0}^m \frac{1}{p_i} \ge \frac{1}{\mathrm{egyptianDenom}(m+1, 1)},$$
  where $\mathrm{egyptianDenom}(0, b) = b$ and $\mathrm{egyptianDenom}(k+1, b) = \mathrm{egyptianDenom}(k, b(b+1))$ (giving $1, 2, 6, 42, 1806, \dots$ on $b=1$, and $D_{m+1} \ge 1$ depending *only* on arity $m$).
- **`universal_fermat_catalan_bound` & `universal_fermat_catalan_finite`**:
  With `universalB m := max (m + 1) (2 * egyptianDenom (m + 1) 1)` and `universalE m := inequalityConstant m (universalB m)` — **independent of the varying exponents $p_i$** — for every arity $m \ge 2$ and fixed nonzero $c_0, \dots, c_m \in \mathbb{Z}$, the set of all primitive tuples $u_i = c_i z_i^{p_i}$ with $\sum u_i = 0$ across **all** varying exponent vectors $\sum 1/p_i < 1$ simultaneously outside the single fixed exceptional locus `HasRelationOfSize (universalE m)` has an explicit height bound and is **finite**.
- **`generic_mixed_56789_bound` & `generic_56789_finite`**: explicit height bound and finiteness for $x^5 + y^6 + z^7 + w^8 = u^9$ (tight $B = 5$, exact margin $137/2520$).
- **`generic_generalized_beal_bound` & `generic_five_term_beal_finite`**: settles all $(m+1)$-term varying-exponent generalised Beal equations with $p_i \ge m + 2$ ($B = m + 3$, margin $\frac{1}{(m+2)(m+3)}$) and 5-term generalised Beal with $p_i \ge 6$ ($B = 7$, margin $1/42$).
- **Negative Controls**:
  - `nonprimitive_56789_infinite`: explicit infinite positive integer family $x = t^{504} 2^{336} 5^{144}$, $y = t^{420} 2^{280} 5^{120}$, $z = t^{360} 2^{240} 5^{103}$, $w = t^{315} 2^{210} 5^{90}$, $u = t^{280} 2^{187} 5^{80}$ solving $x^5 + y^6 + z^7 + w^8 = u^9$ for every $t \ge 1$ (proving primitivity is indispensable).
  - `relation_locus_4term_fermat_infinite`: explicit primitive infinite family $(t^N, -t^N, 1, -1)$ lying in `HasRelationOfSize 2` (proving the exceptional locus cannot be dropped).

---

## 5. Module 4 — Baker-Free Schinzel–Tijdeman & Effective Pillai–Tijdeman (`EffectiveSuperellipticPillai.lean`)

### Prior-Art Check (Law-4)
- Upstream `Theorems/Mordell.lean` proves `mordell_superelliptic_effective` only for a **fixed** exponent $N$, with a bound $(15\max(N, d))^{2\cdot 10^8}$ that diverges as $N \to \infty$; it contains no uniform-in-exponent / Schinzel–Tijdeman theorem.
- Upstream `Theorems/PerfectPowers.lean` proves only qualitative `Set.Finite` for Pillai's equation ("No explicit bounds are stated").

### Verbatim Headline Theorems
1. **Local-to-Global Radical Compression (`superelliptic_logRadical_le`)**:
   For any number field $K$, $m \ge 1$, and solution $A y^m = (x - \alpha_1)(x - \alpha_2)(x - \alpha_3) Q(x)$ with cross-ratio $z = \frac{(\alpha_2 - \alpha_3)(x - \alpha_1)}{(\alpha_2 - \alpha_1)(x - \alpha_3)}$,
   $$\operatorname{logRadical}(z) \le \operatorname{truncatedCount}(\mathrm{BadPrimes}) + \frac{3}{m} h(z) + \frac{\log 2}{m}.$$
2. **Baker-Free Uniform-in-Exponent Superelliptic Height Bound (`schinzel_tijdeman_height_bound`)**:
   Combining `superelliptic_logRadical_le` with `abc_inequality_slope_one 7` (slope $9/8$, margin $1 - \frac{9}{8}\cdot\frac{3}{4} = \frac{5}{32}$), for **all $m \ge 4$ uniformly**, $h(x)$ is bounded explicitly independently of $m$.
3. **Full Unconditional Rational-Point Schinzel–Tijdeman Finiteness (`schinzel_tijdeman_finite`)**:
   For **every** number field $K$, every $A \in K^\times$, and every squarefree polynomial $P \in K[X]$ of degree $\ge 3$ (not assumed to split over $K$; handled via `P.SplittingField`),
   $$\{(x, y, m) \in K \times K \times \mathbb{N} \mid 4 \le m \land 0 < h(y) \land A y^m = P(x)\}$$
   is **finite**.
4. **Explicit Effective Generalized Fermat–Catalan, Pillai–Tijdeman, and Catalan–Tijdeman Bounds**:
   Powered by `GibbsBreakthroughAbc.abc_explicit_sub_8_4 42` (`exponent 42 = 448` vs upstream `593`, saving `145` powers of two in the double exponent):
   - **`effective_generalized_fermat_catalan`**: for all coprime positive $x, y, z$ and $1/p + 1/q + 1/r < 1$ with $A x^p + B y^q = C z^r$,
     $$C z^r \le \exp\!\left(903 \cdot 2^{2^{448}}\right) (ABC)^{1827}.$$
   - **`effective_pillai_bound`**: for all $x, y, p, q > 1$, $(p,q) \ne (2,2)$, $A x^p = B y^q + C$,
     $$A x^p \le \exp\!\left(903 \cdot 2^{2^{448}}\right)(BCA)^{1827}, \qquad \max(p, q) \le \frac{903 \cdot 2^{2^{448}} + 1827 \log(BCA)}{\log 2}.$$
   - **`effective_catalan_tijdeman_bound`**: for all $x, y, p, q > 1$ with $x^p - y^q = 1$,
     $$\max(p, q) \le \frac{903 \cdot 2^{2^{448}}}{\log 2}.$$
5. **Negative Controls**:
   - `schinzel_tijdeman_unit_sharp`: $y = 1$ ($h(1) = 0$) gives infinitely many solutions $(1, 1, m)$ for $P(x) = (x-1)(x-2)(x-3) + 1$ for every $m \ge 4$.
   - `schinzel_tijdeman_nonsquarefree_sharp`: non-squarefree $P(x) = x^3$ gives infinitely many solutions $(2^k, 2, 3k)$ with $h(2) = \log 2 > 0$ for every $k \ge 2$.

---

## 6. Verification Receipts

- **Toolchain:** `leanprover--lean4---v4.36.0` (`lean -DwarningAsError=true`, `leanchecker -v`).
- **Kernel replay:** `ParametricRationalAbc`, `GibbsBreakthroughAbc`, `MultiTermFermatCatalan`, `EffectiveSuperellipticPillai` — **all 4 exit 0**.
- **Axioms:** every public theorem checked via `#print axioms` depends solely on `[propext, Classical.choice, Quot.sound]`.
- **Forbidden tokens (`sorry|admit|axiom|native_decide|unsafe`):** `0` matches across all 4 `.lean` files.
- **Exact-$\mathbb{Q}$ Python Oracle (`oracle_parametric_abc.py`):** 3× R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical stdout SHA-256 `e194fbec0803c4bf44b245f43675ae42ae95b0436aa571028d101e946806a863`, `0` bare `assert`s, `0` `float`s (`AST_CLEAN_PASS`).
- **File SHA-256 Digests:**
  - `ParametricRationalAbc.lean`: `7770304c7e452ff4ee7419024bcdba134140c4c15d2139bfb15eb409d83fed00`
  - `GibbsBreakthroughAbc.lean`: `633b85296c9ed3f425e12893d654600590937c5d2b923ec403a44956d852d0cd`
  - `MultiTermFermatCatalan.lean`: `53bf46a1524fddc7250e9f9ba0ab7267e08c2031b99430b5d24667c1ad20ba09`
  - `EffectiveSuperellipticPillai.lean`: `1782abe0fe5f6aa3749a1fdd95b686de36c182a05b1711b234c60d8ce24b60be`
  - `oracle_parametric_abc.py`: `6de57c827db3d442fe7affd6aecd4ca931ede1fc4c654cde1032436bd79c4c9d`
- **Cleanup:** `/tmp/lpi173_neon-parametric-abc_olean` deleted and confirmed absent.
