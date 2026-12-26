# Sign law and slice real-rootedness for Bardakov–Kozlovskaya Conjecture 3.3(2)

**Authors:** Atharvsinh Jadav, with the Gemini 4 Neon Extra High Multi-Agent Research Swarm\
**Target Problem:** V. G. Bardakov and T. A. Kozlovskaya, *Multivalued groups and Newton polyhedron*, [arXiv:2305.07261](https://arxiv.org/abs/2305.07261) (May 2023), Conjecture 3.3(2); *Sibirskie Elektronnye Matematicheskie Izvestiya* **20**:2 (2023), 1590–1596, DOI `10.33048/semi.2023.20.097`\
**Tracking:** `1337isnot1337/solved-conjectures` [Issue #174](https://github.com/1337isnot1337/solved-conjectures/issues/174) · [MathDB #358383](https://mathdb.com/p/358383/conjecture-on-coefficients-of-multivalued-group-polynomials)\
**Review status.** This computer-assisted proof includes the [revised estimates and checks](REVIEW.md). The [internal audit](AUDIT.md) predates the [review counterexamples](https://github.com/1337isnot1337/solved-conjectures/pull/1105#pullrequestreview-6426432039). See the [landing page](README.md) for the scope of this argument and Kornev’s separate proof. Separate OpenAI Codex sessions reviewed the corrections. There is no registered Lean formalization here.

---

## Abstract

For each positive integer $`n`$, the defining polynomial of the $`n`$-valued Buchstaber–Novikov group $`\mathbb{G}_n`$ on $`\mathbb{C}`$ is the symmetric homogeneous degree-$`n`$ integer polynomial

```math
p_n(x, y, z) := \prod_{k=0}^{n-1}\left(z - (-1)^n(\alpha + \zeta^k \beta)^n\right) = \sum_{\substack{a, b, c \ge 0 \\ a + 2b + 3c = n}} c_{a,b,c}^{(n)}\, e_1^a e_2^b e_3^c,
```

where $`\alpha^n = x`$, $`\beta^n = y`$, $`\zeta = e^{2\pi i/n}`$, and $`e_1 = x+y+z`$, $`e_2 = xy+yz+zx`$, $`e_3 = xyz`$ are the elementary symmetric polynomials. In 2023, Bardakov and Kozlovskaya conjectured (Conjecture 3.3(2)) that for every **even** integer $`n = 2m \ge 2`$, every admissible coefficient $`c_{a,b,c}^{(2m)}`$ is nonzero.

This argument proposes a sign law and a root location theorem. The sign pattern was observed through degree $`40`$ in [issue #174](https://github.com/1337isnot1337/solved-conjectures/issues/174) on 21 November 2026. For every even $`n = 2m \ge 2`$ and every admissible triple $`(a, b, c)`$ with $`a + 2b + 3c = 2m`$, the coefficient $`c_{a,b,c}^{(2m)}`$ is nonzero and obeys the exact universal sign law

```math
\mathop{\mathrm{sign}}\!\bigl(c_{a,b,c}^{(2m)}\bigr) = (-1)^{b(c+1)+c} = \begin{cases} (-1)^b & \text{if } c \text{ is even,} \\ -1 & \text{if } c \text{ is odd.} \end{cases}
```

The stronger claim is that for every $`n = 2m \ge 132`$ and every interior slice $`2 \le c \le \lfloor (2m-3)/3 \rfloor`$, the univariate $`c`$-slice polynomial $`Q_c^{(2m)}(1, u) := \sum_{b=0}^{\lfloor (2m-3c)/2 \rfloor} c_{2m-3c-2b, b, c}^{(2m)}\, u^b`$ is **strictly simple real-rooted**, with all roots positive when $`c`$ is even and all roots negative when $`c`$ is odd, strictly separated by an explicit universal family of trigonometric sample points $`u_j`$.

The argument first checks all $`33{,}417`$ coefficients through degree $`130`$ by integer arithmetic. Two resultant formulas handle the boundary families. For interior slices the proof reduces the signs at specific sample points to the positivity of a circle integral. Section 4 treats $`\kappa\ge2.5`$ and Sections 5–6 treat $`\kappa<2.5`$. The [review record](REVIEW.md) describes the corrections, the independent AI review and the numerical replay.

---

## 1. Proposed theorem and division into cases

### 1.1 Notation and Indexing Bijection

Throughout this paper, let $`n = 2m \ge 2`$ be an even integer, $`\zeta = e^{2\pi i/n}`$, and let $`e_1 = x+y+z`$, $`e_2 = xy+yz+zx`$, $`e_3 = xyz`$. Since $`(-1)^{2m} = +1`$,

```math
p_{2m}(x, y, z) = \prod_{k=0}^{2m-1}\left(z - (\alpha + \zeta^k \beta)^{2m}\right) = \prod_{r=0}^{2m-1}\prod_{s=0}^{2m-1}(\gamma + \zeta^r \alpha + \zeta^s \beta),
```

where $`\alpha^{2m} = x`$, $`\beta^{2m} = y`$, $`\gamma^{2m} = z`$. By the fundamental theorem of symmetric polynomials, there exists a unique polynomial $`P_{2m}(e_1, e_2, e_3) \in \mathbb{Z}[e_1, e_2, e_3]`$ such that $`p_{2m}(x, y, z) = P_{2m}(e_1, e_2, e_3)`$, written in two bijectively equivalent indexings:

```math
P_{2m}(e_1, e_2, e_3) = \sum_{\substack{k_1 \ge k_2 \ge k_3 \ge 0 \\ k_1 + k_2 + k_3 = 2m}} A_{k_1, k_2, k_3}\, e_1^{k_1-k_2} e_2^{k_2-k_3} e_3^{k_3} = \sum_{\substack{a, b, c \ge 0 \\ a + 2b + 3c = 2m}} c_{a,b,c}^{(2m)}\, e_1^a e_2^b e_3^c,
```

where $`a = k_1 - k_2`$, $`b = k_2 - k_3`$, $`c = k_3`$, $`A_{k_1,k_2,k_3} = c_{a,b,c}^{(2m)}`$, and $`a \equiv c \pmod 2`$.

For each $`0 \le c \le \lfloor 2m/3 \rfloor`$, set $`D_c := \lfloor (2m - 3c)/2 \rfloor`$ and define the homogeneous $`c`$-slice polynomial $`Q_c^{(2m)}(e_1, e_2)`$ and its univariate specialization $`Q_c^{(2m)}(1, u)`$ by

```math
Q_c^{(2m)}(e_1, e_2) := \sum_{b=0}^{D_c} c_{2m-3c-2b,\, b,\, c}^{(2m)}\, e_1^{2m-3c-2b} e_2^b, \qquad Q_c^{(2m)}(1, u) := \sum_{b=0}^{D_c} c_{2m-3c-2b,\, b,\, c}^{(2m)}\, u^b,
```

so that

```math
P_{2m}(e_1, e_2, e_3) = \sum_{c=0}^{\lfloor 2m/3 \rfloor} Q_c^{(2m)}(e_1, e_2)\, e_3^c = \sum_{c=0}^{\lfloor 2m/3 \rfloor} e_1^{2m-3c}\, Q_c^{(2m)}\!\left(1, \frac{e_2}{e_1^2}\right)\, e_3^c.
```

### 1.2 Statement of the Main Theorem

> **Theorem 1.1 (Universal Sign Law and Slice Real-Rootedness Theorem).**\
> Let $`n = 2m \ge 2`$ be any even integer.
>
> 1. **(Exact Universal Sign Law — proving the sign pattern first recorded in Issue #174):** For every triple $`(a, b, c) \in \mathbb{Z}_{\ge 0}^3`$ with $`a + 2b + 3c = 2m`$, the coefficient $`c_{a,b,c}^{(2m)}`$ is nonzero and satisfies
>
> ```math
> \mathop{\mathrm{sign}}\!\bigl(c_{a,b,c}^{(2m)}\bigr) \;=\; (-1)^{b(c+1)+c} \;=\; (-1)^{b(a+1)+c} \;=\; (-1)^{k_1 k_2 + k_1 k_3 + k_2 k_3} \;=\; \begin{cases} (-1)^b & \text{if } c \text{ is even,} \\ -1 & \text{if } c \text{ is odd.} \end{cases}
> ```
>
> Equivalently, decomposing $`P_{2m} = P_{2m}^{\mathrm{even}} + P_{2m}^{\mathrm{odd}}`$ according to the parity of the $`e_3`$-exponent $`c`$, every admissible coefficient of $`P_{2m}^{\mathrm{even}}(e_1, -e_2, e_3)`$ and of $`-P_{2m}^{\mathrm{odd}}(e_1, e_2, e_3)`$ is strictly positive.
>
> 2. **(Universal Slice Real-Rootedness):**
>    - *(Interior slices, $`n \ge 132`$):* For every even $`n = 2m \ge 132`$ and every $`2 \le c \le \lfloor (2m-3)/3 \rfloor`$, the degree-$`D_c`$ univariate polynomial $`Q_c^{(2m)}(1, u)`$ has $`D_c`$ **simple real roots**: all strictly positive in $`(0, +\infty)`$ (with at least $`D_c - 1`$ strictly inside $`(0, 1/4)`$) when $`c`$ is even, and all strictly negative in $`(-\infty, 0)`$ when $`c`$ is odd. These roots are strictly interleaved by the universal trigonometric sample points $`u_j`$ of Theorem 4.1.
>    - *(All four boundary slices, all even $`n = 2m \ge 2`$):* $`Q_0^{(2m)}(1, u) = (1 - 4u)^m`$; the $`a = 0`$ slice $`e_2^{-m} P_{2m}(0, e_2, e_3)`$ has $`\lfloor m/3 \rfloor`$ simple strictly positive real roots in $`e_3^2/e_2^3`$; the $`b = 0`$ slice $`e_1^{-2m} P_{2m}(e_1, 0, e_3)`$ has $`\lfloor 2m/3 \rfloor`$ simple strictly positive real roots in $`e_3/e_1^3`$; and for $`c = 1`$, $`c_{2m-3-2b, b, 1}^{(2m)} = 2m\bigl((-4)^{b+1}\binom{m-1}{b+1} - \gamma_{b+1}\bigr) < 0`$ for all $`0 \le b \le m - 2`$, where $`\gamma_r > 4^r \binom{m-1}{r}`$ for $`1\le r\le m-1`$. Here the $`\gamma_r`$ are the elementary symmetric functions of the positive reciprocal-pair parameters of the simple negative-real-rooted palindromic polynomial $`A_{2m-1}^{(2m)}(u)`$.

> **Corollary 1.2 (Bardakov–Kozlovskaya Conjecture 3.3(2)).**\
> For every even integer $`n = 2m \ge 2`$ and every $`(a, b, c) \in \mathbb{Z}_{\ge 0}^3`$ with $`a + 2b + 3c = 2m`$, we have $`c_{a,b,c}^{(2m)} \ne 0`$. This is the even-order nonvanishing assertion. Part (1) is a separate divisibility problem.

### 1.3 Cases and numerical bounds

For $`n \ge 132`$, every coefficient $`c_{a,b,c}^{(2m)}`$ belongs either to one of the four boundary families ($`c = 0, a = 0, b = 0, c = 1`$; note $`n - 3c \in \{0, 1, 2\}`$ contains only $`a = 0`$ and $`b = 0`$ coefficients) or to an interior slice $`2 \le c \le \lfloor (n-3)/3 \rfloor`$. By Theorem 4.1, sign-definiteness and simple real-rootedness of $`Q_c^{(2m)}(1, u)`$ follow from $`(-1)^j Q_c^{(2m)}(1, u_j) > 0`$ at every strictly interior sample index

```math
j \in \mathcal{J}_{n, c} := \bigl\{\, c + 1,\; c + 2,\; \dots,\; m - \lceil c/2 \rceil - \mathbf{1}_{c\text{ even}} \,\bigr\}.
```

Define the separation parameter $`\kappa(n, c, j) := 2\pi \frac{\sin\psi_j \sin\alpha_1}{\sin\theta_c}`$, where $`\theta_c = \frac{c\pi}{n}`$, $`\psi_j = \frac{j\pi}{n}`$, $`\alpha_1 = \frac{(j+c)\pi}{n}`$, and set $`d := \gcd(c, j) \ge 1`$, $`q := c/d \ge 1`$. The infinite parameter space is partitioned without crevices as follows:

| Component | Exact Parameter Domain | Method / Arithmetic | Worst Certified Margin | Review record |
|---|---|---|---|---|
| **Finite Base** (Sec. 2) | All even $`n = 2, 4, \dots, 130`$; all admissible $`(a,b,c)`$ ($`33{,}417`$ coeffs) | Exact integer arithmetic (Newton + Kronecker + $`S_3`$ symmetry) | 0 zeros, 0 sign violations | Original audit (`#39`, `#57`) |
| **Boundaries** (Sec. 3) | All even $`n \ge 2`$; $`c=0`$, $`a=0`$, $`b=0`$, $`c=1`$ | Pure algebraic/analytic proofs (Resultants, Rolle, Maclaurin) | Exact closed form | Original audit (`#42`, `#45`) |
| **Regime 1** (Sec. 4) | $`n \ge 84`$, $`2 \le c \le \lfloor\frac{n-3}{3}\rfloor`$, $`j \in \mathcal{J}_{n,c}`$, $`\kappa \ge 2.5`$ | Pure closed-form 6-subcase elementary inequalities (0 search) | **`+0.4699`** ($`\kappa \ge 3.0`$), **`+0.07479`** ($`\kappa \ge 2.5`$) | Original audit (`#59`, `#61`) |
| **Lemma R2.1** (Sec. 5.1) | Regime 2 universal perturbation ($`\kappa < 2.5`$, $`n \ge 132`$) | 50-digit `mpmath.iv` (0 loops) | $`R_z/R_y \le e^{-37.8480/\kappa}`$, $`c_{\text{se}} \ge 3.16793`$ | Original audit (`#74`) |
| **Sub-regime 2A** (Sec. 5.2) | Regime 2, $`c\kappa^2 \ge 42`$ | Exact small/large root pairing, 50-digit `mpmath.iv` | **`+0.220613 > 0`** | Original audit (`#74`) |
| **Sub-regime 2C-Upgrade** (Sec. 5.3) | Regime 2, $`c q \kappa \le 0.90`$ | Rescaled circle + Pólya–Szegő + KL harmonics, 50-digit `mpmath.iv` | **`+0.4414`** ($`q=1`$), **`+0.2663`** ($`q\ge 2`$) | Original audit (`#77`) |
| **Piece G2 ($`D=0`$ Major)** (Sec. 5.4) | Regime 2, $`c\kappa^2 < 42`$, $`c q \kappa \ge 0.85`$, $`d \ge 2`$, $`\kappa < 2.5`$ ($`q=1`$) or $`q^2\kappa \le 2.0`$ ($`q\ge 2`$) | Two-sided Fourier estimate, Euler–Maclaurin and annulus perturbation, 50-digit `mpmath.iv` | **`+0.22820`** ($`q\ge 2`$), **`+0.26264`** ($`q=1`$) | Revised after review |
| **Piece G1 (Minor Arcs)** (Sec. 5.5) | Regime 2, $`c\kappa^2 < 42`$, $`q \ge 2`$, $`X \ge 0.88`$ ($`d=1`$) or $`X \ge 2.0`$ ($`d\ge 2`$), outside G3 core ($`C_\tau = 45`$) | Exact HS duality + CF Fibonacci ladder + $`D_r^2`$-cancellation + $`m`$-space + unit-circle perturbation, 50-digit `mpmath.iv` | **`+0.03784 > 0`** ($`\lvert \Phi^{\text{ex}}\rvert \le 1.53215 < \pi/2`$) | Original audit (`#101`) |
| **Piece G3 ($`D\ne 0`$ Major)** (Sec. 6) | Regime 2, $`c\kappa^2 < 42`$, $`r_0 j = c p_0 + D`$ ($`D\ne 0`$), $`\tilde{c}\ge 10 D^2`$, $`r_0\kappa\le 0.45`$, $`r_0^3 c\kappa^2\le 60`$, $`\tilde{c}\tau^2/D^4 \ge 40`$ | Exact finite-$`n`$ IBP + sector identity + residues of both signs + Pigeonhole-Annulus, 50-digit `mpmath.iv` | `> 0.05` in each case | Revised after review |

**Coverage of all even degrees.**
1. *Degree & boundary bridge:* Finite Base covers all $`n \le 130`$; Boundary Theorems 3.3–3.5 cover $`c = 0, a = 0, b = 0, c = 1`$ (and all $`c > \lfloor (n-3)/3 \rfloor`$) for all $`n \ge 2`$.
2. *$`\kappa`$-seam & $`c\kappa^2`$-seam:* For $`n \ge 132`$ and $`2 \le c \le \lfloor (n-3)/3 \rfloor`$, $`j \in \mathcal{J}_{n,c}`$, Regime 1 ($`\kappa \ge 2.5`$) and Regime 2 ($`\kappa < 2.5`$) are exact complements; inside Regime 2, Sub-regime 2A ($`c\kappa^2 \ge 42`$) and $`\{c\kappa^2 < 42\}`$ are exact complements.
3. *$`cq\kappa`$-seam & complete trichotomy inside $`\{c\kappa^2 < 42, cq\kappa > 0.90\}`$:* Sub-regime 2C-Upgrade covers $`cq\kappa \le 0.90`$. For any remaining point ($`cq\kappa > 0.90 > 0.88 > 0.85`$, $`c\kappa^2 < 42`$, $`\kappa < 2.5`$), set $`d = \gcd(c, j) \ge 1`$, $`q = c/d \ge 1`$, $`X = q^2\kappa`$:
   - *Case (i) $`q = 1`$:* Then $`d = c \ge 2`$, $`cq\kappa > 0.85`$, and $`\kappa < 2.5 = K_{\text{G2}, q=1} \implies`$ covered by **Piece G2**!
   - *Case (ii) $`q \ge 2, d \ge 2, X \le 2.0`$:* Then $`d \ge 2`$, $`q^2\kappa \le 2.0 = K_{\text{G2}}`$, $`cq\kappa > 0.85 \implies`$ covered by **Piece G2**!
   - *Case (iii) $`q \ge 2`$, and either $`d = 1`$ (where $`X = cq\kappa > 0.90 > 0.88`$) or ($`d \ge 2`$ and $`X > 2.0`$):* Either there exists a coprime $`(p_0, r_0)`$ with $`D = r_0 j - c p_0 \ne 0`$ satisfying all four inner Piece G3 inequalities ($`\tilde{c} \ge 10 D^2, r_0\kappa \le 0.45, r_0^3 c\kappa^2 \le 60, \tilde{c}\tau^2/D^4 \ge 45 > 40`$) $`\implies`$ covered by **Piece G3** (with strict overlap $`[40, 45]`$); or no such $`(p_0, r_0)`$ exists $`\implies`$ covered by **Piece G1**!

The [finite partition check](verify/check_coverage.py) classifies all $`3{,}012`$ Regime 2 points for even $`132\le n\le300`$. It assigns 619 to 2A, 330 to G2 and 2,063 to G1. This finite check samples neither 2C nor G3.

---

## 2. Finite Exact Integer Base ($`n = 2, 4, \dots, 130`$)

> **Theorem 2.1 (Exact Integer Verification for $`n \le 130`$).**\
> For every even integer $`n \in \{2, 4, \dots, 130\}`$ ($`65`$ even degrees) and every admissible triple $`(a, b, c) \in \mathbb{Z}_{\ge 0}^3`$ with $`a + 2b + 3c = n`$, the exact integer coefficient $`c_{a,b,c}^{(n)}`$ is nonzero and satisfies $`\mathop{\mathrm{sign}}(c_{a,b,c}^{(n)}) = (-1)^{b(c+1)+c}`$.

*Proof and Verification Methodology.* Viewing $`p_n(x, y, z) = \sum_{j=0}^{n} (-1)^j E_j(x, y) z^{n-j}`$ as a monic degree-$`n`$ polynomial in $`z`$ with roots $`r_k = (\alpha + \zeta^k\beta)^n`$, the $`r`$-th Newton power sum of its roots is given identically by

```math
S_r(x, y) := \sum_{k=0}^{n-1} r_k^r = n \sum_{a=0}^{r} \binom{nr}{na} x^{r-a} y^a \qquad (n \text{ even}).
```

From $`S_1, \dots, S_n`$, Newton's identities $`r E_r = \sum_{i=1}^{r} (-1)^{i-1} E_{r-i} S_i`$ compute the exact integer homogeneous polynomials $`E_r(x, y)`$ using exact arbitrary-precision integer arithmetic (`verify/engine.py`). Converting $`p_n(x, y, z)`$ from the $`(s_1, s_2, z)`$-basis ($`s_1 = x+y, s_2 = xy`$) to the $`(e_1, e_2, e_3)`$-basis uses exact peeling by $`c = 0, 1, \dots, \lfloor n/3 \rfloor`$: at $`z = 0`$ one reads off $`Q_c^{(n)}(s_1, s_2)`$ directly, subtracts $`Q_c^{(n)}(s_1 + z, s_2 + s_1 z)`$ using pure integer additions, and divides cleanly by $`e_3 = s_2 z`$ with zero remainder.

For $`n \in \{86, 88, \dots, 130\}`$, `verify/fast_certify_140.py` exploits $`S_3`$-symmetry (every partition $`k_1 \ge k_2 \ge k_3`$ with $`k_1+k_2+k_3 = n`$ satisfies $`k_2 + k_3 \le \lfloor 2n/3 \rfloor`$, so $`E_0, \dots, E_{\lfloor 2n/3 \rfloor}`$ completely determine $`p_n`$ with redundant symmetry self-checks on all overlapping monomials) together with exact divide-and-conquer Kronecker polynomial multiplication in balanced base-$`2^B`$ representation (asserting zero carry overflow).

**Independent Cross-Checks and Exact Counts (original audit `#39`, `#57`)**
1. For $`n\in\{1,2,3,4,6\}`$, `verify/engine.py` compares the coefficients with both the direct SymPy resultant $`\mathop{\mathrm{Res}}_u(u^n-x,(t+u)^n-(-1)^n y)\big|_{t^n=z}`$ and the Buchstaber–Kornev determinant.
2. `verify/fast_certify_140.py` cross-verified to exact bit-for-bit equality against `verify/engine.py` across all $`n \in \{2, 4, \dots, 30\}`$.
3. **Exact certified counts:**
   - $`n = 2, 4, \dots, 60`$ ($`30`$ even degrees, `verify/engine.py`) and $`n = 62, 64, \dots, 84`$ ($`12`$ even degrees, `verify/stress_to_84.py`): **$`9{,}464`$** exact integer coefficients; $`0`$ zeros; $`0`$ sign-law violations.
   - $`n = 86, 88, \dots, 130`$ ($`23`$ even degrees, `verify/fast_certify_140.py`): **$`23{,}953`$** exact integer coefficients; $`0`$ zeros; $`0`$ sign-law violations.
   - **Combined ($`n = 2, 4, \dots, 130`$, $`65`$ even degrees):** **$`33{,}417`$** exact integer coefficients; $`0`$ zeros; $`0`$ sign-law violations. $`\square`$

---

## 3. Exact Structural Resultants & Complete Proofs of All Four Boundary Families

### 3.1 Two Exact Structural Resultants

> **Theorem 3.1 (Depressed-Cubic Resultant).**\
> Let $`t^3 - u t - v = 0`$ have roots $`t_1, t_2, t_3`$ (so $`t_1 + t_2 + t_3 = 0`$), and set $`\eta := v^2`$, $`x = t_1^{2m}`$, $`y = t_2^{2m}`$, $`z = t_3^{2m}`$. Then $`e_3(x, y, z) = \eta^m`$, while $`e_1(x, y, z) = \Pi_{2m}(u, \eta)`$ and $`e_2(x, y, z) = \Sigma_{2m}(u, \eta)`$ are given explicitly by Waring's formulas:
>
> ```math
> \Pi_{2m}(u, \eta) := \sum_{r=0}^{\lfloor m/3 \rfloor} \frac{2m}{m - r}\binom{m - r}{2r} u^{m - 3r}\eta^r, \qquad \Sigma_{2m}(u, \eta) := \sum_{j=0}^{\lfloor 2m/3 \rfloor} (-1)^j \frac{m}{m - j}\binom{2m - 2j}{j} u^{2m - 3j}\eta^j.
> ```
>
> Consequently:
> - When $`3 \nmid m`$: $`P_{2m}(e_1, e_2, \eta^m) = \mathop{\mathrm{Res}}_u\bigl(\Pi_{2m}(u, \eta) - e_1,\; \Sigma_{2m}(u, \eta) - e_2\bigr)`$ (exact normalization $`+1`$).
> - When $`m = 3K`$: $`\Pi_{6K}`$ and $`\Sigma_{6K}`$ are polynomials in $`w = u^3`$, and $`P_{6K}(e_1, e_2, e_3) = \prod_{h=0}^2 R_K(e_1, e_2, \xi^h\eta)`$ for $`\eta^m=e_3`$ and a primitive $`m`$-th root $`\xi`$, where $`R_K(e_1, e_2, \eta) := \mathop{\mathrm{Res}}_w\bigl(\tilde{\Pi}_{6K}(w, \eta) - e_1,\; \tilde{\Sigma}_{6K}(w, \eta) - e_2\bigr)`$.

*Proof.* The vanishing $`p_{2m}(x, y, z) = 0`$ is equivalent to $`t_1 + t_2 + t_3 = 0`$ for some $`2m`$-th roots $`t_1, t_2, t_3`$ of $`x, y, z`$ (since $`-1 = \zeta^m`$). Such $`(t_1, t_2, t_3)`$ are the roots of a depressed cubic $`t^3 - u t - v = 0`$ with $`v^{2m} = xyz = e_3`$ and $`u = -(t_1 t_2 + t_2 t_3 + t_3 t_1)`$. Waring's power-sum formulas for $`t_1^{2m} + t_2^{2m} + t_3^{2m}`$ and $`(t_1 t_2)^{2m} + (t_2 t_3)^{2m} + (t_3 t_1)^{2m}`$ give $`\Pi_{2m}(u, v^2)`$ and $`\Sigma_{2m}(u, v^2)`$.

Choose $`\eta^m=e_3`$ and let $`\xi`$ be a primitive $`m`$-th root of unity. First suppose $`3\nmid m`$. For each $`\rho^m=1`$ choose $`\alpha^m=1`$ with $`\alpha^3=\rho`$. Replacing $`(u,\eta)`$ by $`(\alpha u,\rho\eta)`$ leaves both Waring sums unchanged. Hence the roots in the first resultant are permuted by rescaling and the product of the second polynomial over those roots is unchanged. The leading coefficient of the first polynomial is always $`2`$. The resultant thus depends only on $`\eta^m`$.

If $`m=3K`$, replace $`(w,\eta)`$ by $`(\rho w,\rho\eta)`$ for $`\rho^K=1`$. The sums are homogeneous of degrees $`K`$ and $`2K`$ in these two variables. The same argument gives $`R_K(e_1,e_2,\eta)=S_K(e_1,e_2,\eta^K)`$ for a polynomial $`S_K`$. As $`h`$ runs from $`0`$ to $`2`$, $`(\xi^h\eta)^K`$ runs through the three roots of $`Z^3=e_3`$ with multiplicities. The product is the resultant of $`Z^3-e_3`$ and $`S_K(e_1,e_2,Z)`$, hence a polynomial in $`e_1,e_2,e_3`$.

In either case give $`(u,\eta)`$ weights $`(1,3)`$ and $`(e_1,e_2,e_3)`$ weights $`(m,2m,3m)`$. Under the associated scaling each evaluation of the second polynomial has weight $`2m`$. There are $`m`$ evaluations, or $`K`$ in each of three factors. The proposed expression therefore has weight $`2m^2`$. Substitute $`(x,y,z)=(A^{2m},B^{2m},C^{2m})`$. The resulting polynomial has degree $`(2m)^2`$ and vanishes on each hyperplane $`C+\zeta^i A+\zeta^j B=0`$ for $`0\le i,j<2m`$. Indeed the three summands supply the depressed cubic, and the resultant expression covers every choice of $`v^2`$ above $`e_3`$. These $`(2m)^2`$ distinct linear factors give exactly the pullback of $`p_{2m}`$, up to a constant. At $`\eta=0`$, the resultant of $`2U^d-e_1`$ and $`U^{2d}-e_2`$ is $`(e_1^2-4e_2)^d`$, with $`d=m`$ or $`d=K`$ in each factor. At $`z=0`$ this gives $`(x-y)^{2m}=p_{2m}(x,y,0)`$ and fixes the constant to $`+1`$. $`\square`$

> **Theorem 3.2 (Half-Size Lucas–Chebyshev Resultant).**\
> For any integer $`n \ge 1`$, define the Lucas–Chebyshev polynomial
>
> ```math
> L_n(u) := \sum_{r=0}^{\lfloor n/2 \rfloor} (-1)^r \frac{n}{n - r}\binom{n - r}{r} u^r,
> ```
>
> which satisfies the algebraic identity $`L_n(t(1 - t)) = t^n + (1 - t)^n`$. Then for every even integer $`n = 2m \ge 2`$ and all $`p, q \in \mathbb{C}`$,
>
> ```math
> P_{2m}(1 + q - p,\, q,\, p) \;=\; \mathop{\mathrm{Res}}_u\!\bigl(L_{2m}(u) + u^{2m} - q,\; u^{2m} - p\bigr) \;=\; \prod_{k=0}^{2m-1}\left(L_{2m}(\zeta^k p^{1/2m}) + p - q\right).
> ```

*Proof.* First verify $`L_n(t(1 - t)) = t^n + (1 - t)^n`$: setting $`x_1 = t`$, $`x_2 = 1 - t`$ gives $`x_1 + x_2 = 1`$ and $`x_1 x_2 = t(1 - t) = u`$, so Waring's formula yields $`x_1^n + x_2^n = \sum_{r=0}^{\lfloor n/2 \rfloor} (-1)^r \frac{n}{n-r}\binom{n-r}{r} (x_1 + x_2)^{n-2r}(x_1 x_2)^r = L_n(u)`$.

Now fix a nonzero complex parameter $`p \in \mathbb{C}\setminus\{0\}`$ and view both sides as polynomials in $`q`$. Let $`u_k := \zeta^k p^{1/(2m)}`$ ($`k = 0, 1, \dots, 2m - 1`$) be the $`2m`$ distinct $`2m`$-th roots of $`p`$, and set $`q_k(p) := L_{2m}(u_k) + p`$.
1. **Distinctness of the $`2m`$ roots $`q_k(p)`$ for small $`p \ne 0`$:** From the explicit expansion $`L_{2m}(u) = 1 - 2m u + O(u^2)`$ near $`u = 0`$, we have $`q_k(p) = 1 + p - 2m\,\zeta^k p^{1/(2m)} + O(|p|^{2/(2m)})`$ as $`p \to 0`$. Because $`2m \ne 0`$ and $`\zeta^0, \zeta^1, \dots, \zeta^{2m-1}`$ are pairwise distinct, there exists $`\delta > 0`$ such that for every $`p`$ with $`0 < |p| < \delta`$, the $`2m`$ complex values $`q_0(p), \dots, q_{2m-1}(p)`$ are **pairwise distinct** (hence all roots of the RHS $`\prod_{k=0}^{2m-1}(q_k(p) - q) = \mathop{\mathrm{Res}}_u(L_{2m}(u) + u^{2m} - q,\, u^{2m} - p)`$ in $`q`$ are simple).
2. **Vanishing of the LHS at all $`2m`$ distinct values $`q_k(p)`$:** For each $`k \in \{0, \dots, 2m - 1\}`$, pick $`t_k \in \mathbb{C}`$ satisfying $`t_k(1 - t_k) = u_k`$ and set $`x_k := t_k^{2m}`$, $`y_k := (1 - t_k)^{2m}`$, $`z_k := 1`$. Then $`e_3(x_k, y_k, 1) = (t_k(1 - t_k))^{2m} = u_k^{2m} = p`$, $`x_k + y_k = L_{2m}(u_k)`$, $`e_2(x_k, y_k, 1) = p + L_{2m}(u_k) = q_k(p)`$, and $`e_1(x_k, y_k, 1) = 1 + q_k(p) - p`$. Moreover, choosing $`2m`$-th roots $`\alpha_k = t_k`$ and $`\beta_k = 1 - t_k`$, the $`r = 0`$ factor of $`p_{2m}(x_k, y_k, 1) = \prod_{r=0}^{2m-1}(1 - (\alpha_k + \zeta^r \beta_k)^{2m})`$ is $`1 - (t_k + (1 - t_k))^{2m} = 0`$, so $`P_{2m}(1 + q_k(p) - p,\, q_k(p),\, p) = 0`$ for all $`k = 0, \dots, 2m - 1`$.
3. **Degree and leading coefficient in $`q`$:** Writing $`P_{2m}(1 + q - p, q, p) = \sum_{a+2b+3c=2m} c_{a,b,c}^{(2m)}(1 + q - p)^a q^b p^c`$, every monomial has $`q`$-degree $`a + b \le a + 2b + 3c = 2m`$, with equality if and only if $`b = c = 0`$ and $`a = 2m`$. By Theorem 3.3 below (which uses only $`z = 0`$), $`c_{2m, 0, 0}^{(2m)} = 1`$, so the LHS is monic of degree $`2m`$ in $`q`$; the RHS $`\prod_{k=0}^{2m-1}(q_k(p) - q)`$ is likewise monic of degree $`2m`$ in $`q`$ since $`(-1)^{2m} = +1`$.

For every $`0 < |p| < \delta`$, both sides are monic degree-$`2m`$ polynomials in $`q`$ sharing the same $`2m`$ pairwise distinct roots $`q_0(p), \dots, q_{2m-1}(p)`$, so they are identically equal in $`q`$ for all $`0 < |p| < \delta`$ — and therefore identically equal in $`\mathbb{Z}[p, q]`$. $`\square`$

### 3.2 Complete Proofs of All Four Boundary Families (All Even $`n = 2m \ge 2`$)

> **Theorem 3.3 (Boundary Family $`c = 0`$).**\
> For every even $`n = 2m \ge 2`$, $`Q_0^{(2m)}(e_1, e_2) = (e_1^2 - 4e_2)^m`$, hence $`c_{2m-2b, b, 0}^{(2m)} = (-4)^b \binom{m}{b}`$ has exact sign $`(-1)^b`$ for all $`0 \le b \le m`$.

*Proof.* Setting $`z = 0`$ ($`e_3 = 0`$, $`e_1 = x + y`$, $`e_2 = xy`$) gives $`p_{2m}(x, y, 0) = \prod_{k=0}^{2m-1}\bigl(-(\alpha + \zeta^k \beta)^{2m}\bigr) = \bigl(\prod_{k=0}^{2m-1}(\alpha + \zeta^k \beta)\bigr)^{2m} = (\alpha^{2m} - \beta^{2m})^{2m} = (x - y)^{2m} = (e_1^2 - 4e_2)^m`$. $`\square`$

> **Theorem 3.4 (Boundary Families $`a = 0`$ and $`b = 0`$).**\
> For every even integer $`n = 2m \ge 2`$:
> 1. The univariate polynomial $`f_a^{(2m)}(w) := \sum_{q=0}^{\lfloor m/3 \rfloor} c_{0,\, m-3q,\, 2q}^{(2m)}\, w^q`$ has $`\lfloor m/3 \rfloor`$ simple strictly positive real roots in $`w = e_3^2/e_2^3 \in (0, +\infty)`$, and consequently $`\mathop{\mathrm{sign}}(c_{0, m-3q, 2q}^{(2m)}) = (-1)^{m-q}`$ for all $`0 \le q \le \lfloor m/3 \rfloor`$.
> 2. The univariate polynomial $`f_b^{(2m)}(w) := \sum_{c=0}^{\lfloor 2m/3 \rfloor} c_{2m-3c,\, 0,\, c}^{(2m)}\, w^c`$ has $`\lfloor 2m/3 \rfloor`$ simple strictly positive real roots in $`w = e_3/e_1^3 \in (0, +\infty)`$, and consequently $`\mathop{\mathrm{sign}}(c_{2m-3c, 0, c}^{(2m)}) = (-1)^c`$ for all $`0 \le c \le \lfloor 2m/3 \rfloor`$.

*Proof.* Parameterize $`u \in [1/4, +\infty)`$ by $`u = \frac{1}{4\cos^2\theta}`$ for $`\theta \in [0, \pi/2)`$. Since $`t = \frac{1 + i\tan\theta}{2} = \frac{e^{i\theta}}{2\cos\theta}`$ satisfies $`1 - t = \frac{e^{-i\theta}}{2\cos\theta}`$ and $`t(1 - t) = \frac{1}{4\cos^2\theta} = u`$, the defining identity $`L_{2m}(t(1 - t)) = t^{2m} + (1 - t)^{2m}`$ gives

```math
L_{2m}\!\left(\frac{1}{4\cos^2\theta}\right) = \frac{2\cos(2m\theta)}{(2\cos\theta)^{2m}}.
```

Differentiating directly yields the two exact trigonometric derivative identities:

```math
\frac{d}{d\theta}\!\left[\frac{2\cos(2m\theta)}{(2\cos\theta)^{2m}}\right] = \frac{-8m\sin((2m - 1)\theta)}{(2\cos\theta)^{2m+1}}, \qquad \frac{d}{d\theta}\!\left[2(2\cos\theta)^{2m}\cos(2m\theta) + 1\right] = -8m(2\cos\theta)^{2m-1}\sin((2m + 1)\theta).
```

**Part 1 ($`a = 0`$, i.e. $`e_1 = 0`$):** Setting $`q = p - 1`$ in Theorem 3.2 gives $`P_{2m}(0, p - 1, p) = \mathop{\mathrm{Res}}_u(L_{2m}(u) + 1,\, u^{2m} - p)`$. On the other hand, $`P_{2m}(0, p - 1, p) = (p - 1)^m f_a^{(2m)}\bigl(\frac{p^2}{(p - 1)^3}\bigr)`$. Thus every root $`u_* \in (1, +\infty)`$ of $`L_{2m}(u) + 1 = 0`$ produces a root $`p_* = u_*^{2m} \in (1, +\infty)`$ of $`P_{2m}(0, p - 1, p)`$, hence a strictly positive real root $`w_* = \frac{p_*^2}{(p_* - 1)^3} \in (0, +\infty)`$ of $`f_a^{(2m)}(w) = 0`$. Since $`\frac{d}{dp}\frac{p^2}{(p - 1)^3} = -\frac{p(p + 2)}{(p - 1)^4} < 0`$ on $`(1, +\infty)`$, distinct roots $`u_* \in (1, +\infty)`$ map injectively to distinct roots $`w_* \in (0, +\infty)`$.

Define $`h_a(\theta) := L_{2m}(\frac{1}{4\cos^2\theta}) + 1 = \frac{2\cos(2m\theta)}{(2\cos\theta)^{2m}} + 1`$ on $`\theta \in (\pi/3, \pi/2)`$ (where $`2\cos\theta \in (0, 1)`$, so $`u \in (1, +\infty)`$). Set $`r_{\min} := m - \lfloor m/3 \rfloor`$ and evaluate $`h_a`$ at the critical points $`\theta_r := \frac{r\pi}{2m - 1}`$ for $`r = r_{\min}, r_{\min}+1, \dots, m - 1`$. Since $`3 r_{\min} = 2m + (m - 3\lfloor m/3 \rfloor) \ge 2m > 2m - 1`$, every $`\theta_r`$ lies strictly inside $`(\pi/3, \pi/2)`$, so $`2\cos\theta_r \in (0, 1)`$, hence $`(2\cos\theta_r)^{1-2m} > 1`$. Because $`2m\theta_r = r\pi + \theta_r`$, we have $`\cos(2m\theta_r) = (-1)^r\cos\theta_r`$, giving

```math
h_a(\theta_r) = 1 + (-1)^r (2\cos\theta_r)^{1 - 2m}, \qquad \mathop{\mathrm{sign}}(h_a(\theta_r)) = (-1)^r \qquad (r = r_{\min}, \dots, m - 1).
```

Finally, as $`\theta \to \frac{\pi}{2}^-`$, $`2\cos\theta \to 0^+`$ and $`\cos(2m\theta) \to \cos(m\pi) = (-1)^m`$, so $`h_a(\theta) \sim 2(-1)^m (2\cos\theta)^{-2m}`$ has sign $`(-1)^m`$. Thus across the $`\lfloor m/3 \rfloor + 1`$ ordered points $`\theta_{r_{\min}} < \dots < \theta_{m-1} < \frac{\pi}{2}^-`$, $`h_a(\theta)`$ strictly alternates sign $`\lfloor m/3 \rfloor`$ times, yielding $`\lfloor m/3 \rfloor`$ distinct roots in $`(\pi/3, \pi/2)`$ and hence all $`\lfloor m/3 \rfloor`$ simple strictly positive real roots of $`f_a^{(2m)}(w)`$. Since $`f_a^{(2m)}(0) = c_{0, m, 0}^{(2m)} = (-4)^m`$ (Theorem 3.3, sign $`(-1)^m`$), Vieta's formulas force $`\mathop{\mathrm{sign}}(c_{0, m-3q, 2q}^{(2m)}) = (-1)^m (-1)^q = (-1)^{m-q}`$.

**Part 2 ($`b = 0`$, i.e. $`e_2 = 0`$):** Setting $`q = 0`$ in Theorem 3.2 gives $`P_{2m}(1 - p, 0, p) = \mathop{\mathrm{Res}}_u(L_{2m}(u) + u^{2m},\; u^{2m} - p) = (1 - p)^{2m} f_b^{(2m)}\bigl(\frac{p}{(1 - p)^3}\bigr)`$. Every root $`u_* \in (1/4, 1)`$ of $`L_{2m}(u) + u^{2m} = 0`$ yields $`p_* = u_*^{2m} \in (4^{-2m}, 1)`$ and a root $`w_* = \frac{p_*}{(1 - p_*)^3} \in (0, +\infty)`$ of $`f_b^{(2m)}(w) = 0`$; since $`\frac{d}{dp}\frac{p}{(1 - p)^3} = \frac{1 + 2p}{(1 - p)^4} > 0`$ on $`(0, 1)`$, distinct $`u_* \in (1/4, 1)`$ map injectively to distinct $`w_* \in (0, +\infty)`$.

Define $`h_b(\theta) := (2\cos\theta)^{4m}(L_{2m}(\frac{1}{4\cos^2\theta}) + (\frac{1}{4\cos^2\theta})^{2m}) = 2(2\cos\theta)^{2m}\cos(2m\theta) + 1`$ on $`\theta \in [0, \pi/3)`$ (where $`2\cos\theta \in (1, 2]`$, so $`u \in [1/4, 1)`$). At the $`\lfloor 2m/3 \rfloor + 1`$ critical points $`\tilde{\theta}_r := \frac{r\pi}{2m + 1}`$ for $`r = 0, 1, \dots, \lfloor 2m/3 \rfloor`$, we have $`\tilde{\theta}_{\lfloor 2m/3 \rfloor} \le \frac{2m\pi}{3(2m + 1)} < \frac{\pi}{3}`$, so $`2\cos\tilde{\theta}_r > 1`$ and $`(2\cos\tilde{\theta}_r)^{2m+1} > 1`$. Because $`2m\tilde{\theta}_r = r\pi - \tilde{\theta}_r`$, we have $`\cos(2m\tilde{\theta}_r) = (-1)^r\cos\tilde{\theta}_r`$, giving

```math
h_b(\tilde{\theta}_r) = 1 + (-1)^r (2\cos\tilde{\theta}_r)^{2m + 1}, \qquad \mathop{\mathrm{sign}}(h_b(\tilde{\theta}_r)) = (-1)^r \qquad (r = 0, 1, \dots, \lfloor 2m/3 \rfloor).
```

Since $`h_b(0) = 2^{2m+1} + 1 > 0`$, this yields $`\lfloor 2m/3 \rfloor`$ distinct roots strictly inside $`(0, \pi/3)`$, hence all $`\lfloor 2m/3 \rfloor`$ simple strictly positive real roots of $`f_b^{(2m)}(w)`$. Since $`f_b^{(2m)}(0) = c_{2m, 0, 0}^{(2m)} = +1 > 0`$, Vieta's formulas give $`\mathop{\mathrm{sign}}(c_{2m-3c, 0, c}^{(2m)}) = (-1)^c`$. $`\square`$

> **Theorem 3.5 (Boundary Family $`c = 1`$).**\
> For every even integer $`n = 2m \ge 4`$ and every $`0 \le b \le m - 2`$, we have $`c_{2m-3-2b,\, b,\, 1}^{(2m)} < 0`$.

*Proof.* Set $`x = 1`$, $`y = u`$, and differentiate $`p_n(1, u, z) = P_n(e_1, e_2, e_3) = (e_1^2 - 4e_2)^m + e_3 Q_1^{(2m)}(e_1, e_2) + O(e_3^2)`$ with respect to $`z`$ at $`z = 0`$ (where $`e_1 = 1+u`$, $`e_2 = u`$, $`e_3 = 0`$, $`\partial_z e_1 = 1`$, $`\partial_z e_2 = 1+u`$, $`\partial_z e_3 = u`$). Comparing the two sides yields:
- **From $`P_n(e_1, e_2, e_3)`$:** $`\bigl[\partial_z P_n\bigr]_{z=0} = -2m(1 + u)(1 - u)^{2m - 2} + u\, Q_1^{(2m)}(1 + u, u)`$.
- **From $`p_n(1, u, z) = \prod_{k=0}^{n-1}(z - (1 + \zeta^k u^{1/n})^n)`$:**

```math
\left[\frac{\partial p_n}{\partial z}\right]_{z=0} = -(1 - u)^n \sum_{k=0}^{n-1} \frac{1}{(1 + \zeta^k u^{1/n})^n} = -2m\, A_{2m - 1}^{(2m)}(u),
```

where for each $`1 \le r \le n`$ we define $`S_r(u) := \frac{1}{n}\sum_{k=0}^{n-1} (1 + \zeta^k u^{1/n})^{-r}`$, $`F_r(u) := (1 - u)^r S_r(u)`$, and $`A_{2m - 1}^{(2m)}(u) := F_{2m}(u)`$.

**Step 1 (Rolle Real-Rootedness of $`F_r`$):** Clearly $`S_1(u) = (1 - u)^{-1}`$, so $`F_1(u) = 1`$. Differentiating $`S_{r-1}(u)`$ term-by-term gives $`S_r(u) = S_{r-1}(u) + \frac{n u}{r - 1} S'_{r-1}(u)`$; multiplying by $`(1 - u)^r`$ produces the exact polynomial recurrence (for $`2 \le r \le n`$):

```math
(r - 1)\, F_r(u) \;=\; n u(1 - u)\, F'_{r-1}(u) \;+\; (r - 1)\bigl(1 + (n - 1)u\bigr)\, F_{r-1}(u).
```

The first two cases are $`F_1=1`$ and $`F_2=1+(n-1)u`$. For $`3\le r\le n`$ induction gives that $`F_r(u)`$ is a polynomial of exact degree $`r - 1`$ with constant term $`F_r(0) = 1`$, leading coefficient $`\binom{n - 1}{r - 1} > 0`$, and $`r - 1`$ simple strictly negative real roots: indeed, at the $`r - 2`$ simple negative roots $`\xi_1 < \dots < \xi_{r-2} < 0`$ of $`F_{r-1}`$, the factor $`n\xi_j(1 - \xi_j)`$ is strictly negative while $`F'_{r-1}(\xi_j)`$ alternates sign, giving strict sign alternation of $`F_r(\xi_j)`$; since $`F_r(0) = 1 > 0`$ and $`F'_{r-1}(\xi_{r-2}) > 0 \implies F_r(\xi_{r-2}) < 0`$, there is a root in $`(\xi_{r-2}, 0)`$, $`r - 3`$ roots between consecutive $`\xi_j`$, and one root in $`(-\infty, \xi_1)`$ (as the leading coefficient is positive).

**Step 2 (Palindromic Factorization & Exact Closed Form for $`c_{2m-3-2b, b, 1}^{(2m)}`$):** For $`r = n = 2m`$, the change $`k\mapsto -k`$ gives $`S_{2m}(u^{-1})=uS_{2m}(u)`$. It follows that $`A_{2m-1}^{(2m)}(u) = F_{2m}(u)`$ is monic, palindromic ($`A_{2m-1}^{(2m)}(u^{-1}) = u^{-(2m-1)} A_{2m-1}^{(2m)}(u)`$), of odd degree $`2m - 1`$, with $`2m - 1`$ simple strictly negative real roots. Therefore $`u = -1`$ is a root, and the remaining $`2m - 2`$ roots pair into reciprocals $`(r_j, r_j^{-1})`$ ($`r_j < -1`$, $`j = 1, \dots, m - 1`$). Setting $`c_j := -(r_j + r_j^{-1}) - 2 = (\sqrt{-r_j} - 1/\sqrt{-r_j})^2 > 0`$ and $`\gamma_r := e_r(c_1, \dots, c_{m-1}) > 0`$ ($`\gamma_0 = 1`$), we obtain

```math
\frac{A_{2m-1}^{(2m)}(u)}{1 + u} = \prod_{j=1}^{m-1}\bigl((1 + u)^2 + c_j u\bigr) = \sum_{r=0}^{m-1} \gamma_r\, (1 + u)^{2m - 2 - 2r}\, u^r.
```

Since $`(1 - u)^{2m - 2} = ((1 + u)^2 - 4u)^{m - 1} = \sum_{r=0}^{m-1} (-4)^r \binom{m - 1}{r} (1 + u)^{2m - 2 - 2r} u^r`$, the $`r = 0`$ terms cancel identically in $`u\, Q_1^{(2m)}(1 + u, u) = 2m\bigl((1 + u)(1 - u)^{2m - 2} - A_{2m - 1}^{(2m)}(u)\bigr)`$, yielding

```math
Q_1^{(2m)}(1 + u, u) = 2m \sum_{b=0}^{m-2} \left((-4)^{b+1}\binom{m - 1}{b + 1} - \gamma_{b+1}\right)(1 + u)^{2m - 3 - 2b} u^b,
```

and therefore the exact closed-form coefficient identity

```math
c_{2m - 3 - 2b,\, b,\, 1}^{(2m)} \;=\; 2m\left((-4)^{b+1}\binom{m - 1}{b + 1} - \gamma_{b+1}\right) \qquad (0 \le b \le m - 2).
```

**Step 3 (Maclaurin's Inequality & Alternating Trigonometric Sum):** Since $`c_1, \dots, c_{m-1} > 0`$, Maclaurin's inequality gives $`\bigl(\gamma_r / \binom{m-1}{r}\bigr)^{1/r} \ge \gamma_{m-1}^{1/(m-1)}`$ for every $`1 \le r \le m - 1`$. Thus $`\gamma_r > 4^r \binom{m-1}{r}`$ for all $`1 \le r \le m - 1`$ — and hence $`c_{2m-3-2b, b, 1}^{(2m)} < 0`$ for all $`b`$ — follows from the single inequality $`\gamma_{m-1} > 4^{m-1}`$. Evaluating $`\frac{A_{2m-1}^{(2m)}(u)}{1 + u}`$ at $`u = -1`$ via L'Hôpital's rule gives $`\gamma_{m-1} = (-1)^{m-1} (A_{2m-1}^{(2m)})'(-1)`$. Using $`u^{1/2m}\big|_{u=-1} = e^{i\pi/(2m)}`$ and $`1 + e^{i(2k+1)\pi/(2m)} = 2\cos\frac{(2k+1)\pi}{4m}\, e^{i(2k+1)\pi/(4m)}`$, differentiating $`A_{2m-1}^{(2m)}(u)`$ at $`u = -1`$ and pairing $`k`$ with $`2m - 1 - k`$ yields the exact alternating trigonometric sum (cross-checked in [`algebra/verify_c1_and_probe_c2.py`](algebra/verify_c1_and_probe_c2.py)):

```math
\gamma_{m - 1} \;=\; \frac{1}{2m}\sum_{k=0}^{m-1} (-1)^k \frac{\cos\theta_k}{\sin^{2m + 1}\theta_k}, \qquad \theta_k := \frac{(2k + 1)\pi}{4m}.
```

Because $`\theta \mapsto \frac{\cos\theta}{\sin^{2m+1}\theta}`$ is strictly decreasing on $`(0, \pi/2)`$ and $`\frac{\sin\theta_1}{\sin\theta_0} = 3 - 4\sin^2\frac{\pi}{4m} \ge 3 - 4\sin^2\frac{\pi}{8} = 1 + \sqrt{2} > 2`$ for all $`m \ge 2`$, the sum is at least the sum of its first two terms, with equality when $`m=2`$. Since $`\sin\theta_0<\theta_0`$, we still obtain the strict bound

```math
\gamma_{m - 1} \;>\; \frac{\cos(\pi/8)}{2m}\left(\frac{4m}{\pi}\right)^{2m + 1}\left(1 - \frac{1}{2^{2m + 1}}\right) \;>\; 4^{m - 1} \qquad \text{for all } m \ge 2.
```

The last inequality follows from $`\cos(\pi/8)>9/10`$, $`2/\pi>3/5`$, $`1-2^{-2m-1}\ge31/32`$ and $`4m/\pi>5/2`$. These give a lower bound of $`\tfrac12(5/2)^{2m}>4^{m-1}`$. This proves $`c_{2m-3-2b, b, 1}^{(2m)} < 0`$ for all $`m \ge 2`$ and all $`0 \le b \le m - 2`$. $`\square`$

---

## 4. Universal Sample Points, Exact 1D Circle Integral & Closed-Form Proof of Regime 1

### 4.1 Reduction to Strictly Interior Sample Points

> **Theorem 4.1 (Universal Sample Points & Root-Interleaving Reduction).**\
> Fix even $`n = 2m \ge 6`$ and $`2 \le c \le \lfloor (n - 3)/3 \rfloor`$ (noting that $`n - 3c \in \{0, 1, 2\}`$ contains only $`a = 0`$ and $`b = 0`$ boundary coefficients, already proved in Theorem 3.4). Set $`D_c := \lfloor (n - 3c)/2 \rfloor`$ and define the strictly interior sample index set
>
> ```math
> \mathcal{J}_{n, c} := \bigl\{\, c + 1,\; c + 2,\; \dots,\; m - \lceil c/2 \rceil - \mathbf{1}_{c\text{ even}} \,\bigr\}.
> ```
>
> For each $`j \in \mathcal{J}_{n, c}`$, define
>
> ```math
> \theta_c := \frac{c\pi}{n}, \quad \psi_j := \frac{j\pi}{n}, \quad \alpha_1 := \frac{(j + c)\pi}{n}, \quad r_1 := \sin\alpha_1, \quad r_2 := \sin\psi_j, \quad r_3 := \sin\theta_c,
> ```
>
> ```math
> s_j := \frac{r_2}{r_1} \in (0, 1), \quad R_y := s_j^n, \quad R_z := \left(\frac{r_3}{r_1}\right)^n, \quad t_j := (-1)^c R_y, \quad u_j := \frac{t_j}{(1 + t_j)^2}.
> ```
>
> **If $`(-1)^j Q_c^{(2m)}(1, u_j) > 0`$ for every $`j \in \mathcal{J}_{n, c}`$, then $`Q_c^{(2m)}(1, u)`$ has $`D_c`$ simple real roots — all in $`(0, +\infty)`$ (with at least $`D_c - 1`$ in $`(0, 1/4)`$) when $`c`$ is even, and all in $`(-\infty, 0)`$ when $`c`$ is odd — and hence every coefficient $`c_{n-3c-2b, b, c}^{(2m)}`$ ($`0 \le b \le D_c`$) is nonzero with exact sign $`(-1)^{b(c+1)+c}`$.**

*Proof.* For $`j \in \mathcal{J}_{n,c}`$ we have $`0 < j < \min(j + c, n - j - c) \le n/2`$, so $`s_j \in (0, 1)`$, and $`\frac{d}{dx}\frac{\sin x}{\sin(x + \theta_c)} = \frac{\sin\theta_c}{\sin^2(x + \theta_c)} > 0`$ shows $`s_j`$ is strictly increasing in $`j`$.
- **Even $`c = 2q`$:** Here $`D_c = m - 3q`$ and $`|\mathcal{J}_{n, c}| = (m - q - 1) - 2q = D_c - 1`$. As $`j`$ increases, $`t_j = s_j^n \in (0, 1)`$ increases strictly, so $`0 < u_{c+1} < u_{c+2} < \dots < u_{m-q-1} < \frac{1}{4}`$. Combining the $`b = 0`$ boundary $`Q_c^{(2m)}(1, 0) = c_{n-3c, 0, c}^{(2m)} > 0`$ (sign $`(-1)^c = +1`$, Theorem 3.4), the $`D_c - 1`$ strictly alternating signs $`(-1)^j Q_c^{(2m)}(1, u_j) > 0`$, and the $`a = 0`$ leading-term limit $`\lim_{u \to +\infty}\mathop{\mathrm{sign}}(Q_c^{(2m)}(1, u)) = \mathop{\mathrm{sign}}(c_{0, m-3q, 2q}^{(2m)}) = (-1)^{m-q}`$ (opposite to $`(-1)^{m-q-1}`$, Theorem 3.4) produces $`D_c`$ sign changes on $`(0, +\infty)`$ — hence $`D_c`$ simple positive real roots (with $`D_c - 1`$ in $`(0, 1/4)`$).
- **Odd $`c = 2q + 1`$:** Here $`D_c = m - 3q - 2`$ and $`|\mathcal{J}_{n, c}| = (m - q - 1) - (2q + 1) = D_c`$. As $`j`$ increases, $`t_j = -s_j^n \in (-1, 0)`$ decreases strictly, and $`\frac{d}{dt}\frac{t}{(1 + t)^2} = \frac{1 - t}{(1 + t)^3} > 0`$ on $`(-1, 0)`$, so $`-\infty < u_{m-q-1} < \dots < u_{c+1} < 0`$. Combining these $`D_c`$ strictly alternating evaluations with the $`b = 0`$ boundary $`Q_c^{(2m)}(1, 0) < 0`$ (sign $`(-1)^c = -1`$, Theorem 3.4) produces $`D_c`$ sign changes strictly inside $`(u_{m-q-1}, 0) \subset (-\infty, 0)`$, hence $`D_c`$ simple negative real roots.

In both parities, Vieta's formulas and the sign of $`Q_c^{(2m)}(1, 0)`$ force $`\mathop{\mathrm{sign}}(c_{n-3c-2b, b, c}^{(2m)}) = (-1)^{b(c+1)+c}`$ for all $`0 \le b \le D_c`$. $`\square`$

### 4.2 Exact 1D Circle Integral & 4-Factor Decomposition

> **Theorem 4.2 (Exact 1D Circle Integral).**\
> Fix even $`n = 2m \ge 6`$, $`2 \le c \le \lfloor (n - 3)/3 \rfloor`$, and $`j \in \mathcal{J}_{n, c}`$. For $`|w| = \lambda > 0`$, consider the cubic equation
>
> ```math
> T(T - 1)(T - t) \;=\; t R_z w \qquad \bigl(t := t_j = (-1)^c R_y\bigr).
> ```
>
> Suppose Rouché's theorem isolates unique simple roots $`x(w) = 1 + \delta_x(w)`$ and $`y(w) = t(1 + \tilde{\delta}_y(w))`$ holomorphic on a neighborhood of $`|w| \le \lambda`$ with $`|\delta_x| < 1`$ and $`|\delta_y| < 1`$, where
>
> ```math
> 1 + \delta_y(w) := \frac{y(w)}{t\, x(w)}, \qquad 1 + \delta_z(w) := \frac{z(w)}{x(w) R_z w} = \frac{1}{(1 + \delta_x(w))^3(1 + \delta_y(w))},
> ```
>
> and let $`\varepsilon_s(w) := (1 + \delta_y(w))^{1/n} - 1`$ (principal branch). Let the $`n`$ angles $`\eta_k \in (-\pi, \pi]`$ be $`\frac{2k\pi}{n}`$ (even $`c`$) or $`\frac{(2k+1)\pi}{n}`$ (odd $`c`$), partitioned into **small** ($`|\eta_k| < \theta_c`$, count $`c - 1`$), **boundary** ($`|\eta_k| = \theta_c`$, namely $`\pm\theta_c`$), and **large** ($`|\eta_k| > \theta_c`$, count $`n - c - 1`$). Set $`w_k := (1 - s_j e^{i\eta_k})^n`$, $`a_k^{\mathrm{alg}} := \frac{-s_j e^{i\eta_k}}{1 - s_j e^{i\eta_k}}`$, $`\tilde{w}_k := w_k (1 + a_k^{\mathrm{alg}}\varepsilon_s)^n`$, $`1 + \varepsilon_\pm(w) := (1 + a^{\mathrm{alg}}(\pm\theta_c)\varepsilon_s(w))^n`$, and $`Z := (-1)^j w^{-1}`$. Then
>
> ```math
> (-1)^j (1 + t)^{n - 3c} Q_c^{(2m)}(1, u_j) \;=\; \frac{C_{m,c,j}}{2\pi}\int_{-\pi}^{\pi} \bigl(1 + \Delta_{\text{mult}}(\lambda e^{i\phi})\bigr)\, B(\lambda e^{i\phi})\, d\phi, \qquad C_{m,c,j} := \frac{R_z \prod_{\text{large}} |w_k|}{R_y^c} > 0,
> ```
>
> where $`1 + \Delta_{\text{mult}}(w) := F_1(w)\, F_2(w)\, F_3(w)`$ and
>
> ```math
> F_1(w) := (1 + \delta_x)^{n - 3c}, \qquad F_2(w) := \frac{\prod_{\text{large}}(1 + a_k^{\mathrm{alg}} \varepsilon_s)^n}{(1 + \delta_y)^c}, \qquad F_3(w) := \prod_{\text{small}}\!\left(1 - \frac{\tilde{w}_k}{z/x}\right)\prod_{\text{large}}\!\left(1 - \frac{z/x}{\tilde{w}_k}\right),
> ```
>
> ```math
> B(w) := \frac{(-Z^{-1})\bigl((1 + \delta_z) - Z(1 + \varepsilon_+)\bigr)\bigl((1 + \delta_z) - Z(1 + \varepsilon_-)\bigr)}{1 + \delta_z}
> ```
>
> ```math
> = (2 - Z - Z^{-1}) - Z^{-1}\delta_z + (\varepsilon_+ + \varepsilon_-) - Z\left((1 + \varepsilon_+)(1 + \varepsilon_-)(1 + \delta_x)^3(1 + \delta_y) - 1\right).
> ```

*Proof.* On the circle $`e_1 = 1 + t`$, $`e_2 = t`$, $`e_3 = t R_z w`$ ($`|w| = \lambda`$), Cauchy's integral formula gives

```math
(1 + t)^{n - 3c} Q_c^{(2m)}(1, u_j) = Q_c^{(2m)}(1 + t, t) = \frac{1}{2\pi}\int_{-\pi}^{\pi} \frac{p_n(x(\lambda e^{i\phi}), y(\lambda e^{i\phi}), z(\lambda e^{i\phi}))}{(t R_z \lambda e^{i\phi})^c}\, d\phi.
```

Since $`y/x = (-1)^c s_j^n(1 + \varepsilon_s)^n`$, choosing $`\alpha = x^{1/n}`$ and $`\beta = \alpha s_j(1 + \varepsilon_s) e^{i\pi c/n}`$ gives

```math
\frac{p_n(x, y, z)}{(xyz)^c} = x^{n - 3c}\frac{\prod_{k=0}^{n-1}\bigl((z/x) - \tilde{w}_k\bigr)}{(y/x)^c (z/x)^c}.
```

Each $`\tilde w_k`$ is nonzero. Otherwise $`s_j e^{i\eta_k}(1+\varepsilon_s)=1`$ and raising to the $`n`$th power would give $`y/x=1`$, contradicting the isolation of distinct roots. Factor $`z/x`$ from the $`c - 1`$ small roots, $`-\tilde{w}_k = (-w_k)(1 + a_k^{\mathrm{alg}}\varepsilon_s)^n`$ from the $`n - c - 1`$ large roots, and pair the single remaining denominator $`z/x = R_z w(1 + \delta_z)`$ with the two boundary roots. Because $`1 - s_j e^{\pm i\theta_c} = \frac{r_3}{r_1} e^{\mp i\psi_j}`$ (Law of Sines on the triangle with angles $`\theta_c, \psi_j, \pi - \alpha_1`$), we have $`w_{\pm\theta_c} = (-1)^j R_z`$, $`\tilde{w}_{\pm\theta_c} = (-1)^j R_z (1 + \varepsilon_\pm)`$, and $`\frac{((z/x) - \tilde{w}_+)((z/x) - \tilde{w}_-)}{z/x} = R_z (-1)^{j+1} B(w)`$. Finally, $`\frac{\prod_{\text{large}}(-w_k)}{t^c} = -\frac{\prod_{\text{large}}|w_k|}{R_y^c}`$ for **both** parities of $`c`$: pair the large angles $`\eta`$ and $`-\eta`$ modulo $`2\pi`$. The two values of $`w_k`$ are conjugates, even when real, so each pair contributes $`|w_k|^2>0`$. For even $`c`$ the sole unpaired large angle $`\pi`$ contributes $`-w_\pi=-(1+s_j)^n<0`$ and $`t^c=R_y^c>0`$. For odd $`c`$ all large angles are paired and $`t^c=-R_y^c<0`$. Multiplying $`(-1)^{j+1}`$ by $`-1`$ gives $`(-1)^j`$, and substituting $`(1 + \delta_z)^{-1} = (1 + \delta_x)^3 (1 + \delta_y)`$ yields the expanded form of $`B(w)`$. $`\square`$

*(Cross-checked to $`< 10^{-50}`$ relative error in 80-digit `mpmath` against exact integer coefficients in [`algebra/verify_exact_identities_mp.py`](algebra/verify_exact_identities_mp.py).)*

### 4.3 Elementary Lemmas & Closed-Form Proof of Regime 1 ($`\kappa \ge 2.5`$, All Even $`n \ge 84`$)

Define the separation parameter $`\kappa(n, c, j) := 2\pi \frac{r_1 r_2}{r_3} = 2\pi \frac{\sin\psi_j \sin\alpha_1}{\sin\theta_c}`$, together with $`a_1 := \min(j + c,\, n - j - c)`$, $`p := n - 2j - c`$, $`q_{\mathrm{gap}} := j - c`$, $`d_{\mathrm{deg}} := n - 3c`$.

> **Lemma 4.1 (Jensen Midpoint Root-Separation Bounds).**\
> For every strictly interior $`(n, c, j)`$ ($`2 \le c \le \lfloor (n-3)/3 \rfloor`$, $`j \in \mathcal{J}_{n, c}`$):
> 1. $`0 < c < j < a_1 \le n/2`$, $`p \ge 1 + \mathbf{1}_{c\text{ even}}`$, $`q_{\mathrm{gap}} \ge 1`$, $`a_1 - j = \min(c, p) \ge 1 + \mathbf{1}_{c\text{ even}}`$, $`a_1 - c = q_{\mathrm{gap}} + \min(c, p) \ge 2 + \mathbf{1}_{c\text{ even}}`$, and $`d_{\mathrm{deg}} = p + 2q_{\mathrm{gap}} \ge 3`$.
> 2. By convexity of $`\cot x`$ on $`(0, \pi/2)`$, for any $`0 < u < v \le \pi/2`$,
>
> ```math
> \left(\frac{\sin u}{\sin v}\right)^n = \exp\!\left(-n\int_u^v \cot x\,dx\right) \;\le\; \exp\!\left(-n(v - u)\cot\!\left(\frac{u + v}{2}\right)\right).
> ```
>
> 3. Because $`3(c + j) = 2(2j + c) - (j - c) \le 2(n - 1) - q_{\mathrm{gap}} < 2n`$, we have $`\frac{c + j}{2n}\pi < \frac{\pi}{3}`$, hence
>
> ```math
> \frac{R_z}{R_y} = \left(\frac{\sin(c\pi/n)}{\sin(j\pi/n)}\right)^n \;<\; \exp\!\left(-\frac{(j - c)\pi}{\sqrt{3}}\right) \qquad \text{universally.}
> ```
>
> 4. For $`R_z`$, let $`h=2`$ for odd $`c`$ and $`h=3`$ for even $`c`$. Since $`c+h\le a_1\le n/2`$, replacing $`\sin(\pi a_1/n)`$ by $`\sin(\pi(c+h)/n)`$ in the denominator can only increase the ratio. Apply the midpoint estimate to this shorter interval. For odd $`c`$ we have $`3c\le n-3`$, so $`(c+h/2)/n\le 1/3`$. For even $`c`$ we have $`3c\le n-4`$, so $`(c+h/2)/n\le 1/3+1/(6n)\le1/3+1/504`$ for $`n\ge84`$. Thus for odd $`c`$, $`R_z \le e^{-2\pi/\sqrt{3}} < 0.02660`$; for even $`c`$ and $`n \ge 84`$, $`3c \le n - 4`$ gives $`R_z \le \exp\bigl(-3\pi\cot((\frac{1}{3} + \frac{1}{504})\pi)\bigr) < 0.004691`$.
> 5. $`\frac{j + a_1}{2} \le \frac{n - c}{2}`$ and $`\sin\alpha_1 - \sin\psi_j = 2\sin\bigl(\frac{c\pi}{2n}\bigr)\sin\bigl(\frac{p\pi}{2n}\bigr)`$. $`\square`$

> **Lemma 4.2 (Rouché Isolation & Holomorphic Bounds).**\
> If $`\rho_x \in (0, \min(\frac{1}{2}, \frac{1}{2}|1 - t|))`$ and $`u_y \in (0, \frac{1}{2})`$ with $`u_y R_y < \frac{1}{2}|1 - t|`$ and $`u_y+2\rho_x<1`$ satisfy $`\rho_x(1 - \rho_x)(|1 - t| - \rho_x) > R_y R_z \lambda`$ and $`u_y(1 - u_y)(|1 - t| - u_y R_y) > \frac{R_z}{R_y}\lambda`$, then on $`|w| \le \lambda`$ the cubic $`T(T - 1)(T - t) = t R_z w`$ has unique simple holomorphic roots $`x(w) = 1 + \delta_x(w)`$ in $`|T - 1| \le \rho_x`$ and $`y(w) = t(1 + \tilde{\delta}_y(w))`$ in $`|T - t| \le u_y R_y`$, satisfying
>
> ```math
> |\delta_x| \le \rho_x, \qquad |\delta_y| \le \bar{\delta}_y := \frac{u_y + \rho_x}{1 - \rho_x}, \qquad |\delta_z| \le \bar{\delta}_z := \frac{1}{(1 - \rho_x)^3(1 - \bar{\delta}_y)} - 1, \qquad |\varepsilon_s| \le \frac{L_{\text{dy}}}{n},
> ```
>
> where $`L_{\text{dy}} := -\log(1 - \bar{\delta}_y)`$ (since $`|\binom{1/n}{k}| = (-1)^{k-1}\binom{1/n}{k}`$ and $`1 - e^{-u} \le u`$). $`\square`$

> **Lemma 4.3 (Monotone Riemann Sandwich & Zero-Endpoint $`|a_k^{\mathrm{alg}}|`$ Bounds).**\
> Let $`g(\eta) := \mathop{\mathrm{Re}}\bigl(\frac{-s_j e^{i\eta}}{1 - s_j e^{i\eta}}\bigr) = \frac{s_j^2 - s_j\cos\eta}{1 + s_j^2 - 2s_j\cos\eta}`$ and $`L_{\text{sum}} := \sum_{\text{large}} a_k^{\mathrm{alg}} = \sum_{\text{large}} g(\eta_k) \in \mathbb{R}`$. Then $`g'(\eta) = \frac{s_j(1 - s_j^2)\sin\eta}{(1 + s_j^2 - 2s_j\cos\eta)^2} > 0`$ on $`(0, \pi)`$, $`g(\pi) = \frac{s_j}{1 + s_j} \in (0, \frac{1}{2})`$, $`g(\theta_c) = -\frac{r_2\cos\alpha_1}{r_3}`$, and $`\frac{n}{\pi}\int_{\theta_c}^\pi g(\eta)\,d\eta = \frac{n}{\pi}(\arg(1 + s_j) - \arg(1 - s_j e^{i\theta_c})) = j`$. By uniform-spacing monotonicity (both parities of $`c`$),
>
> ```math
> j - g(\pi) \;\le\; L_{\text{sum}} \;\le\; j + g(\pi) - 2 g(\theta_c).
> ```
>
> Moreover, $`|a_k^{\mathrm{alg}}| \le \min\bigl(\frac{r_2}{r_3},\; \frac{1}{2\sin(|\eta_k|/2)}\bigr)`$ for every large root, and right-Riemann comparison with zero endpoint correction gives
>
> ```math
> \frac{1}{n}\sum_{\text{large}} |a_k^{\mathrm{alg}}| \;\le\; \frac{1}{\pi}\log\cot\!\left(\frac{\theta_c}{4}\right), \qquad \frac{1}{n}\sum_{\text{large}} |a_k^{\mathrm{alg}}|^2 \;\le\; \frac{1}{2\pi}\cot\!\left(\frac{\theta_c}{2}\right). \qquad \square
> ```

> **Lemma 4.4 (Off-Boundary Factor Bounds on $`|w| = 1`$).**\
> For every $`\eta_k \ne \pm\theta_c`$, $`\left(\frac{|w_k|}{R_z}\right)^{2/n} = 1 + \frac{2\kappa}{\pi\sin\theta_c}\sin\bigl(\frac{|\eta_k|+\theta_c}{2}\bigr)\sin\bigl(\frac{|\eta_k|-\theta_c}{2}\bigr)`$. Assume $`n\ge N_0=84`$, $`0<\kappa_{\min}\le\kappa`$, $`\theta_c\le\theta_{\max}\le\pi/3`$, $`(r_2/r_3)L_{\text{dy}}\le\eta_{\text{pert}}<N_0`$ and $`1/N_0+\log(1/2+\eta_{\text{pert}}/N_0)<0`$. The last inequality makes $`n(1/2+\eta_{\text{pert}}/n)^n`$ decreasing for $`n\ge N_0`$. Put $`c_J=4\kappa_{\min}/\pi`$.
> 1. **Large roots** ($`|\eta_k| = \theta_c + \frac{2r\pi}{n}`$, $`r \ge 1`$): $`\sin\bigl(\frac{|\eta_k|+\theta_c}{2}\bigr) \ge \sin\theta_c`$ and monotonicity of $`(1 + A/n)^{-n/2}`$ in $`n \ge N_0`$ yield $`\sum_{\text{large}} \bigl|\frac{z/x}{\tilde{w}_k}\bigr| \le S_{\text{lg}}^\sim := S_{\text{lg}}(1 + \bar{\delta}_z)(1 - \frac{\eta_{\text{pert}}}{N_0})^{-N_0}`$, where
>
> ```math
> S_{\text{lg}} := 2\sum_{r=1}^{2}\!\left(1 + \frac{2\kappa_{\min} r(1 - \frac{r^2\pi^2}{6 N_0^2})}{N_0}\right)^{-N_0/2} + 2\sum_{r=3}^{20}\!\left(1 + \frac{c_J r}{N_0}\right)^{-N_0/2} + \frac{2 N_0}{c_J(N_0/2 - 1)}\!\left(1 + \frac{20 c_J}{N_0}\right)^{-(N_0/2 - 1)}.
> ```
>
> 2. **Small roots** ($`|\eta_k| = \theta_c - \frac{2r\pi}{n}`$, $`1 \le r \le \lfloor c/2 \rfloor`$): for $`\theta_c \le \theta_{\max}`$ and $`\lambda_s := \mathop{\mathrm{sinc}}(\theta_{\max}/2)\kappa_{\min}`$, $`|w_k|/R_z \le \exp(-\lambda_s r(1 - r/c))`$, giving a closed-form upper bound $`S_{\text{sm}}`$ (explicitly maximized over $`c \in \{2,3,4,5\}`$ and $`c \ge 6`$ via $`r(1-r/c) \ge r/2`$ for $`r \ge 3`$). Splitting $`\rho_k = |w_k/R_z|^{1/n}`$ at $`1/2`$ yields
>
> ```math
> \sum_{\text{small}}\left|\frac{\tilde{w}_k}{z/x}\right| \;\le\; S_{\text{sm}}^\sim := \left(S_{\text{sm}}\, e^{2\eta_{\text{pert}}} + \frac{N_0}{3}\left(\frac{1}{2} + \frac{\eta_{\text{pert}}}{N_0}\right)^{N_0}\right)(1 + \rho_x)^3(1 + \bar{\delta}_y). \qquad \square
> ```

> **Lemma 4.5 (Exact Cauchy Integral of $`B(w)`$ & Master Lower Bound).**\
> Under Lemma 4.4 and the conditions of Lemma 4.2 on $`|w| \le 1`$, differentiating $`T(T-1)(T-t) = t R_z w`$ at $`w = 0`$ gives $`\delta'_y(0) = -\frac{(1+t^2)R_z}{t(1-t)}`$, $`\delta'_z(0) = \frac{(1-2t^2)R_z}{t(1-t)}`$, and $`\varepsilon'_+(0) + \varepsilon'_-(0) = 2 g(\theta_c)\delta'_y(0)`$. Cauchy's integral formula on Theorem 4.2's expanded $`B(w)`$ gives identically
>
> ```math
> B_{\text{avg}} := \frac{1}{2\pi}\int_{-\pi}^{\pi} B(e^{i\phi})\,d\phi \;=\; 2 - (-1)^j\bigl(2 g(\theta_c)\,\delta'_y(0) - \delta'_z(0)\bigr) \;\in\; \mathbb{R},
> ```
>
> together with $`\frac{1}{2\pi}\int_{-\pi}^\pi |B(e^{i\phi})|\,d\phi \le 2 + R_{\text{bdy}}`$, where $`R_{\text{bdy}} := \bar{\delta}_z + 2\varepsilon_{\text{bdy}} + ((1 + \varepsilon_{\text{bdy}})^2(1 + \rho_x)^3(1 + \bar{\delta}_y) - 1)`$ ($`\varepsilon_{\text{bdy}} := e^{\eta_{\text{pert}}} - 1`$). Setting $`t_1 \ge d_{\mathrm{deg}}\log(1 + \rho_x)`$,
>
> ```math
> t_2 := |L_{\text{sum}} - c|\, L_{\text{dy}} + \frac{(\frac{1}{n}\sum_{\text{large}}|a_k^{\mathrm{alg}}|)\, L_{\text{dy}}^2}{2(1 - L_{\text{dy}}/n)} + \frac{(\frac{1}{n}\sum_{\text{large}}|a_k^{\mathrm{alg}}|^2)\, L_{\text{dy}}^2}{2(1 - \eta_{\text{pert}}/n)},
> ```
>
> and $`M_1 := \exp(t_1 + t_2 + S_{\text{sm}}^\sim + S_{\text{lg}}^\sim) - 1`$, we obtain $`|\Delta_{\text{mult}}(e^{i\phi})| \le M_1`$ and the **Master Lower Bound**:
>
> ```math
> \frac{1}{2\pi}\int_{-\pi}^{\pi}\mathop{\mathrm{Re}}\bigl((1 + \Delta_{\text{mult}}(e^{i\phi}))\, B(e^{i\phi})\bigr)\,d\phi \;\ge\; B_{\text{avg}} - M_1\,(2 + R_{\text{bdy}}). \qquad \square
> ```

To bound $`F_2`$ put $`L=\log(1+\delta_y)`$ and $`\epsilon=\exp(L/n)-1`$. We have $`|\epsilon|\le L_{\text{dy}}/n<1`$ since $`r_2/r_3>1`$. Taking the logarithms that vanish at the origin and writing $`a_k=a_k^{\mathrm{alg}}`$, we get

```math
\log F_2=(L_{\text{sum}}-c)L+\sum_{\text{large}}a_k(n\epsilon-L)+n\sum_{\text{large}}(\log(1+a_k\epsilon)-a_k\epsilon).
```

Use $`|\log(1+z)-z|\le |z|^2/(2(1-|z|))`$ at $`z=\epsilon`$ and $`z=a_k\epsilon`$, with $`|a_k\epsilon|\le\eta_{\text{pert}}/n`$, to obtain $`|\log F_2|\le t_2`$.

In $`F_1F_3\exp(\log F_2)-1`$ the product of constant terms cancels. Taking absolute values of the remaining terms gives $`(1+\rho_x)^{n-3c}\exp(t_2+S_{\mathrm{sm}}^\sim+S_{\mathrm{lg}}^\sim)-1\le M_1`$ as an upper bound. In the average of $`B`$ only $`2`$ and the term with $`-Z`$ contribute. The derivative of $`(1+\varepsilon_+)(1+\varepsilon_-)/(1+\delta_z)`$ at zero is $`2g(\theta_c)\delta_y^\prime(0)-\delta_z^\prime(0)`$, giving the asserted formula.

> **Theorem 4.6 (Complete Closed-Form Certification of Regime 1: $`\kappa \ge 2.5`$, All Even $`n \ge 84`$).**\
> For every even $`n = 2m \ge 84`$ and every strictly interior $`(c, j)`$ ($`2 \le c \le \lfloor(n-3)/3\rfloor`$, $`j \in \mathcal{J}_{n,c}`$) with $`\kappa(n, c, j) \ge 2.5`$, we have $`B_{\text{avg}} - M_1(2 + R_{\text{bdy}}) > 0`$, and hence $`(-1)^j Q_c^{(2m)}(1, u_j) > 0`$.

*Proof.* Partition Regime 1 into 6 mutually exhaustive closed-form subcases and apply Lemmas 4.1–4.5 (all elementary inequalities verified with zero search in [`algebra/verify_regime1_complete.py`](algebra/verify_regime1_complete.py) with the original checks reported in `#59` and `#61`):

For Cases 1A, 1B-IIa and 1B-IIb let $`a`$ denote the upper bound on $`c/n`$. Since $`c+1\le j\le n/2`$, replacing $`j`$ by $`c+1`$ can only increase the sine ratio. Apply the midpoint bound of Lemma 4.1 to the resulting interval of length $`\pi/n`$. Since $`n\ge84`$ and cotangent decreases on this interval,
```math
\frac{R_z}{R_y}\le\exp\!\left(-\pi\cot\!\left(\pi a+\frac{\pi}{2n}\right)\right)
\le\exp\!\left(-\pi\cot\!\left(\pi a+\frac{\pi}{168}\right)\right).
```
The last expression is below $`0.00277`$ for $`a=0.15`$, below $`0.04850`$ for $`a=0.25`$ and below $`0.1288`$ for $`a=0.31`$. The interval calculation uses the exponential expressions at $`n=84`$ directly throughout the perturbation and boundary estimates. The displayed intermediate values are rounded for readability. The margin lower bounds are rounded down.

Here is how the fixed radii in the computation give bounds that still depend on $`n`$. For a given case let $`\rho_*,u_*`$ satisfy the two strict inequalities of Lemma 4.2 at $`\lambda=1`$, with the lower bounds $`|1-t|\ge h`$ and $`|1-t|-R_yu\ge h-Ru`$ for $`0\le u\le u_*`$. Use the smaller radii

```math
\rho=\frac{R_yR_z}{(1-\rho_*)(h-\rho_*)},\qquad u=\frac{R_z/R_y}{(1-u_*)(h-Ru_*)}.
```

The two other factors in each inequality increase when we shrink the radii, so the inequalities remain strict. Write $`b_*=(u_*+\rho_*)/(1-\rho_*)`$. We can take $`t_1=(n-3c)\rho`$ and bound $`L_{\text{dy}}`$ by $`[-\log(1-b_*)/b_*](u+\rho)/(1-\rho_*)`$, by monotonicity of $`-\log(1-b)/b`$.

In Case 1A, if $`c`$ is even then $`p=n-2j-c\ge2`$. The sine difference in Lemma 4.1 gives $`\sin\alpha_1-\sin\psi_j\ge 2cp/n^2\ge8/n^2`$, whence $`1-R_y\ge 8/(n+8)>4/n`$. For odd $`c`$, $`t`$ is negative. Also $`j+c\le2j`$ and $`c\ge2`$ imply $`\kappa\le 2\pi^2j^2/(n\,\mathrm{sinc}(0.15\pi))`$. Thus $`c_j=\sqrt{\mathrm{sinc}(0.15\pi)\kappa_0/(2\pi^2)}`$ works in $`j\ge c_j\sqrt n`$. When $`j-c\ge2`$ and $`j/n\le 1/4`$, the midpoint of $`\theta_c`$ and $`\psi_j`$ is at most $`0.20\pi`$. This bounds $`R_z/R_y`$ by $`\exp(-\pi(j-c)\cot(0.20\pi))`$. For $`j/n>1/4`$ use $`(\sin(0.15\pi)/\sin(\pi/4))^n`$ instead.

Write $`T=R_z/R_y`$. For the part of Case 1A with $`R_y>1/2`$ the program checks $`n^2T<10^{-22}`$. In the two inequalities for the radii use $`10^{-20}/n`$ for each radius and $`|1-t|>4/n`$. Both left sides exceed $`3\cdot10^{-20}/n^2`$ and both right sides are at most $`T`$. Thus $`\bar\delta_y`$ and $`L_{\mathrm{dy}}`$ are below $`3\cdot 10^{-20}/n`$, and $`\bar\delta_z<6\cdot10^{-20}/n`$. With $`r_2/r_3\le n/4`$ and $`|L_{\mathrm{sum}}-c|\le n`$, the formulas above give $`\eta_{\mathrm{pert}}<10^{-20}`$, $`t_1\le10^{-20}`$ and $`t_2<4\cdot10^{-20}`$. The average differs from two by at most $`(n+1)nT/4<10^{-22}`$. The same Case 1A bounds therefore suffice.

In Case 1B-I the midpoint for $`j`$ and $`a_1`$ is $`(n-\max(c,p))/2`$. Hence $`R_y\le \exp(-\pi\min(c,p)\tan(\pi\max(c,p)/(2n)))\le\exp(-0.075\pi^2 p)`$. Together with $`T\le\exp(-\pi q_{\mathrm{gap}}/\sqrt3)`$ this gives $`R_yR_z\le\exp(-\pi(p+2q_{\mathrm{gap}})/(2\sqrt3))`$. Set $`E=\exp(-2\pi\tan(0.075\pi))`$. Even $`c`$ gives $`R_y\le E`$ and either parity gives $`R_y^2\le E`$, so the numerator $`R_yR_z`$ in the radius estimate is at most $`ET`$. For odd $`c`$ we have $`t=-R_y`$ and $`|1-t|-uR_y\ge1`$. In the estimate for the average, both $`(1+t^2)/|1-t|`$ and $`|1-2t^2|/|1-t|`$ are then at most one. This justifies using $`(1+E^2)/(1-E)`$ and $`1/(1-E)`$ as common upper bounds for the two ratios.

1. **Case 1A ($`2 \le c \le 0.15n`$, $`\kappa \ge \kappa_0`$):** If $`R_y > 1/2`$, then $`\cot\psi_j < \frac{2^{1/84}-1}{\sin(2\pi/84)} + \tan(0.075\pi) < 0.3510 \implies \frac{R_z}{R_y} < 0.48114^n \le 2.046\times 10^{-27}`$ while $`|1 - t| > 4/n`$ for both parities of $`c`$, so Rouché holds with $`\rho_x = u_y = 10^{-20}/n`$ and all perturbations are $`< 10^{-19}`$. If $`R_y \le 1/2`$, then $`|1 - t| \ge 1/2`$, $`\frac{R_z}{R_y} \le 0.00277`$, and splitting $`\sin\alpha_1 \ge 0.70`$ vs $`< 0.70`$ (where $`\kappa \ge \kappa_0`$ forces $`j \ge c_j\sqrt{n}`$) together with $`q_{\mathrm{gap}} = 1`$ vs $`q_{\mathrm{gap}} \ge 2`$ yields Margin **`+0.8540`** at $`\kappa_0 = 3.0`$ and **`+0.07479`** at $`\kappa_0 = 2.5`$ ($`S_{\text{off}}^\sim = 0.6306`$, $`M_1 = 0.9329`$).
2. **Case 1B-I ($`c > 0.15n`$, $`j \ge c + 2`$):** $`\kappa \ge 2\pi\sin(0.30\pi) > 5.0832`$, $`\frac{R_z}{R_y} \le e^{-2\pi/\sqrt{3}} < 0.02660`$, $`R_y^2 \le 0.22126`$ (both parities), $`R_y R_z \le e^{-\frac{\pi}{2\sqrt{3}} d_{\mathrm{deg}}}`$, yielding Margin **`+0.84345`**.
3. **Case 1B-IIa ($`0.15n < c \le 0.25n`$, $`j = c + 1`$):** $`\kappa \ge 5.0832`$, $`\frac{R_z}{R_y} \le 0.04850`$, $`R_y < 7.5\times 10^{-5}`$, $`\frac{r_2}{r_3} \le 1.073`$, yielding Margin **`+1.3934`**.
4. **Case 1B-IIb ($`0.25n < c \le 0.31n`$, $`j = c + 1`$):** $`\alpha_1 \in (\frac{\pi}{2}, \frac{2\pi}{3}) \implies \kappa > \pi\sqrt{3} > 5.44139`$ and $`\cos\alpha_1 < 0 \implies g(\theta_c) > 0 \implies L_{\text{sum}} - c < 1.5`$; $`\frac{R_z}{R_y} \le 0.1288`$, $`R_y \le 0.00642`$, yielding Margin **`+0.63585`**.
5. **Case 1B-III even ($`0.31n < c \le \frac{n-3}{3}`$, $`j = c + 1`$, even $`c`$):** $`\kappa > \pi\sqrt{3}`$, $`L_{\text{sum}} - c \le 1.5 + 2\cos(0.62\pi) < 0.7638`$, $`d_{\mathrm{deg}} \ge 4 \implies R_y \le 0.03591`$, $`R_z < 0.004691`$, $`d_{\mathrm{deg}} R_y R_z < 0.00098`$, yielding Margin **`+0.50169`**.
6. **Case 1B-III odd ($`0.31n < c \le \frac{n-3}{3}`$, $`j = c + 1`$, odd $`c`$):** Same $`\kappa`$ and $`L_{\text{sum}} - c \le 0.7638`$, $`t = -R_y < 0 \implies |1 - t| \ge 1`$ and $`\frac{1 + t^2}{1 - t}, \frac{|1 - 2t^2|}{1 - t} \le 1`$; $`d_{\mathrm{deg}} \ge 3 \implies R_y \le 0.18950`$, $`R_z \le 0.02660`$, $`d_{\mathrm{deg}} R_y R_z < 0.02042`$, yielding Margin **`+0.4699`**.

The table shows rounded intermediate values. The program uses the interval endpoints before rounding. The global margins exceed $`0.4699`$ and $`0.07479`$, respectively, for the two cutoffs $`3`$ and $`2.5`$.

| Subcase ($`n\ge84`$, both cutoffs unless specified) | $`S_{\text{off}}^\sim`$ | $`t_1`$ | $`t_2`$ | $`M_1`$ | $`R_{\text{bdy}}`$ | $`B_{\min}`$ | **Closed-Form Margin** |
|---|---:|---:|---:|---:|---:|---:|---:|
| **1A** ($`c \le 0.15n`$, $`\kappa \ge 3.0`$) | 0.4125 | 0.0011 | 0.0255 | 0.5513 | 0.0416 | 1.9796 | **`+0.8540`** |
| **1A** ($`c \le 0.15n`$, $`\kappa \ge 2.5`$) | 0.6306 | 0.0029 | 0.0255 | 0.9329 | 0.0418 | 1.9796 | **`+0.07479`** |
| **1B-I** ($`c > 0.15n`$, $`j \ge c+2`$) | 0.0523 | 0.0545 | 0.2292 | 0.3993 | 0.5785 | 1.8732 | **`+0.84345`** |
| **1B-IIa** ($`0.15n < c \le 0.25n`$, $`j=c+1`$) | 0.0454 | 0.0000 | 0.1467 | 0.2118 | 0.3460 | 1.8903 | **`+1.3934`** |
| **1B-IIb** ($`0.25n < c \le 0.31n`$, $`j=c+1`$) | 0.0410 | 0.0001 | 0.2617 | 0.3537 | 1.1844 | 1.7623 | **`+0.63585`** |
| **1B-III even** ($`c > 0.31n`$, $`j=c+1`$, even) | 0.0495 | 0.0010 | 0.2107 | 0.2984 | 1.8726 | 1.6574 | **`+0.50169`** |
| **1B-III odd** ($`c > 0.31n`$, $`j=c+1`$, odd) | 0.0492 | 0.0206 | 0.2023 | 0.3126 | 1.8382 | 1.6699 | **`+0.4699`** |

*(The diagnostic checked the applicable intermediate bounds at all $`13{,}006`$ strictly interior points with $`\kappa\ge 2.5`$ for $`n \in \{84, 86, 88, 90, 100, 160, 320\}`$ with zero failures.)* $`\square`$

---

## 5. Regime 2 ($`\kappa<2.5`$, even $`n\ge132`$)

Throughout Sections 5 and 6 take the interior sample points of Theorem 4.1. The interval programs evaluate estimates on boxes in `mpmath.iv` at 50 decimal digits. The corresponding analytic bounds are given in [the Regime 2 derivations](REGIME2_DERIVATIONS.md).

Write $`Z=(-1)^j w^{-1}`$. In Theorem 4.2 let $`F_{\rm full}=F_1F_2F_3 B`$ and set

```math
F_{\rm pure}(w)=(2-Z-Z^{-1}) F_3^{\rm pure}(w),\qquad
F_3^{\rm pure}(w)=\prod_{\rm small}(1-u_k Z)\prod_{\rm large}(1-u_k^{-1}Z^{-1}),
\quad u_k=(-1)^j R_z^{-1}(1-s_j e^{i\eta_k})^n .
```

The reciprocal scaled root $`a_k=u_k^{-1}`$ is distinct from $`a_k^{\rm alg}`$ in Theorem 4.2. The variables $`d=\gcd(c,j)`$ and $`q=c/d`$ apply to the reductions below.

### 5.1 Lemma R2.1. Cubic perturbation and decay

**Lemma 5.1.** Put $`T=R_z/R_y,\ Q=T^{131/132}`$ and $`A=0.409284`$. Then $`2\theta_c<\alpha_1<A`$, $`S=\sin A/A\ge0.972314`$, $`\cos(2A)\ge0.683267`$, and

```math
R_z\le2.971\cdot10^{-39},\quad R_y\le5.122\cdot10^{-7},\quad
T\le\min(2.669\cdot10^{-7},e^{-37.8480/\kappa}),\quad
T/\theta_c\le2.026\cdot10^{-4}.
```

On $`|w|\le1`$ the two Rouché disks of Lemma 4.2 may be taken with $`\rho_x=10^{-40}`$ and $`u_y=1.001T`$. Using the sharper disks below, the unit-circle estimates of Lemma 4.5 hold with

```math
t_1\le4.017\cdot10^{-43},\qquad t_2\le1.001\cdot10^{-6},\qquad
\eta_{\rm pert}\le2.999\cdot10^{-7},\qquad
R_{\rm bdy}\le\min(1.734\cdot10^{-6},6.0061Q).
```

Here $`Q\le e^{-37.5613/\kappa}`$. For either type of off-boundary root, the multiplier of its argument in the factor $`1-u_k Z`$ or $`1-u_k^{-1}Z^{-1}`$ differs from one by at most $`2.1005Q`$.

If $`c\kappa^2<42`$, then with $`K=(42/(2\pi^4 S^4))^{1/3}`$ we have

```math
\frac{j+c}{n}\le K n^{-1/3},\qquad \frac{\alpha_1}{2}\le\frac{\pi K}{2}n^{-1/3},\qquad
T\le e^{-3.16793\,n^{1/3}},\qquad nT\le1.305\cdot10^{-5}.
```

*Proof.* Apply the [angle, root and pointwise perturbation estimates](REGIME2_DERIVATIONS.md#11-angles-and-decay) and the directed checks in [the R2.1 and 2A verifier](analyst/certify_R2_1_and_2A_iv.py). $`\square`$

### 5.2 Sub-regime 2A ($`c\kappa^2\ge42`$)

**Theorem 5.2.** On $`|w|=1`$,

```math
\frac{\Re\int_{-\pi}^{\pi} F_{\rm full}(e^{i\phi})\,d\phi}
{\int_{-\pi}^{\pi}(2-2\cos(\phi+j\pi))\,|F_3^{\rm pure}(e^{i\phi})|\,d\phi}\ \ge\ 0.220613 .
```

*Proof.* The [mirror calculation](REGIME2_DERIVATIONS.md#13-mirror-roots-in-2a) pairs each small factor with the conjugate of a large factor, accounting separately for any unpaired factors. It gives $`|\arg F_3^{\rm pure}|\le B_{2A}\le1.332946`$ and $`\cos B_{2A}\ge0.235614`$. The same estimates give

```math
\left|F_1F_2 F_3/F_3^{\rm pure}-1\right|\le\Delta\le8.246\cdot10^{-6},
\quad \frac{\max|F_3^{\rm pure}|}{\min|F_3^{\rm pure}|}\le
e^{21.175/\kappa+1.2549}.
```

The boundary error divided by the denominator costs at most $`b=(R_{\rm bdy}/2)\max|F_3^{\rm pure}|/\min|F_3^{\rm pure}|\le0.014994`$ before the multiplicative perturbation. The [interval calculation](analyst/certify_R2_1_and_2A_iv.py) checks $`\cos B_{2A}-\Delta-(1+\Delta)b\ge0.220613`$ using the unrounded expressions. Theorem 4.2 gives the required sign. $`\square`$

### 5.3 Sub-regime 2C ($`c q\kappa\le0.90`$)

**Theorem 5.3.** For the radius $`\lambda_*`$ and main product below,

```math
\frac{\Re\int_{-\pi}^{\pi}F_{\rm full}(\lambda_*e^{i\phi})\,d\phi}
{\int_{-\pi}^{\pi}|F_{\rm main}(\lambda_*e^{i\phi})|\,d\phi}
\ge\begin{cases}0.4414 & q=1,\\ 0.2663 & q\ge2.\end{cases}
```

*Proof.* Put $`A_0=(\sin\theta_c/(\sin\alpha_1-\sin\psi_j))^n`$. This is the maximum of the continuous root modulus at angle zero. Let $`x_k=|a_k|^q\lambda_*^q`$ and choose $`\lambda_*`$ by $`\sum_k x_k/(1+x_k)=c`$. The [shifted Gaussian comparison](REGIME2_DERIVATIONS.md#21-the-radius) proves existence with $`W_0=(A_0\lambda_*)^q<0.836`$, or $`W_0<0.832`$ for $`q\ge2`$. In particular $`\lambda_*<1`$. In a sector $`(-1)^j w=\lambda_*\exp(i((2\nu+1)\pi+\theta)/q)`$ set

```math
F_{\rm main}(w)=\left|\prod_{\rm small}a_k^{-1}\right|\lambda_*^{-c}e^{-id\theta}
\exp\left(\frac1q\sum_k\mathrm{Log}(1+x_k e^{i\theta})\right).
```

The [sector expansion and error bounds](REGIME2_DERIVATIONS.md#22-the-sector-expansion) give $`F_{\rm full}=F_{\rm main}\exp R`$, with $`|R|\le R_{\rm non}+E_{\rm phase}+E_{\rm cubic}`$. The [interval program](analyst/certify_R2_3_iv.py) checks a main integral ratio of at least $`0.4738`$ for $`H_q=q^{-1}\sum_k x_k/(1+x_k)^2\ge0.544`$, and the following upper bounds.

| Range | $`R_{\rm non}`$ | $`E_{\rm phase}`$ | $`E_{\rm cubic}`$ |
|---|---:|---:|---:|
| $`q=1`$ | $`0`$ | $`0.03182`$ | $`6.90\cdot10^{-48}`$ |
| $`q\ge2`$ | $`0.17443`$ | $`0.01412`$ | $`6.90\cdot10^{-48}`$ |

Subtracting $`\exp(R_{\rm non}+E_{\rm phase}+E_{\rm cubic})-1`$ from the main ratio, with the unrounded interval endpoints, gives the claimed bounds. This proves the sign by Theorem 4.2. $`\square`$

### 5.4 Piece G2. Major arcs with $`D=0`$

**Domain (Box G2):** $`n \ge 132`$, $`\kappa < 2.5`$, $`c\kappa^2 < 42`$, $`d = \gcd(c, j) \ge 2`$, $`q = c/d \ge 1`$, $`p_0 = j/d`$ ($`\gcd(p_0, q) = 1`$), $`X := q^2\kappa \le K_{\text{G2}, q=1} := 2.5`$ (for $`q = 1`$, which allows the full range of $`\kappa`$ subject to the other conditions) and $`X \le K_{\text{G2}} := 2.0`$ (for $`q \ge 2`$), and $`c q \kappa = d X \ge 0.85`$ (so $`T := \frac{1}{2} c q \kappa = \frac{1}{2} d X \ge 0.425`$, strictly overlapping Theorem 5.3 on $`cq\kappa \in [0.85, 0.90]`$).

Index the $`n`$ roots by $`x_k = k + \text{shift} \in (-n/2, n/2]`$ ($`\text{shift} = 0`$ for even $`c`$, $`\frac{1}{2}`$ for odd $`c`$, so $`x_k - c/2 \in \mathbb{Z}`$ for both parities), with $`\eta(x) = \frac{2\pi x}{n}`$ and $`a_k = b(x_k)\, e^{2\pi i p_0(x_k - c/2)/q}`$, where

```math
b(x) := \left(\frac{r_3/r_1}{1 - s_j e^{i\eta(x)}}\right)^n e^{-2\pi i\frac{j}{c}(x - c/2)}(-1)^j = \exp\bigl(\log|b(x)| + i\,\delta\psi(x)\bigr), \qquad b(\pm c/2) = 1.
```

> **Proposition 5.4 (Universal $`D = 0`$ Contour Identity — All Parities of $`(d, q, p_0)`$).**\
> Set $`z_{\text{var}} := Z^{-1} = (-1)^j w`$ along $`|z_{\text{var}}| = \lambda`$, partitioned into $`q`$ equal sectors centered at the roots of $`z_{\text{var}}^q = -\lambda^q`$:
>
> ```math
> z_{\text{var}} = \lambda \exp\!\left(i\,\frac{(2m + 1)\pi + \psi}{q}\right) \qquad (m = 0, 1, \dots, q - 1,\quad \psi \in [-\pi, \pi]).
> ```
>
> Then for **every** even $`n`$, every $`c = d q`$, and every $`j = d p_0`$ with $`\gcd(p_0, q) = 1`$ (all parities of $`d, q, p_0`$):
>
> ```math
> F_{\text{pure}}(w) \;=\; \left(\prod_{\text{small}} |u_k|\right)\,\lambda^{-c}\, e^{-i d\psi}\,\prod_{k=0}^{n-1}\bigl(1 - a_k z_{\text{var}}\bigr).
> ```
>
> Within each sector $`m`$, the $`q`$ residue classes of $`x_k - c/2 \pmod q`$ permute bijectively onto the $`q`$ rays $`\theta_t(\psi) \equiv \frac{(2t+1)\pi + \psi}{q} \pmod{2\pi}`$ ($`t = 0, \dots, q-1`$), satisfying $`\prod_{t=0}^{q-1}(1 - b\lambda e^{i\theta_t(\psi)}) = 1 + (b\lambda)^q e^{i\psi}`$.

*Proof.* Rewriting $`1 - u_k Z = -u_k z_{\text{var}}^{-1}(1 - a_k z_{\text{var}})`$ on all $`c - 1`$ small roots and $`(1 - Z)^2 = z_{\text{var}}^{-2}(1 - z_{\text{var}})^2`$ produces the exact prefactor $`(-1)^c(\prod_{\text{small}} u_k) z_{\text{var}}^{-c}`$. Checking both parities of $`q`$: when $`q`$ is even, $`p_0`$ is odd, $`c`$ is even, $`j \equiv d \pmod 2`$, and the unique unpaired small root $`x = 0`$ has $`u_0 = (-1)^j|u_0| = (-1)^d|u_0|`$, matching $`z_{\text{var}}^{-c} = (-1)^d \lambda^{-c} e^{-i d\psi}`$; when $`q`$ is odd, $`c \equiv d \pmod 2`$, giving $`(-1)^c \prod_{\text{small}} u_k = (-1)^d \prod |u_k|`$ for both parities of $`d`$, again cancelling the $`(-1)^d`$ from $`z_{\text{var}}^{-c}`$. Since $`\gcd(p_0, q) = 1`$, $`p_0(x_k - c/2) \pmod q`$ permutes all $`q`$ residues. $`\square`$

We separate the analytic estimates from the numerical bounds in [the interval verifier](algebra/certify_G2_D0.py).

- **Lemma G2.1 (Modulus, Explicit $`Q_{\min} > 0.20`$ Cutoffs, Global UHP Curvature, and Phase Laws):**\
  With $`Q(x) := \frac{|1 - s_j e^{i\eta(x)}|^2}{(r_3/r_1)^2} - 1`$ and $`v_G(x) := \frac{\kappa}{c}|\frac{c^2}{4} - x^2|`$, 50-digit `iv` certifies $`Q(\rho n) > 0.20`$ at $`\rho = 0.100`$ (all Regime 2: $`Q \ge 0.2644`$, dead tail $`\sum_{Q \ge 0.20}|b|^q \le 132\cdot 1.20^{-66} < 0.000785`$), $`\rho = 0.050`$ (Box G2, $`q = 1`$, $`\kappa < 2.5`$, $`\alpha_1 < 0.065\pi`$: $`Q \ge 0.55479`$, $`c_{\text{in}} \in [0.999035, 1.01458]`$, $`c_{\text{out}} \in [0.903783, 1.000773]`$, $`C_{\psi, q1} \le 0.0473395`$, $`C_{u'', q1} \le 1.04309`$), and $`\rho = 0.060`$ (Box G2, $`q \ge 2`$: $`Q \ge 0.27749`$, $`c_{\text{in}} \in [0.999669, 1.001855]`$, $`c_{\text{out}} \in [0.900742, 1.000265]`$, $`C_{\psi, q2} \le 0.080405`$, $`C_{u'', q2} \le 1.00645`$). Moreover, $`\beta(z) := b'(z)/b(z)`$ obeys the global upper-half-plane bound $`|\beta'(x + i y)| \le C_{u''}\frac{2\kappa}{c}`$ for all $`x \in \mathbb{R}, y \ge 0`$, and $`0 \le -\delta\psi''(x) \le A_{\text{in/out}}\frac{\kappa^2}{c^2} x`$ on $`[0, n/2]`$.

- **Lemma G2.2 (Saddle $`\Lambda_* = \lambda_*^q`$ & Curvature $`H_q^+`$ via 2nd-Order Euler–Maclaurin):**\
  Define $`G_q^+(W) := \prod_{k=0}^{n-1}(1 + |b(x_k)|^q W)`$ and let $`\Lambda_* = \lambda_*^q > 0`$ solve $`M_q^+(\Lambda_*) := \frac{1}{q}\sum_{k=0}^{n-1}\sigma(u_k) = d`$ with curvature $`H_q^+(\Lambda) := \frac{1}{q}\sum_{k=0}^{n-1} h(u_k)`$ ($`u_k := q\log(\lambda|b(x_k)|)`$, $`\sigma(u) = (1+e^{-u})^{-1}`$, $`h(u) = e^u/(1+e^u)^2`$). The [full-period estimate](REGIME2_DERIVATIONS.md) accounts for the endpoints at $`Q(L)=.20`$ and the remaining tail. Using $`|B_2(\{x\})/2| \le 1/12`$, the global bound $`|u''(x)| \le C_{u''}\frac{2q\kappa}{c}`$, and 50-digit `iv` enclosures $`J_{\sqrt{}}(\sigma) \le 0.49970`$, $`J_{\sqrt{}}(h) \le 0.41159`$ (with explicit $`\Lambda\cdot\text{tail\_sum\_Q20}`$), direct discrete sums on $`c \in \{2, \dots, 10\}`$ (which cover every $`q = 1`$ point with $`\kappa \ge \sqrt{42/11} \approx 1.9540`$) plus 30 narrow $`T`$-bins on $`[0.425, 14.0]`$ and an exact FTC tail on $`T \ge 14.0`$ certify:
  - *Subcase 2a ($`q = 1, c \in \{2, \dots, 10\}`$):* $`H_1^+(\Lambda_*) \ge 0.68924`$.
  - *Subcase 2b ($`q = 1, c \ge 11 \implies \kappa < \sqrt{42/11} < 1.9541 < 2.0`$):* $`\Lambda_* \in [0.5716, 2.163]`$, $`H_{\text{cont,end}} \ge 0.84276`$, and $`\max\text{disc}_H \le 0.24292`$. Subtract the error from the endpoint bound within each bin. The minimum of those differences gives $`H_1^+(\Lambda_*) \ge 0.62019`$.
  - *Subcase 2c ($`q \ge 2, d \ge 2`$):* $`\Lambda_* \in [0.5518, 1.804]`$, $`H_{\text{cont,end}} \ge 0.85843`$, $`\max\text{disc}_H \le 0.095148 \implies H_q^+(\Lambda_*) \ge 0.59427`$.

  Pre-widening every $`\Lambda`$-interval by $`e^{\pm\delta_{\text{rad}}}`$ ($`\delta_{\text{rad}} = 0.35\cdot 10^{-4} \ge |\log(\tilde{\Lambda}/\Lambda_*)|`$) gives bounds at the annulus radius $`\tilde{\lambda}`$ (Lemma G2.7), with $`H_1^+(\tilde{\Lambda}) \ge 0.62017`$, $`H_q^+(\tilde{\Lambda}) \ge 0.59425`$, and $`H_{\text{cont,end}}(\tilde{\Lambda}) \ge 0.85840`$ in Subcase 2c.

- **Lemma G2.3. Conjugate-pair phase.** Use $`G_q(W)=\prod_{k=0}^{n-1}(1+b(x_k)^q W)`$ and $`E_{\text{phase}}=G_q/G_q^+`$. At $`W=\tilde\Lambda e^{i\psi}`$ the absolute difference between each pair ratio and one is $`\sin^2(q\delta\psi_k/2)/(\sinh^2(u_k/2)+\cos^2(\psi/2))`$.
  - For $`q\ge2`$ and $`|\psi|\le2\pi/3`$ the [continued logarithms](G2-4-ROOT-BOUND.md#2-real-axis-phase-and-logarithms) satisfy $`\Delta_{\max}<.006`$ and $`|\log E_{\text{phase}}|/q<.015`$.

  - *$`q = 1`$ ($`|\psi| \le 1.75`$):* $`\Delta_{\max} \le 0.03552`$, $`|\log E_{\text{phase}}| \le 0.077274`$; AM–GM on conjugate pairs yields $`S_{\text{AMGM}} \le 0.052736`$, giving $`\varepsilon_{\text{mid}} \le 0.026368`$ on $`|\psi| \in [1.75, 2\pi/3]`$ and far-tail decay $`c_{\text{far}} = 1.50`$, $`\varepsilon_{\text{far}} \le 0.052736`$ on $`|\psi| \in [2\pi/3, \pi]`$.

- **Lemma G2.4. Both signs of the Fourier index for $`q\ge2`$.** Subtract the average over all samples from the sum on each assigned class. This keeps precisely the Fourier modes with $`q\nmid h`$. After integration by parts use the upper half-plane for positive indices and the lower half-plane for negative ones. The [two-sided estimate](G2-4-ROOT-BOUND.md) counts at most two near zeros per signed label across both half-planes. With endpoint terms included, the absolute logarithmic error satisfies

```math
|\mathcal R_{\text{non-}q}|\le R(|\psi|),\qquad R(1.25)<.07,\qquad R(2\pi/3)<.25.
```

- **Lemma G2.5. Far arc for $`q\ge2`$.** For $`2\pi/3\le|\psi|\le\pi`$, compare with the product at the nearer of $`\pm 2\pi/3`$ on the class assigned to the ray nearest zero. [Restoring that class](G2-4-ROOT-BOUND.md#7-far-arc-and-g26) costs less than $`.10`$ in the log modulus. Relative to the positive product $`A_+`$, the log modulus is at most $`R_{\rm far}+\varepsilon_{\rm ph}+\varepsilon_{\rm disc}-1.5H_q^+`$, with $`R_{\rm far}<.29`$.

- **Lemma G2.6. Integral estimate.** The [bin estimates](G2-4-ROOT-BOUND.md#8-interface-to-the-integral-bound) use the curvature and bound the phase before applying cosine. The denominator $`L^1`$ in Theorem 5.5 is the **pure** absolute integral at the perturbed radius.

- **Lemma G2.7 (Exact Multiplicative Pigeonhole-Annulus Cubic Perturbation, ALL $`n \ge 132`$):**\
  The [annulus argument](G2-7-ANNULUS.md) gives the exact cancellation of the three prefactors, the root separation and the error relative to the pure absolute integral. Combining all $`n`$ roots into the purely multiplicative ratio $`\frac{F_{\text{full}}(w)}{F_{\text{pure}}(w)} = F_1(w) F_2(w) F_{\text{pref}}(w) \prod_{k=0}^{n-1}\frac{1 - \tilde{a}_k z_{\text{var}}}{1 - a_k z_{\text{var}}}`$ removes additive $`\Delta_B`$ and $`\max/\min`$ oscillation ratios completely. Since $`d \ge 2`$ forces $`j - c \ge 2`$, Lemma 4.1(2) improves stretched-exponential decay inside Box G2 to $`R_z/R_y \le \exp(-c_{\text{se,G2}}\, n^{1/3})`$ with $`c_{\text{se,G2}} \gt 6.50`$. By the Pigeonhole Principle, $`[\lambda_*(1 - \varepsilon_{\text{rad}}/n), \lambda_*(1 + \varepsilon_{\text{rad}}/n)]`$ ($`\varepsilon_{\text{rad}} = 10^{-4}`$) contains a radius $`\tilde{\lambda}`$ separated from all $`n`$ root moduli $`\{|a_k|^{-1}\}`$ by at least $`\frac{\varepsilon_{\text{rad}}\lambda_*}{n(n+1)}`$, certifying

```math
\max_{|w| = \tilde{\lambda}}\left|\frac{F_{\text{full}}(w)}{F_{\text{pure}}(w)} - 1\right| \;\le\; E_{\text{cubic}} := \begin{cases} 1.8182\times 10^{-12} & (q = 1), \\ 1.61581\times 10^{-31} & (q \ge 2), \end{cases}
```

and universal linear saddle-shift phase drift $`\varepsilon_{\text{shift}} \le -\frac{\pi N_0}{4}\log(1 - \varepsilon_{\text{rad}}/N_0) \le 7.854\times 10^{-5}`$.

> **Theorem 5.5 (Bound for the full integral in G2).**
> Combining Lemmas G2.1–G2.7 with the modulus and phase estimates for $`1 + e^{u + i\psi}`$ (using local per-bin $`\mathcal{R}_{\text{non-}q}(\psi)`$ on $`I_{\text{pos}}`$ and $`I_{\text{mid}}`$, subdivided up to $`H = 60`$ plus analytic Gaussian scaling for $`H \ge 60`$, and subtracting $`E_{\text{cubic}}`$ directly in [`algebra/certify_G2_D0.py`](algebra/certify_G2_D0.py)), the **full exact cubic-root integral** on $`|w| = \tilde{\lambda}`$ satisfies for EVERY $`(n, c, j)`$ in Box G2:
>
> ```math
> \frac{I_{\text{full}}(\tilde{\lambda})}{L^1(\tilde{\lambda})} \;\ge\; \begin{cases} \mathbf{+0.26264} \;>\; 0 & (q = 1,\; \kappa < 2.5,\; H_1^+(\tilde{\Lambda}) \ge 0.62017), \\ \mathbf{+0.22820} \;>\; 0 & (q \ge 2,\; q^2\kappa \le 2.0,\; H_q^+(\tilde{\Lambda}) \ge 0.59425), \end{cases}
> ```
>
> and therefore $`(-1)^j Q_c^{(2m)}(1, u_j) > 0`$. Furthermore, all 28 finite-$`n`$ floating-point checks covering all four parity combinations of $`(d, q)`$ (including the $`q = 1, \kappa \in (2.0, 2.5)`$ band) pass Part B of [`algebra/certify_G2_D0.py`](algebra/certify_G2_D0.py) with a minimum sampled ratio of $`0.97916`$ on sector $`m=0`$ at the numerical saddle. For $`q>1`$ that sector covers only a fraction of the circle. $`\square`$

### 5.5 Piece G1. Dirichlet minor arcs

**Domain (Box G1):** Every $`(n, c, j)`$ in Regime 2 ($`n \ge 132`$, $`2 \le c \le \lfloor(n-3)/3\rfloor`$, $`j \in \mathcal{J}_{n,c}`$, $`\kappa = 2\pi\frac{r_1 r_2}{r_3} < 2.5`$, $`c\kappa^2 < 42`$) with $`q := c/\gcd(c, j) \ge 2`$, $`X := q^2\kappa`$ satisfying $`X \ge 0.88`$ (when $`d = 1`$, overlapping Sub-regime 2C-Upgrade's $`cq\kappa \le 0.90`$) or $`X \ge 2.0`$ (when $`d \ge 2`$, overlapping Piece G2's $`q^2\kappa \le 2.0`$), such that **no** coprime pair $`(p_0, r_0)`$ with $`D := r_0 j - c p_0 \ne 0`$ satisfies all four inner Piece G3 inequalities simultaneously: (1) $`\frac{c}{r_0 D^2} \ge 10`$, (2) $`r_0\kappa \le 0.45`$, (3) $`r_0^3 c\kappa^2 \le 60`$, and (4) $`\frac{c^3 r_0 \kappa^2}{D^4} \ge 45`$ (strictly overlapping Piece G3's $`\ge 40`$).

On the unit circle $`|w| = 1`$, where $`B^{\text{pure}}(e^{i\phi}) = 4\sin^2((\phi + j\pi)/2) \ge 0`$, write $`\Phi^{\text{ex}}(\phi; 1) := \arg F_3^{\text{pure}}(e^{i\phi})`$. By pairing mirror small and large roots and expanding in Fourier harmonics $`r \ge 1`$, the Gaussian-model phase decomposes via the continued fraction $`\alpha := \min(\{j/c\}, 1 - \{j/c\}) = [0; a_1, \dots, a_s] \in (0, 1/2]`$ ($`a_1 \ge 2`$, $`a_s \ge 2`$). Five pure 50-digit `mpmath.iv` lemmas in [`algebra/certify_G1_minor.py`](algebra/certify_G1_minor.py) (with the [harmonic expansion](G1-HARMONICS.md), [continued-fraction bounds](G1-CONTINUED-FRACTIONS.md), [finite phase comparison](G1-PHASE.md) and the estimates in Section 4 of [`REGIME2_DERIVATIONS.md`](REGIME2_DERIVATIONS.md)) establish uniform positivity:

- **Lemma G1.1 (Zero-Cancellation Hubbard–Stratonovich Duality Kernel $`H_D(t)`$ & $`D_0(T)`$):** Pairing $`+u`$ and $`-u`$ cancels the singular leading terms identically into $`2\pi^2 \nu^2 D(t\pi\nu, \nu) = \mathbb{E}_{Z \sim \mathcal{N}(0, 1)}[Z^2 F(t, \sqrt{t/(\pi\nu)}\, Z)]`$ with $`|F(t, u)| \le 14`$ globally, certifying in 50-digit `iv`: $`\sup_{t > 0} H_D(t) \le 3.14341`$, $`\sup_{t \ge 1.50} H_D(t) \le 0.553496`$, $`\sup_{t > 0} H_D(t)/t^2 \le 26.8497`$ ($`\le 24.45912`$ on $`t \le 0.05`$), $`\sup_{u > 0} u^2 H_D(u) \le 9.3423`$ ($`\le 8.4520`$ on $`t \ge 12`$), and centered-form $`D_0(T)`$ tails $`C_{D_0}(T \ge 30) \le 4.34617`$, $`C_{D_0}(T \ge 13) \le 7.72465`$.
- **Lemma G1.2 (Continued-Fraction Minor-Arc Phase Bound $`S^{\text{Gauss}} + S_{k \ne 0}`$):** Using symmetry normalization $`a_1 \ge 2`$, the 1-line $`D_r^2`$-cancellation identity $`\frac{1}{4\pi^2}\frac{c}{r D_r^2} H_D(t_r) = \frac{t_r^2 H_D(t_r)}{c\kappa^2 r^3} \le \frac{U_{2H}}{c\kappa^2 r^3}`$ for all high levels $`k \ge k_2 + 1`$ (simultaneously across all four minor-arc contrapositive branches), exact Fibonacci-duality unconditional `REST(k)` bounds, paired shifts for frequencies $`\pm d\ell`$ in `S_SetI` ($`\theta_++\theta_-=1`$ unless $`q\mid\ell`$, when both vanish), and coupled B1/B2a/B2b/Case-A ladders, 50-digit `iv` certifies across all of Box G1:
  - *Subcase B1 ($`d = 1, X \ge 0.88`$):* $`\le 1.25848`$; *Subcase B1 ($`d \ge 2, X \ge 2.0`$):* $`\le 1.13654`$;
  - *Subcase B2a ($`X > 6\pi`$):* $`\le 1.25112`$; *Subcase B2b ($`X > 6\pi`$):* $`\le 1.23204`$; *Case A ($`t_0 > 1.50, X > 6\pi`$):* $`\le 0.915137`$.
- **Lemma G1.3 (Exact $`m`$-Space Finite-$`n`$ vs Gaussian Phase Difference):** Separating discrete $`c \in \{2..19\}`$ ($`\kappa \ge 0.88/c^2`$) and $`c \in \{20..39\}`$ ($`T_1 \ge 7`$) from uniform $`c \ge 20`$ ($`T_1 \in [0.05, 7]`$), $`c \ge 40`$ ($`T_1 \in [7, 50]`$), and analytic tails ($`T_1 \le 0.05`$: $`\le 0.226404`$; $`T_1 \ge 50`$: $`\le 0.167323`$; dead tail: $`\le 0.00156907`$) certifies

```math
\sup_{\text{Box G1}} \bigl|\Phi^{\text{ex}}(\phi; 1) - \Phi^G(\phi; 1)\bigr| \;\le\; S_{m\text{-space}} \;\le\; 0.273664.
```

- **Lemma G1.4 & Lemma G1.5 (Grand Phase Bound $`< \pi/2`$ & Unit-Circle Cubic-Root Perturbation):** Combining Lemmas G1.2 and G1.3 yields the uniform global phase bound across all of Box G1:

```math
\sup_{\text{Box G1}} \bigl|\Phi^{\text{ex}}(\phi; 1)\bigr| \;\le\; \mathbf{1.53215} \;<\; \frac{\pi}{2} \approx 1.57080 \qquad \implies \qquad \frac{I_{\text{pure}}(1)}{L^1(1)} \;\ge\; \cos(1.53215) \;\ge\; \mathbf{+0.03863}.
```

Finally, using exact $`\kappa = \kappa_{\text{trig}} = 2\pi\frac{r_1 r_2}{r_3} < 2.5`$ (so $`n\kappa \ge 15\pi^2 S_\alpha^2 \implies T_{\text{lg2}} \ge 8.88518`$) and the universal Regime 2 Rouché/oscillation bounds (with zero reliance on $`c\kappa^2 \ge 42`$), [Lemma G1.5](REGIME2_DERIVATIONS.md#using-the-oscillation-estimate-in-g1) uses the bounds $`\Delta_{123} \le 5.1501\times 10^{-6}`$, $`C_{\text{osc,tot}} \le 16.913 \ll C_{\text{exp,pert}} \ge 37.5613`$, and $`\text{bdy\_ratio} \le 0.00077761`$.

> **Theorem 5.6 (Full integral on the minor arcs).**\
> For every strictly interior $`(n, c, j)`$ in Box G1, the **full exact cubic-root integral** on $`|w| = 1`$ satisfies
>
> ```math
> \frac{I_{\text{full}}(1)}{L^1(1)} \;\ge\; \cos(\Phi_{\max}) - \Delta_{123} - (1 + \Delta_{123})\,\text{bdy\_ratio} \;\ge\; \mathbf{+0.03784} \;>\; 0,
> ```
>
> and therefore $`(-1)^j Q_c^{(2m)}(1, u_j) > 0`$. The earlier audit `#101` applies to the original estimate. Part B checks 27 finite examples using floating-point arithmetic. See the [revised phase comparison](G1-PHASE.md) and [review record](REVIEW.md).

---

## 6. Piece G3. Major arcs with $`D\ne 0`$

**Domain (Box G3):** Every $`(n, c, j)`$ in Regime 2 ($`n \ge 132`$, $`2 \le c \le \lfloor (n-3)/3 \rfloor`$, $`j \in \mathcal{J}_{n,c}`$, $`\kappa < 2.5`$, $`c\kappa^2 < 42`$) admitting a coprime Dirichlet approximation $`r_0 j = c p_0 + D`$ ($`\gcd(p_0, r_0) = 1`$, $`D \in \mathbb{Z}\setminus\{0\}`$) with

```math
\tilde{c} := \frac{c}{r_0} \ge 10 D^2, \qquad r_0\kappa \le 0.45, \qquad r_0^3 c\kappa^2 \le 60, \qquad \frac{\tilde{c}\,\tau^2}{D^4} \ge 40 \qquad (\tau := c r_0 \kappa).
```

Since $`j\ge c+1`$ and $`\tilde c\ge10D^2`$, the relation $`p_0-r_0=(r_0(j-c)-D)/c`$ implies $`p_0\ge r_0\ge1`$. The bounds $`s_j>1/2`$, $`\alpha_1<.072`$ and $`n^3(R_z/R_y)^{131/132}<1.3\cdot10^{-22}`$ follow from the G3 assumptions as shown in the [sector calculation](G3-SECTORS.md) and [annulus estimate](G3-ANNULUS.md).

The reduction has four components. See [Section 5](REGIME2_DERIVATIONS.md) for the integration by parts and box parameters. The two interval programs are [A–C](analyst/certify_G3_ABC_full_iv.py) and [D](analyst/certify_G3_D_full_iv.py).

1. **[Choice of contour for G3](G3-ANNULUS.md).** All trial radii satisfy $`0<\lambda_*\le3`$. The two boundary roots have the same modulus, so the $`n`$ roots forbid at most $`n-1`$ moduli. Of $`n`$ equal intervals in $`\lambda_*[1-10^{-5}/n,1+10^{-5}/n]`$, choose one whose interior contains no forbidden modulus. At its midpoint $`\tilde{\lambda}`$, exact cancellation of the prefactor and the mean-modulus bound on $`w^c F_{\mathrm{pure}}(w)`$ and its reversed polynomial give

```math
\frac{\mathop{\mathrm{Re}}\int_{-\pi}^{\pi} F_{\text{full}}(\tilde{\lambda} e^{i\phi})\,d\phi}{\int_{-\pi}^{\pi} |F_{\text{pure}}(\lambda_* e^{i\phi})|\,d\phi} \;\ge\; \frac{\mathop{\mathrm{Re}}\int_{-\pi}^{\pi} F_{\text{pure}}(\lambda_* e^{i\phi})\,d\phi}{\int_{-\pi}^{\pi} |F_{\text{pure}}(\lambda_* e^{i\phi})|\,d\phi} \;-\; 3\cdot 10^{-16}.
```

2. **Exact Finite-$`n`$ Phase-Unwrapped Geometry & $`(1-w)`$-Free IBP Identities (Sub-Lemmas G3.1–G3.2):** On $`u \in [-L_n, L_n]`$ ($`L_n := \frac{n}{2c}`$), define $`\zeta(u) := r_0 n\log\bigl(\frac{r_3/r_1}{1 - s_j e^{2iu\theta_c}}\bigr) + i\pi r_0 j - 2\pi i c p_0(u + \frac{1}{2})`$ (so $`e^{\zeta(x_k/c)} = a_k^{r_0}`$ for $`x_k=n\eta_k/(2\pi)`$, since $`x_k+c/2\in\mathbb{Z}`$ for both parities of $`c`$, with $`\mathop{\mathrm{Im}}\zeta(0) = \pi D`$ and $`\mathop{\mathrm{Im}}\zeta(\pm 1/2) = \pi D \pm \pi D`$ with zero endpoint error). Setting $`w(u) = s_j e^{2iu\theta_c}`$, $`A(u) = 2\pi i c((r_0 + p_0)w(u) - p_0)`$, $`B = 4\pi c r_0 \theta_c`$, and using the exact uniform bound $`\frac{\theta_c}{1 - s_j} \le \frac{\kappa}{2\pi S_{\text{half}}\cos\alpha_1}`$, every factor of $`(1 - w)`$ cancels identically from the first three IBP kernels $`W_{1,\text{fin}} = \frac{Bw}{A^2}`$, $`W_{2,\text{fin}}`$, $`W_{3,\text{fin}}`$. Integrating the finite-$`n`$ continuum potential $`\Psi_{\text{fin}}(\theta; u_0) := -\log\Lambda - i\theta + \int_{-L_n}^{L_n}\log(1 + \Lambda e^{\zeta(u)+i\theta})\,du`$ ($`\Lambda = e^{-\mathop{\mathrm{Re}}\zeta(u_0)}`$) by parts 1, 2, and 3 times expresses $`\Psi_{\text{fin}}(\theta) - \Psi_{\text{fin}}(0)`$, $`g_{1,\text{fin}}(u_0) := \Psi_{\text{fin}}'(0)/i`$, and $`\Psi_{\text{fin}}''(\theta)`$ explicitly with exact harmonicity $`\frac{d}{du_0} g_{1,\text{fin}}(u_0) = (-\mathop{\mathrm{Re}}\Psi_{\text{fin}}''(0; u_0))(-\mathop{\mathrm{Re}}\zeta'(u_0))`$ and conjugation symmetry $`\Psi_{\text{fin}}(-\theta) = \overline{\Psi_{\text{fin}}(\theta)}`$.

3. **Finite sector formula (G3.3).** For $`\phi=\psi_\nu+\theta/r_0`$ use $`r_0\psi_\nu\equiv(1-jr_0)\pi\pmod{2\pi}`$. The [finite sector identity](G3-SECTORS.md) retains the small-root factor $`|U|`$ and accounts for the windings of all the logarithms. It gives

```math
F_{\mathrm{pure}}(\lambda e^{i\phi})
= |U|\exp\big(\tilde c\,\Psi_{\mathrm{fin}}(\theta;u_0)+E_\nu+i\pi\Gamma_\nu\big).
```

The phase $`\Gamma_\nu`$ is an even integer on the peak $`|\mathop{\mathrm{Im}}\zeta(-u_0)|+|\theta|\lt\pi`$. Off the peak use the modulus. The positive factor cancels from the integral ratio. Interior and exterior residues account for both signs of the Fourier index in $`E_\nu`$. The total logarithmic error beyond the strip, including the exterior correction at $`1/s_j`$, is less than $`1.4\cdot10^{-11}`$. The [near-pole estimates](G3-NEAR-POLES.md) treat the roots inside the strip.

4. **Subcases of G3.** For $`|D|\ge2`$ use $`s=\tau u_0/(\pi|D|)`$. It varies with the trial endpoint. The [endpoint bounds](G3_A.md) use this value for the geometry and bound the signed projections of the second and third terms before applying the intermediate value theorem. The position of the resulting zero determines which side of $`s=2`$ applies. The two trial endpoints may be on different sides.

| Case | Parameter range | Method |
|---|---|---|
| A1 | $`\lvert D\rvert\ge2,\ s\le2`$ | Signed endpoint and first-pole bounds |
| A2 | $`\lvert D\rvert\ge2,\ s\ge2`$ | Reciprocal substitution in the tail $`s\ge10`$ |
| B | $`\lvert D\rvert=1,\ \tau\ge40`$ | Linear drift and large-$`\tau`$ bounds |
| C | $`\lvert D\rvert=1,\ 0<\tau\le1.05`$ | Saddle with a positive lower cutoff |
| D1 | $`\lvert D\rvert=1,\ 1.05\le\tau\le1.50`$ | Three intervals with fixed endpoints and a harmonicity estimate |
| D2 | $`\lvert D\rvert=1,\ 1.50\le\tau\le2.80`$ | Seven intervals with fixed endpoints, harmonicity and saddle bracketing |
| D3 | $`\lvert D\rvert=1,\ 2.80\le\tau\le40`$ | Twenty-seven intervals in four consecutive groups of 7, 7, 7 and 6 |

The estimate for D uses the [absolute phase error](REGIME2_DERIVATIONS.md#54-absolute-phase-in-the-g3-d-comparison). The real part of the exponent is normalized at $`u_0`$. The phase comparison uses its zeros at $`0`$ and $`1/2`$.

> **Theorem 6.1 (G3 bound).** Every strictly interior triple in G3 satisfies
>
> ```math
> \frac{\mathop{\mathrm{Re}}\int_{-\pi}^{\pi}F_{\mathrm{full}}(\tilde{\lambda}e^{i\phi})\,d\phi}
> {\int_{-\pi}^{\pi}|F_{\mathrm{pure}}(\lambda_*e^{i\phi})|\,d\phi}>0.05.
> ```
>
> Hence $`(-1)^j Q_c^{(2m)}(1,u_j)>0`$. The proof combines the analytic steps in the linked notes with interval arithmetic. The [review record](REVIEW.md) separates the two.

---

## 7. Proof Completion & Reproducibility Ledger

### 7.1 Assembly of Theorem 1.1 and Corollary 1.2

Fix any even integer $`n = 2m \ge 2`$ and any $`(a, b, c) \in \mathbb{Z}_{\ge 0}^3`$ with $`a + 2b + 3c = 2m`$.
- If $`n \le 130`$, Theorem 2.1 directly gives $`c_{a,b,c}^{(2m)} \ne 0`$ and $`\mathop{\mathrm{sign}}(c_{a,b,c}^{(2m)}) = (-1)^{b(c+1)+c}`$.
- If $`n \ge 132`$ and $`c = 0`$, $`a = 0`$, $`b = 0`$, or $`c = 1`$ (which includes all $`c > \lfloor (n-3)/3 \rfloor`$), Theorems 3.3–3.5 give the exact sign law (and simple real-rootedness of the $`a = 0`$ and $`b = 0`$ slices).
- If $`n \ge 132`$ and $`2 \le c \le \lfloor (n - 3)/3 \rfloor`$, every strictly interior sample index $`j \in \mathcal{J}_{n, c}`$ falls into either Regime 1 ($`\kappa \ge 2.5`$, Theorem 4.6) or one of the five overlapping Regime 2 sub-regimes established by the Zero-Crevice Partition (Section 1.3): Sub-regime 2A (Theorem 5.2), Sub-regime 2C-Upgrade (Theorem 5.3), Piece G2 (Theorem 5.5), Piece G1 (Theorem 5.6), or Piece G3 (Theorem 6.1). In every case, $`(-1)^j Q_c^{(2m)}(1, u_j) > 0`$. By Theorem 4.1, $`Q_c^{(2m)}(1, u)`$ has $`D_c`$ simple real roots of the stated sign, and every coefficient $`c_{a,b,c}^{(2m)}`$ is nonzero with exact sign $`(-1)^{b(c+1)+c}`$.

These cases exhaust the admissible indices and prove Theorem 1.1. Its sign law implies Corollary 1.2. See the [review and verification record](REVIEW.md).

### 7.2 Verification scripts

“Original audit” refers to the internal records in [AUDIT.md](AUDIT.md) for the submitted files. The checks of the revised files are recorded separately in [REVIEW.md](REVIEW.md).

| Proof Component | Script / Document | Verification Scope | Review record |
|---|---|---|---|
| Finite Base ($`n = 2..60`$) | [`verify/engine.py`](verify/engine.py) | Exact integer coefficients for $`n = 2..60`$; SymPy & Wendt cross-checks | [Revised checks](REVIEW.md) |
| Finite Base ($`n = 62..84`$) | [`verify/stress_to_84.py`](verify/stress_to_84.py) | Exact integer coefficients for $`n = 62..84`$ (combined $`n = 2..84`$: 9,464 coeffs) + spot checks $`n = 90, 100`$ | [Revised checks](REVIEW.md) |
| Finite Base ($`n = 86..130`$) | [`verify/fast_certify_140.py`](verify/fast_certify_140.py) | 23,953 exact integer coefficients; exact agreement with `engine.py` on $`n=2..30`$ | [Revised checks](REVIEW.md) |
| Resultants & Boundaries | [`algebra/probe_depressed_cubic.py`](algebra/probe_depressed_cubic.py), [`algebra/verify_c1_and_probe_c2.py`](algebra/verify_c1_and_probe_c2.py) | Exact symbolic & 60-dps verification of Theorems 3.1–3.5 | [Revised checks](REVIEW.md) |
| 1D Circle Integral & $`B_{\text{avg}}`$ | [`algebra/verify_exact_identities_mp.py`](algebra/verify_exact_identities_mp.py) | 80-digit `mpmath` verification of Theorem 4.2 & Lemma 4.5 ($`< 10^{-50}`$ err) | [Revised checks](REVIEW.md) |
| Regime 1 ($`\kappa \ge 2.5, n \ge 84`$) | [`algebra/verify_regime1_complete.py`](algebra/verify_regime1_complete.py) | 50-dps `mpmath.iv` closed-form margins (`+0.4699` at $`\kappa_0=3.0`$, `+0.07479` at $`\kappa_0=2.5`$) + 13,006 finite-$`n`$ cross-checks | [Revised checks](REVIEW.md) |
| Finite partition | [`verify/check_coverage.py`](verify/check_coverage.py) | Two midpoint regressions and Regime 2 through degree 300 | [Revised checks](REVIEW.md) |
| Regime 2 Derivations | [`REGIME2_DERIVATIONS.md`](REGIME2_DERIVATIONS.md) | Self-contained derivations of monotonicity reductions, box passages, Euler–Maclaurin & Poisson remainders, and algebraic IBP identities | Self-contained proof |
| R2.1 & Sub-regime 2A | [`analyst/certify_R2_1_and_2A_iv.py`](analyst/certify_R2_1_and_2A_iv.py) | 50-digit `mpmath.iv` bounds used in Lemma 5.1 & Theorem 5.2 (`+0.220613`) | [Revised checks](REVIEW.md) |
| Sub-regime 2C-Upgrade | [`analyst/certify_R2_3_iv.py`](analyst/certify_R2_3_iv.py) | 50-digit `mpmath.iv` bounds used in Theorem 5.3 (`+0.4414` / `+0.2663`) | [Revised checks](REVIEW.md) |
| Piece G2 ($`D = 0`$ Major Arcs) | [`algebra/certify_G2_D0.py`](algebra/certify_G2_D0.py) | 50-digit `mpmath.iv` bounds used in Theorem 5.5 (`+0.22820` / `+0.26264`, widened $`q=1`$ to all $`\kappa<2.5`$) + 28 parity corners | Revised after review |
| Piece G1 (Dirichlet Minor Arcs) | [`algebra/certify_G1_minor.py`](algebra/certify_G1_minor.py) | 50-digit `mpmath.iv` bounds used in Theorem 5.6 (`+0.03784`, $`\lvert \Phi^{\text{ex}}\rvert \le 1.53215`$) + 26 G1 examples and one G3 diagnostic | [Revised checks](REVIEW.md) |
| Piece G3 ($`D \ne 0`$ Major Arcs) | [`analyst/certify_G3_ABC_full_iv.py`](analyst/certify_G3_ABC_full_iv.py), [`analyst/certify_G3_D_full_iv.py`](analyst/certify_G3_D_full_iv.py) | Checks the $`0.05`$ threshold in A1–C and 37 intervals of D. See [the pole estimates](G3-NEAR-POLES.md). | Revised after review |
| Piece G3 Empirical Diagnostics *(non-load-bearing)* | [`analyst/verify_G3_empirical_corners.py`](analyst/verify_G3_empirical_corners.py) | Empirical finite-$`n`$ check at 32 extreme Piece G3 corners (diagnostic only, not part of proof) | Diagnostic only |

---

## References

1. V. G. Bardakov and T. A. Kozlovskaya, *Multivalued groups and Newton polyhedron*, [arXiv:2305.07261](https://arxiv.org/abs/2305.07261) (2023); *Sibirskie Elektronnye Matematicheskie Izvestiya* **20**:2 (2023), 1590–1596.
2. I. Gaiur, V. Rubtsov, and D. van Straten, *Product formulas for the Higher Bessel functions*, [arXiv:2405.03015](https://arxiv.org/abs/2405.03015) (2024).
3. V. M. Buchstaber and M. Kornev, *n-Valued Groups, Kronecker Sums, and Wendt's Matrices*, [arXiv:2505.04296](https://arxiv.org/abs/2505.04296) (2025); journal version *Algebraic $`n`$-valued groups, cubics and Wendt matrices*, *Sbornik: Mathematics* **217**:8 (2026).
