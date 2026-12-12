# Complete Proof of Conjecture 1.3 of Filipin, Fujita, and Jurasić (`arXiv:2611.25270`)

## 1. Conjecture Statement and Primary Source

**Primary Source:** Alan Filipin, Yasutsugu Fujita, and Ana Jurasić, *"On the non-extendibility of triangular $`D(n)`$-pairs $`\{n,2n\}`$ with $`n = 2k^2 \pm k`$"*, `arXiv:2611.25270` (November 2026), Definition 1.1 and Conjecture 1.3 (`\label{conjecture}`).

**Definition (Triangular $`D(n)`$-$`m`$-tuple):** Let $`n`$ be an integer. A set $`\{a_1, \ldots, a_m\}`$ of $`m`$ distinct positive integers such that $`a_i a_j + n`$ is a triangular number $`\Delta_r = \frac{r(r+1)}{2}`$ ($`r \in \mathbb{N}`$) for all $`1 \le i < j \le m`$ is called a *Triangular $`D(n)`$-$`m`$-tuple*.

**Conjecture 1.3 (`\label{conjecture}` verbatim):**
> Let $`k`$ be an odd positive integer with $`4k+\varepsilon`$ prime, where $`\varepsilon \in \{-1,1\}`$. Then, there does not exist a Triangular $`D(2k^2+\varepsilon k)`$-quadruple of the form $`\{2k^2+\varepsilon k, 2(2k^2+\varepsilon k), c, d\}`$.

---

## 2. Main Theorem and Proof Architecture

**Theorem.** *Conjecture 1.3 is **TRUE**: for every odd positive integer $`k \ge 1`$ and $`\varepsilon \in \{-1, 1\}`$ such that $`p := 4k + \varepsilon`$ is prime, setting $`n := 2k^2 + \varepsilon k`$, there does not exist a Triangular $`D(n)`$-quadruple $`\{n, 2n, c, d\}`$ of distinct positive integers.*

### Overview of the Proof
Filipin, Fujita, and Jurasić reduced the problem to systems of generalized Pellian equations and resolved eight explicit pairs $`(k, \varepsilon)`$ using Baker–Wüstholz linear forms in logarithms and Mordell–Weil computations on elliptic curves. Their method could not handle general $`k`$ due to unknown fundamental solutions of the Pellian system and the case $`c' \le 48\lambda`$.

We completely bypass fundamental solutions, elliptic curves, and linear forms in logarithms by combining three ingredients:
1. **Inert-prime Pell reduction:** Since $`k`$ is odd, $`p = 4k + \varepsilon \equiv 3, 5 \pmod 8`$, so $`\left(\frac{2}{p}\right) = -1`$. Every candidate third and fourth element must satisfy $`c = p^2 A_l/(8n)`$ and $`d = p^2 A_j/(8n)`$ for indices $`1 \le l < j`$, where $`A_m = P_{2m+1}^2 - 1 = P_{2m} P_{2m+2}`$ is built from the Pell sequence $`(P_r)`$.
2. **Simultaneous Padé–Rickert approximation with arithmetic congruences:** Putting $`M := (T')^2 = 16nc'+1`$, the pair $`\theta_1 = \sqrt{1 - 1/M}`$, $`\theta_2 = \sqrt{1 + 1/M}`$ admits sharp simultaneous rational approximations $`(p_1/q, p_2/q) = (4n Z'/(p T' X'),\, p S' Y'/(p T' X'))`$ with common denominator $`q = p T' X'`$.
   - A self-contained Rickert contour-integral construction (for all $`k \ge 1`$ and $`M \ge 49`$) yields an explicit upper bound on $`d'`$ for all $`l \in \{1, 2, 3, 4\}`$ (leaving 14 pairs checked exhaustively in exact integer arithmetic) and kills all $`d' \ge 1.6 \times 10^{21} n^9 (c')^9`$ for $`l \ge 5`$.
   - For $`l \ge 5`$, five explicit low-degree Padé linear forms $`I_0, J_1, I_1, I_2, I_3`$—each non-zero by strict sign positivity/negativity, boosted by $`2I_0 \equiv \pm 1 \pmod p \implies I_0 \ge (p-1)/2`$, by $`2 \mid J_1 \implies J_1 \ge 2`$, and by the square-root savings from $`M = (T')^2`$ in $`J_1`$—eliminate every $`d' > c'`$ except a single narrow middle window ("Zone 2"):
     

```math
200000\, n^2 (c')^4 < d' < 1200\, n^3 (c')^3.
```

3. **Strong divisibility of Pell numbers:** In Zone 2, the odd integer $`n`$ divides both $`P_{2l} P_{2l+2}`$ and $`P_{2j} P_{2j+2}`$, forcing $`n < \beta^{g_1+g_2+g_3+g_4}/1024`$ where $`g_1 = \gcd(l,j)`$, $`g_2 = \gcd(l,j+1)`$, $`g_3 = \gcd(l+1,j)`$, $`g_4 = \gcd(l+1,j+1)`$ and $`\beta = 3 + 2\sqrt{2}`$. Comparing this upper bound with the two Zone 2 lower bounds on $`n`$ forces $`3l + 3 \le j \le 4l - 1`$ and $`g_1 + g_2 + g_3 + g_4 \ge \max(8l - 2j + 7,\, 2j - 6l + 3)`$, which leaves only $`(l,j)=(6,21)`$ for $`l\ge5`$. There the exact common divisor is $`4{,}241{,}055`$, below the lower bound $`5{,}921{,}781`$ from (6).

Notice that this proof handles **all** odd $`k \ge 1`$ uniformly, including $`k = 1`$ ($`p \in \{3, 5\}`$, $`n \in \{1, 3\}`$), with zero reliance on external Diophantine bounds.

---

## 3. Reduction to the Pell System and Pell Divisibility

Let $`k \ge 1`$ be odd, $`\varepsilon \in \{-1, 1\}`$, $`p = 4k + \varepsilon`$ prime, and $`n = 2k^2 + \varepsilon k`$. Then:
- $`8n + 1 = 16k^2 + 8\varepsilon k + 1 = (4k + \varepsilon)^2 = p^2`$, so $`n = (p^2 - 1)/8`$.
- Since $`k`$ is odd, $`4k \equiv 4 \pmod 8`$, hence $`p \equiv 3 \text{ or } 5 \pmod 8`$. In particular, $`p \ge 3`$, $`p^2 \equiv 9 \pmod{16}`$ so $`n`$ is **odd**, and the Legendre symbol satisfies $`\left(\frac{2}{p}\right) = -1`$.

Suppose for contradiction that $`\{n, 2n, c, d\}`$ is a Triangular $`D(n)`$-quadruple with $`0 < c < d`$ and $`c, d \notin \{n, 2n\}`$. An integer $`u \ge 0`$ is triangular if and only if $`8u + 1`$ is an odd perfect square. Applying this to the pairs $`\{n, c\}, \{2n, c\}, \{n, d\}, \{2n, d\}, \{c, d\}`$ gives positive odd integers $`S, T, X, Y, Z`$ such that:

```math
8nc + p^2 = S^2, \quad 16nc + p^2 = T^2, \quad 8nd + p^2 = X^2, \quad 16nd + p^2 = Y^2, \quad 8cd + p^2 = Z^2.
```

**Lemma 3.1 (Pell parametrization).** *There exist positive integers $`1 \le c' < d'`$, positive odd integers $`S', T', X', Y', Z'`$, and integers $`1 \le l < j`$ such that $`c = p^2 c'`$, $`d = p^2 d'`$,*

```math
8nc' + 1 = (S')^2, \quad 16nc' + 1 = (T')^2, \quad 8nd' + 1 = (X')^2, \quad 16nd' + 1 = (Y')^2, \quad 8p^2 c' d' + 1 = (Z')^2, \tag{1}
```

*and $`(S', T') = (P_{2l+1}, Q_{2l+1})`$, $`(X', Y') = (P_{2j+1}, Q_{2j+1})`$, where $`(P_r)`$ and $`(Q_r)`$ are the Pell and half-companion Pell sequences defined by*

```math
Q_r + P_r \sqrt{2} = (1 + \sqrt{2})^r \qquad (r \ge 0).
```

*Proof.* Eliminating $`c`$ from $`8nc + p^2 = S^2`$ and $`16nc + p^2 = T^2`$ gives $`T^2 - 2S^2 = -p^2`$. Reducing modulo $`p`$ gives $`T^2 \equiv 2S^2 \pmod p`$. Since $`\left(\frac{2}{p}\right) = -1`$, we must have $`p \mid S`$ and hence $`p \mid T`$. Writing $`S = pS'`$ and $`T = pT'`$ (positive odd integers), we obtain $`8nc = p^2((S')^2 - 1)`$. Since $`\gcd(8n, p) = \gcd(p^2 - 1, p) = 1`$, it follows that $`p^2 \mid c`$, so $`c = p^2 c'`$ for a positive integer $`c'`$. Identically, $`X = pX'`$, $`Y = pY'`$, and $`d = p^2 d'`$ for a positive integer $`d' > c'`$. Substituting into $`8cd + p^2 = Z^2`$ gives $`8p^4 c' d' + p^2 = Z^2`$, so $`p \mid Z`$; writing $`Z = pZ'`$ yields all five equations in (1).

From (1), both $`(T', S')`$ and $`(Y', X')`$ are positive integer solutions to $`y^2 - 2x^2 = -1`$ with $`1 < S' < X'`$. We claim every positive integer solution $`(y, x)`$ of $`y^2 - 2x^2 = -1`$ has the form $`(Q_{2m+1}, P_{2m+1})`$ for some $`m \ge 0`$. Indeed, if $`(y, x) \ne (1, 1)`$, then $`x \ge 3`$ (as $`2 \cdot 2^2 - 1 = 7`$ is not a square), whence $`\frac{4}{3}x < y = \sqrt{2x^2 - 1} < \frac{3}{2}x`$ and $`x < y`$. Setting $`(y', x') := (3y - 4x, -2y + 3x)`$ gives $`(y')^2 - 2(x')^2 = -1`$ with $`0 < x' < x`$ and $`0 < y' < y`$, and $`y + x\sqrt{2} = (y' + x'\sqrt{2})(3 + 2\sqrt{2}) = (y' + x'\sqrt{2})(1 + \sqrt{2})^2`$. By infinite descent, every positive solution reaches $`(1, 1)`$, so $`y + x\sqrt{2} = (1 + \sqrt{2})^{2m+1}`$ for some $`m \ge 0`$. Since $`1 < S' < X'`$, we have $`(S', T') = (P_{2l+1}, Q_{2l+1})`$ and $`(X', Y') = (P_{2j+1}, Q_{2j+1})`$ for integers $`1 \le l < j`$. $`\square`$

Let $`\alpha := 1 + \sqrt{2}`$, $`\bar{\alpha} := 1 - \sqrt{2} = -\alpha^{-1}`$, and $`\beta := \alpha^2 = 3 + 2\sqrt{2} \approx 5.8284271247`$. For $`m \ge 1`$, define

```math
A_m := P_{2m+1}^2 - 1.
```

By (1), we have

```math
8nc' = A_l, \qquad 8nd' = A_j. \tag{2}
```

**Lemma 3.2 (Identities and strong divisibility for $`P_r`$ and $`A_m`$).**
1. *For all $`m \ge 0`$,*
   

```math
A_m = P_{2m} P_{2m+2} = \frac{\beta^{2m+1} + \beta^{-2m-1} - 6}{8}.
```

2. *For all integers $`1 \le l < j`$,*
   

```math
\frac{d'}{c'} = \frac{A_j}{A_l} \ge \frac{A_{l+1}}{A_l} > \beta^2 = 17 + 12\sqrt{2} > 33.9705.
```

3. *For all positive integers $`a, b`$, $`\gcd(P_a, P_b) = P_{\gcd(a, b)}`$. In particular, $`\gcd(P_{2m}, P_{2m+2}) = P_2 = 2`$.*
4. *For any odd positive integer $`n`$ dividing both $`A_l/8`$ and $`A_j/8`$, let*
   

```math
g_1 := \gcd(l, j), \quad g_2 := \gcd(l, j+1), \quad g_3 := \gcd(l+1, j), \quad g_4 := \gcd(l+1, j+1).
```

   *Then $`n \le \prod_{i=1}^4 \mathop{\mathrm{odd}}(P_{2g_i}) \le \frac{1}{16} P_{2g_1} P_{2g_2} P_{2g_3} P_{2g_4} < \frac{\beta^{g_1+g_2+g_3+g_4}}{1024}`$, where $`\mathop{\mathrm{odd}}(m)`$ denotes the largest odd divisor of $`m`$.*

*Proof.*
(1) Since $`P_r = (\alpha^r - \bar{\alpha}^r)/(2\sqrt{2})`$ and $`\alpha\bar{\alpha} = -1`$,

```math
P_{2m+1}^2 - 1 = \frac{\alpha^{4m+2} + \bar{\alpha}^{4m+2} - 2(-1)^{2m+1}}{8} - 1 = \frac{\beta^{2m+1} + \beta^{-2m-1} - 6}{8},
```

while

```math
P_{2m} P_{2m+2} = \frac{(\beta^m - \beta^{-m})(\beta^{m+1} - \beta^{-m-1})}{8} = \frac{\beta^{2m+1} + \beta^{-2m-1} - (\beta + \beta^{-1})}{8} = \frac{\beta^{2m+1} + \beta^{-2m-1} - 6}{8}.
```

(2) Clearly $`A_j \ge A_{l+1}`$. By (1),

```math
8(A_{l+1} - \beta^2 A_l) = 6(\beta^2 - 1) - \beta^{-2l-3}(\beta^4 - 1) > 6(32.97) - \beta^{-5}(1154) > 197 - 0.18 > 0.
```

(3) The recurrence $`P_0 = 0`$, $`P_1 = 1`$, $`P_{r+2} = 2P_{r+1} + P_r`$ implies $`\gcd(P_r, P_{r+1}) = 1`$ by induction. Writing $`\begin{pmatrix} 2 & 1 \\ 1 & 0 \end{pmatrix}^r = \begin{pmatrix} P_{r+1} & P_r \\ P_r & P_{r-1} \end{pmatrix}`$ gives the addition law $`P_{a+b} = P_a P_{b+1} + P_{a-1} P_b`$, whence $`\gcd(P_{a+b}, P_b) = \gcd(P_a P_{b+1}, P_b) = \gcd(P_a, P_b)`$. Applying the Euclidean algorithm to the indices yields $`\gcd(P_a, P_b) = P_{\gcd(a, b)}`$.

(4) Since $`P_{2m}`$ satisfies $`P_0 = 0, P_2 = 2, P_{2m+4} = 6P_{2m+2} - P_{2m}`$, every $`P_{2m}`$ is even, so $`\mathop{\mathrm{odd}}(P_{2m}) \le P_{2m}/2`$. Because $`n`$ is odd and divides $`P_{2l} P_{2l+2}`$ with $`\gcd(P_{2l}, P_{2l+2}) = 2`$, we have $`n = uv`$ where $`u = \gcd(n, P_{2l})`$ and $`v = \gcd(n, P_{2l+2})`$. Since $`u`$ and $`v`$ are odd divisors of $`P_{2j} P_{2j+2}`$ and $`\gcd(P_{2j}, P_{2j+2}) = 2`$, we decompose $`u = u_1 u_2`$ and $`v = v_1 v_2`$, where

```math
u_1 = \gcd(u, P_{2j}), \quad u_2 = \gcd(u, P_{2j+2}), \quad v_1 = \gcd(v, P_{2j}), \quad v_2 = \gcd(v, P_{2j+2}).
```

By (3), $`u_1`$ is an odd divisor of $`\gcd(P_{2l}, P_{2j}) = P_{2g_1}`$, so $`u_1 \le \mathop{\mathrm{odd}}(P_{2g_1}) \le P_{2g_1}/2`$; analogously for $`u_2, v_1, v_2`$. Since $`P_{2g} = (\beta^g - \beta^{-g})/(2\sqrt{2}) < \beta^g/(2\sqrt{2})`$, we obtain

```math
n = u_1 u_2 v_1 v_2 \le \frac{P_{2g_1} P_{2g_2} P_{2g_3} P_{2g_4}}{16} < \frac{\beta^{g_1+g_2+g_3+g_4}}{16 \cdot (2\sqrt{2})^4} = \frac{\beta^{g_1+g_2+g_3+g_4}}{1024}. \quad \square
```

---

## 4. Simultaneous Rational Approximations

Define

```math
M := 16nc' + 1 = (T')^2, \qquad x := \frac{1}{M}, \qquad q := p T' X', \qquad p_1 := 4n Z', \qquad p_2 := p S' Y',
```

```math
\theta_1 := \sqrt{1 - x} = \frac{\sqrt{16nc'}}{T'}, \qquad \theta_2 := \sqrt{1 + x} = \frac{\sqrt{2} S'}{T'}, \qquad \delta_1 := \theta_1 - \frac{p_1}{q}, \qquad \delta_2 := \theta_2 - \frac{p_2}{q}.
```

Note that since $`l \ge 1`$, $`T' = Q_{2l+1} \ge Q_3 = 7`$, so $`M \ge 49`$ and $`nc' = A_l/8 \ge 3`$ always. Also $`8n < p^2 = 8n + 1 \le 9n`$.

**Lemma 4.1 (Exact approximation errors).** *For all $`1 \le l < j`$:*
1. $`\delta_1 = \dfrac{16n(p^2 c' - n)}{q^2 (\theta_1 + p_1/q)} > 0`$ *and* $`\delta_2 = \dfrac{p^2 (S')^2}{q^2 (\theta_2 + p_2/q)} > 0`$.
2. $`p_2/q > 1`$, *hence* $`\theta_2 + p_2/q > 2`$ *and* $`\delta_2 < \dfrac{p^2(8nc' + 1)}{2q^2}`$.
3. *For all $`l \ge 1`$ ($`M \ge 49`$),*
   

```math
\delta_1 + \delta_2 < \frac{0.77\, p^2 M}{q^2}.
```

4. *For all $`l \ge 5`$ (where $`nc' \ge A_5/8 = 4{,}119{,}885`$ and $`M \ge 65{,}918{,}161`$):*
   - $`\dfrac{8n(p^2 c' - n)}{q^2} < \delta_1 < \dfrac{8.000001\, n(p^2 c' - n)}{q^2}`$,
   - $`\dfrac{p^2(8nc' + 1)}{2.0000001\, q^2} < \delta_2 < \dfrac{p^2(8nc' + 1)}{2 q^2} < \dfrac{4.000001\, n p^2 c'}{q^2}`$,
   - $`\delta_1 > 1.74\, \delta_2`$, $`\quad 0 < \delta_1 - \delta_2 < \dfrac{4.000002\, n p^2 c'}{q^2}`$, $`\quad \delta_1 + \delta_2 < \dfrac{12.000002\, n p^2 c'}{q^2}`$.

*Proof.*
(1) Using (1) directly:

```math
\theta_1^2 - \left(\frac{p_1}{q}\right)^2 = \frac{16nc'}{(T')^2} - \frac{16n^2 (Z')^2}{p^2 (T')^2 (X')^2} = \frac{16n\big(p^2 c' (8nd'+1) - n(8p^2 c' d'+1)\big)}{q^2} = \frac{16n(p^2 c' - n)}{q^2} > 0,
```

since $`p^2 c' \ge 8n + 1 > n`$. Likewise, using $`2(X')^2 - (Y')^2 = 1`$,

```math
\theta_2^2 - \left(\frac{p_2}{q}\right)^2 = \frac{2(S')^2}{(T')^2} - \frac{(S')^2 (Y')^2}{(T')^2 (X')^2} = \frac{(S')^2(2(X')^2 - (Y')^2)}{(T' X')^2} = \frac{p^2 (S')^2}{q^2} > 0.
```

(2) Since $`d' > c'`$,

```math
\left(\frac{p_2}{q}\right)^2 = \frac{(8nc'+1)(16nd'+1)}{(16nc'+1)(8nd'+1)} = \frac{128n^2 c' d' + 16nd' + 8nc' + 1}{128n^2 c' d' + 8nd' + 16nc' + 1} > 1,
```

so $`p_2/q > 1`$. Since also $`\theta_2 = \sqrt{1+x} > 1`$, we have $`\theta_2 + p_2/q > 2`$.

(3) Note $`q^2 = p^2 M (8nd'+1) > 128 n^2 p^2 c' d'`$, so $`\frac{16n(p^2 c' - n)}{q^2} < \frac{16 n p^2 c'}{128 n^2 p^2 c' d'} = \frac{1}{8nd'}`$. For $`l \ge 1`$, $`nc' \ge 3`$ and $`d' > 33.97 c'`$, so $`8nd' > 815`$ and $`M \ge 49`$. Thus $`\theta_1 \ge \sqrt{48/49} > 0.98974`$ and $`(p_1/q)^2 > 1 - 1/49 - 1/815 > 0.97836`$, giving $`p_1/q > 0.98912`$ and $`\theta_1 + p_1/q > 1.9788`$. Hence

```math
\delta_1 < \frac{16}{1.9788} \frac{n p^2 c'}{q^2} < 8.086 \frac{n p^2 c'}{q^2}, \qquad \delta_2 < \frac{p^2 (8nc'+1)}{2q^2} \le \frac{25}{6} \frac{n p^2 c'}{q^2} < 4.167 \frac{n p^2 c'}{q^2}.
```

Summing gives $`\delta_1 + \delta_2 < 12.253 \frac{n p^2 c'}{q^2} < \frac{12.253}{16} \frac{p^2 M}{q^2} < \frac{0.77\, p^2 M}{q^2}`$.

(4) For $`l \ge 5`$, $`nc' \ge 4{,}119{,}885`$, $`M \ge 65{,}918{,}161`$, and $`8nd' > 1.11 \times 10^9`$. Therefore $`1.9999999 < \theta_1 + p_1/q < 2`$ and $`2 < \theta_2 + p_2/q < 2.0000001`$, yielding the displayed bounds on $`\delta_1`$ and $`\delta_2`$. Furthermore, since $`p^2 c' - n \ge \frac{7}{8} p^2 c'`$ (as $`p^2 > 8n, c' \ge 1`$) and $`8nc' + 1 < 8.000001\, nc'`$,

```math
\frac{\delta_1}{\delta_2} > \frac{16n(p^2 c' - n)}{p^2(8nc' + 1)} > \frac{14}{8.000001} > 1.74.
```

Finally, $`\delta_1 - \delta_2 < \frac{8.000001\, n p^2 c' - \frac{8}{2.0000001} n p^2 c'}{q^2} < \frac{4.000002\, n p^2 c'}{q^2}`$, and $`\delta_1 + \delta_2 < \frac{12.000002\, n p^2 c'}{q^2}`$. $`\square`$

---

## 5. Self-Contained Rickert Hypergeometric Bound

*(Notation note: throughout Section 5 and in Corollary 5.2 / Step 6 below, $`k \ge 1`$ denotes the Rickert Padé approximation order, independent of the odd integer parameter in Conjecture 1.3.)*

For any integer $`M \ge 49`$, set

```math
A_M := \frac{1}{2}\sqrt{\frac{1 + 1.43/M}{1 - 1/M}}, \qquad B_M := \frac{27}{128(1 - 1/M)},
```

```math
c_{1, M} := 12\sqrt{3}\left(1 + \frac{1.43}{M}\right), \qquad c_{2, M} := \frac{32}{27(1 - 1/M^2)}.
```

Note that for all $`M \ge 49`$, $`c_{1, M} c_{2, M} \le c_{1, 49} c_{2, 49} < 25.4 < 49 \le M`$.

**Proposition 5.1 (Self-contained Rickert approximation theorem).** *Let $`k \ge 1`$ be an integer, $`M \ge 49`$, and $`x = 1/M`$. Set $`a_0 = 0, a_1 = -1, a_2 = 1`$. For $`i \in \{0, 1, 2\}`$, define*

```math
I_i(x) := \frac{1}{2\pi i} \oint_{\Gamma} \frac{(1 + xz)^{k + 1/2}}{(z - a_i) \big(z(z^2 - 1)\big)^k}\, dz,
```

*where $`\Gamma`$ is a positively oriented simple closed curve enclosing $`\{-1, 0, 1\}`$ inside $`\mathbb{C} \setminus (-\infty, -M]`$ (with the principal branch of $`(1 + xz)^{k+1/2}`$, positive on $`(-M, \infty)`$). Then:*
1. *For each $`i \in \{0, 1, 2\}`$, $`I_i(x) = p_{i0}(x) + p_{i1}(x)\sqrt{1 - x} + p_{i2}(x)\sqrt{1 + x}`$, where $`p_{ij}(x) \in \mathbb{Q}[x]`$ has $`\deg p_{ij} \le k`$ and $`2^{3k-1} p_{ij}(x) \in \mathbb{Z}[x]`$.*
2. *The $`3 \times 3`$ matrix $`\big(p_{ij}(x)\big)_{0 \le i,j \le 2}`$ is invertible: $`\det\big(p_{ij}(x)\big) = c_k x^{3k}`$ with $`c_k \ne 0`$.*
3. *Setting $`P_{ij} := 2^{3k-1} M^k p_{ij}(1/M) \in \mathbb{Z}`$, we have $`|P_{ij}| \le A_M (c_{1, M} M)^k`$ for all $`i \in \{0, 1, 2\}`$ and $`j \in \{1, 2\}`$.*
4. *For all $`i \in \{0, 1, 2\}`$, $`0 < -2^{3k-1} M^k I_i(1/M) \le B_M c_{2, M}^k M^{-2k}`$.*

*Proof.*
**(1) Polynomial representation and 2-adic integrality.** By Cauchy's residue theorem, $`I_i(x) = \sum_{j=0}^2 \mathop{\mathrm{Res}}_{z = a_j} F_i(z)`$, where $`F_i(z)`$ is the integrand. Around $`z = a_j`$, write $`z = a_j + w`$; the pole order is $`m := k + \delta_{i, j} \in \{k, k+1\}`$. Expanding

```math
(1 + xz)^{k + 1/2} = (1 + a_j x)^{1/2} \sum_{r = 0}^{\infty} \binom{k + 1/2}{r} (1 + a_j x)^{k - r} x^r w^r
```

and $`G_{ij}(w) := \prod_{l \ne j} (a_j - a_l + w)^{-(k + \delta_{i, l})} = \sum_{s=0}^\infty g_{ij, s} w^s`$, we obtain $`\mathop{\mathrm{Res}}_{z = a_j} F_i(z) = (1 + a_j x)^{1/2} p_{ij}(x)`$, where

```math
p_{ij}(x) = \sum_{r = 0}^{m - 1} \binom{k + 1/2}{r} g_{ij, m - 1 - r} (1 + a_j x)^{k - r} x^r.
```

Since $`r \le m - 1 \le k`$, every $`(1 + a_j x)^{k - r} x^r`$ lies in $`\mathbb{Z}[x]`$ of degree $`\le k`$.

For the denominator of $`\binom{k + 1/2}{r}`$, note that $`(1 + 4t)^{1/2} = 1 + 2\sum_{r \ge 1} (-1)^{r-1} \frac{1}{r}\binom{2r-2}{r-1} t^r \in 1 + 2t\mathbb{Z}[[t]]`$ (by integrality of Catalan numbers). Multiplying by $`(1 + 4t)^k \in 1 + 4t\mathbb{Z}[t]`$ shows that $`(1 + 4t)^{k + 1/2} = 1 + \sum_{r \ge 1} 4^r \binom{k+1/2}{r} t^r \in 1 + 2t\mathbb{Z}[[t]]`$, so $`2^{2r-1} \binom{k+1/2}{r} \in \mathbb{Z}`$ for every $`r \ge 1`$ (and $`\binom{k+1/2}{0} = 1`$).

For $`g_{ij, s}`$ with $`s = m - 1 - r`$:
- If $`j = 0`$, then $`a_0 - a_1 = 1`$ and $`a_0 - a_2 = -1`$, so $`G_{i0}(w) \in \mathbb{Z}[[w]]`$ and $`g_{i0, s} \in \mathbb{Z}`$. Since $`2r - 1 \le 2k - 1 \le 3k - 1`$, $`2^{3k-1} p_{i0}(x) \in \mathbb{Z}[x]`$.
- If $`j \in \{1, 2\}`$, then $`a_j - a_0 = \pm 1`$ contributes a unit in $`\mathbb{Z}[[w]]`$, while $`a_j - a_{3-j} = \pm 2`$ has exponent $`e = k + \delta_{i, 3-j}`$. In $`(\pm 2 + w)^{-e} = (\pm 2)^{-e} \sum_{t \ge 0} \binom{-e}{t} (\pm 2)^{-t} w^t`$, the coefficient of $`w^t`$ ($`t \le s`$) lies in $`2^{-(e+s)}\mathbb{Z}`$. Since $`\delta_{i, j} + \delta_{i, 3-j} \le 1`$, we have $`e + s = (k + \delta_{i, 3-j}) + (k + \delta_{i, j} - 1 - r) \le 2k - r`$. If $`r = 0`$, $`e + s \le 2k \le 3k - 1`$ (for $`k \ge 1`$); if $`r \ge 1`$, the combined power of $`2`$ in the denominator is at most $`(2r - 1) + (2k - r) = 2k + r - 1 \le 3k - 1`$. Thus $`2^{3k-1} p_{ij}(x) \in \mathbb{Z}[x]`$ in all cases.

**(4) Branch-cut integral representation and bound.** (We prove (4) before (2) since (2) uses its leading term.) Because $`|F_i(z)| = O(|z|^{-2k-1/2})`$ as $`|z| \to \infty`$ (with $`-2k - 1/2 \le -5/2`$) and $`|1 + xz|^{k+1/2} \to 0`$ as $`z \to -M`$, we deform $`\Gamma`$ outward to a clockwise loop around the branch cut $`(-\infty, -M]`$. On the top edge $`z = -t + i0^+`$ ($`t > M`$), $`(1 + xz)^{k+1/2} = i(-1)^k (xt - 1)^{k+1/2}`$, and on the bottom edge $`z = -t - i0^+`$, $`(1 + xz)^{k+1/2} = -i(-1)^k (xt - 1)^{k+1/2}`$, while $`(z - a_i)(z(z^2 - 1))^k = -(-1)^k (t + a_i)(t(t^2 - 1))^k`$. Subtracting bottom from top and dividing by $`2\pi i`$ yields

```math
I_i(x) = -\frac{1}{\pi} \int_M^{\infty} \frac{(xt - 1)^{k + 1/2}}{(t + a_i)\big(t(t^2 - 1)\big)^k}\, dt.
```

Substituting $`t = 1/(xu)`$ ($`u \in (0, 1)`$, $`dt = -du/(xu^2)`$) gives

```math
I_i(x) = -\frac{x^{3k}}{\pi} \int_0^1 \frac{u^{2k - 3/2} (1 - u)^{k + 1/2}}{(1 + a_i xu)(1 - x^2 u^2)^k}\, du. \tag{3}
```

Clearly $`I_i(x) < 0`$. On $`u \in (0, 1)`$, we have $`1 + a_i xu \ge 1 - x`$, $`1 - x^2 u^2 \ge 1 - x^2`$, and $`u^2(1 - u) \le \frac{4}{27}`$ (maximized at $`u = 2/3`$). Writing $`u^{2k-3/2}(1-u)^{k+1/2} = \big(u^2(1-u)\big)^{k-1} u^{1/2}(1-u)^{3/2}`$ and using $`\int_0^1 u^{1/2}(1-u)^{3/2}\,du = \frac{\Gamma(3/2)\Gamma(5/2)}{\Gamma(4)} = \frac{\pi}{16}`$, we obtain

```math
0 < -I_i(x) \le \frac{x^{3k}}{\pi (1 - x)(1 - x^2)^k} \left(\frac{4}{27}\right)^{k - 1} \frac{\pi}{16} = \frac{27}{64(1 - x)} \left(\frac{4}{27(1 - x^2)}\right)^k x^{3k}.
```

Multiplying by $`2^{3k-1} M^k = \frac{1}{2} 8^k x^{-k}`$ proves (4).

**(2) Non-vanishing determinant.** Let $`\Delta(x) := \det\big(p_{ij}(x)\big)_{0 \le i,j \le 2}`$. Each entry has degree $`\le k`$, so $`\Delta(x)`$ is a polynomial of degree $`\le 3k`$. Adding $`\sqrt{1-x}`$ times column $`1`$ and $`\sqrt{1+x}`$ times column $`2`$ to column $`0`$ leaves $`\Delta(x)`$ unchanged and replaces column $`0`$ by $`(I_0(x), I_1(x), I_2(x))^T`$. By (3), as $`x \to 0^+`$, $`I_i(x) = \alpha_k x^{3k} + O(x^{3k+1})`$ with $`\alpha_k := -\frac{1}{\pi}\int_0^1 u^{2k-3/2}(1-u)^{k+1/2}\,du < 0`$ independent of $`i`$. Hence $`\Delta(x) = O(x^{3k})`$, so $`\Delta(x) = c_k x^{3k}`$ where $`c_k = \alpha_k D_0`$ and

```math
D_0 := \det \begin{pmatrix} 1 & p_{01}(0) & p_{02}(0) \\ 1 & p_{11}(0) & p_{12}(0) \\ 1 & p_{21}(0) & p_{22}(0) \end{pmatrix}.
```

Here $`p_{ij}(0) = \mathop{\mathrm{Res}}_{z = a_j} \frac{1}{(z - a_i)(z(z^2 - 1))^k}`$, and $`\sum_{j=0}^2 p_{ij}(0) = 0`$ (sum of residues on $`\mathbb{P}^1`$). Substituting $`z = -w`$ yields $`p_{02}(0) = (-1)^k p_{01}(0)`$, $`p_{22}(0) = (-1)^k p_{11}(0)`$, and $`p_{21}(0) = (-1)^k p_{12}(0)`$. Write $`a := p_{01}(0)`$, $`b := p_{11}(0)`$, $`c := p_{12}(0)`$.

- *If $`k = 2m`$ is even:* $`D_0 = \det\begin{pmatrix} 1 & a & a \\ 1 & b & c \\ 1 & c & b \end{pmatrix} = (b - c)(b + c - 2a)`$.
  - $`-2a = p_{00}(0) = \mathop{\mathrm{Res}}_{z=0} \frac{1}{z^{2m+1}(1-z^2)^{2m}} = \binom{3m-1}{m} > 0`$.
  - $`b + c = -p_{10}(0) = -\mathop{\mathrm{Res}}_{z=0} \frac{1}{(1+z)z^{2m}(1-z^2)^{2m}} = \sum_{r=0}^{m-1} \binom{2m+r-1}{r} = \binom{3m-1}{m-1} > 0`$.
  - $`b - c = p_{11}(0) - p_{21}(0) = \mathop{\mathrm{Res}}_{z=-1} \left(\frac{1}{z+1} - \frac{1}{z-1}\right)\frac{1}{z^{2m}(z^2-1)^{2m}} = \mathop{\mathrm{Res}}_{z=-1}\frac{-2}{z^{2m}(z^2-1)^{2m+1}}`$. Setting $`z = -1 + w`$ gives $`\frac{1}{2^{2m} w^{2m+1}} (1-w)^{-2m}(1-w/2)^{-(2m+1)}`$, whose residue at $`w = 0`$ is strictly positive (all Taylor coefficients are positive).
  Thus $`D_0 > 0`$.
- *If $`k = 2m+1`$ is odd:* $`D_0 = \det\begin{pmatrix} 1 & a & -a \\ 1 & b & c \\ 1 & -c & -b \end{pmatrix} = (b + c)\big(2a - (b - c)\big)`$.
  - $`b + c = -p_{10}(0) = \mathop{\mathrm{Res}}_{z=0}\frac{1}{(1+z)z^{2m+1}(1-z^2)^{2m+1}} = \sum_{r=0}^m \binom{2m+r}{r} = \binom{3m+1}{m} > 0`$.
  - $`b - c = p_{11}(0) + p_{21}(0) = \mathop{\mathrm{Res}}_{z=-1} \frac{2}{z^{k-1}(z^2-1)^{k+1}}`$. Setting $`z = -1 + w`$ (with $`k-1, k+1`$ even) gives $`\frac{1}{2^k w^{k+1}} (1-w)^{-(k-1)}(1-w/2)^{-(k+1)}`$, whose residue at $`w=0`$ is strictly positive.
  - $`-a = -p_{01}(0) = -\mathop{\mathrm{Res}}_{z=-1}\frac{1}{z^{k+1}(z^2-1)^k}`$. Setting $`z = -1 + w`$ ($`k+1`$ even, $`k`$ odd) gives $`\frac{1}{2^k w^k}(1-w)^{-(k+1)}(1-w/2)^{-k}`$, whose residue at $`w=0`$ is strictly positive, so $`a < 0`$.
  Thus $`2a - (b - c) < 0`$ and $`D_0 < 0`$.

In both parities $`D_0 \ne 0`$, hence $`c_k = \alpha_k D_0 \ne 0`$.

**(3) Cauchy bound on $`|P_{ij}|`$.** For $`j \in \{1, 2\}`$ ($`a_j = \pm 1`$), take the positively oriented circle $`C_j := \{z \in \mathbb{C} : |z - a_j| = r_1\}`$ with $`r_1 := 1 - \frac{1}{\sqrt{3}} \approx 0.42265`$. Since $`r_1 < 1`$ and $`M \ge 49`$, $`C_j`$ encloses only the pole $`a_j`$ and avoids $`(-\infty, -M]`$, so

```math
p_{ij}(x) = \frac{(1 + a_j x)^{-1/2}}{2\pi i} \oint_{C_j} \frac{(1 + xz)^{k + 1/2}}{(z - a_i)\big(z(z^2 - 1)\big)^k}\, dz.
```

On $`C_j`$:
- $`|z - a_j| = r_1`$, $`|z| \ge 1 - r_1 = \frac{1}{\sqrt{3}}`$, and $`|z + a_j| \ge 2 - r_1 = 1 + \frac{1}{\sqrt{3}}`$, so $`|z(z^2 - 1)| \ge r_1(1 - r_1)(2 - r_1) = \frac{2}{3\sqrt{3}}`$.
- $`|z - a_i| \ge \min(r_1, 1 - r_1, 2 - r_1) = r_1`$ for every $`i \in \{0, 1, 2\}`$.
- $`|1 + xz| \le 1 + (1 + r_1)x < 1 + 1.43x`$ (since $`1 + r_1 = 2 - \frac{1}{\sqrt{3}} < 1.423`$), and $`|(1 + a_j x)^{-1/2}| \le (1 - x)^{-1/2}`$.

Since $`\frac{1}{2\pi}\oint_{C_j} \frac{|dz|}{|z - a_i|} \le \frac{2\pi r_1}{2\pi r_1} = 1`$, we obtain

```math
|p_{ij}(x)| \le \sqrt{\frac{1 + 1.43x}{1 - x}} \left(\frac{3\sqrt{3}}{2}(1 + 1.43x)\right)^k.
```

Multiplying by $`2^{3k-1} M^k = \frac{1}{2}(8M)^k`$ gives $`|P_{ij}| \le A_M (c_{1, M} M)^k`$. $`\square`$

**Corollary 5.2 (Rickert upper bound on $`q`$).** *Suppose $`(n, c', d')`$ satisfies (1) with $`M = 16nc' + 1 \ge 49`$. For each $`k \ge 1`$, define*

```math
q_{\mathrm{low}}(k) := 1.54\, A_M p^2 c_{1, M}^k M^{k+1}, \qquad q_{\mathrm{hi}}(k) := \frac{1}{2 B_M} c_{2, M}^{-k} M^{2k}.
```

*If $`k_0 \ge 1`$ is an integer satisfying*

```math
\frac{M^{k_0 - 2}}{(c_{1, M} c_{2, M})^{k_0}} > 3.08\, A_M B_M c_{1, M} p^2, \tag{4}
```

*then $`q \le q_{\mathrm{low}}(k_0)`$.*

*Proof.* For any $`k \ge 1`$, the integer matrix $`(P_{ij})`$ of Proposition 5.1 is invertible by Proposition 5.1(2). Since $`(q, p_1, p_2) \ne (0, 0, 0)`$, there exists $`i \in \{0, 1, 2\}`$ such that $`L_i := P_{i0} q + P_{i1} p_1 + P_{i2} p_2 \in \mathbb{Z} \setminus \{0\}`$, so $`|L_i| \ge 1`$. Substituting $`p_1 = q(\theta_1 - \delta_1)`$ and $`p_2 = q(\theta_2 - \delta_2)`$ gives

```math
L_i = 2^{3k-1} M^k q I_i(1/M) - q(P_{i1} \delta_1 + P_{i2} \delta_2).
```

By Proposition 5.1(3)–(4) and Lemma 4.1(3),

```math
1 \le |L_i| \le B_M c_{2, M}^k M^{-2k} q + A_M (c_{1, M} M)^k \frac{0.77\, p^2 M}{q} = \frac{q}{2 q_{\mathrm{hi}}(k)} + \frac{q_{\mathrm{low}}(k)}{2q}.
```

Hence $`q`$ cannot lie in the open interval $`\big(q_{\mathrm{low}}(k),\, q_{\mathrm{hi}}(k)\big)`$.

Now assume (4) holds for $`k_0`$. Observe that (4) is equivalent to $`q_{\mathrm{low}}(k_0 + 1) < q_{\mathrm{hi}}(k_0)`$. Since $`M \ge 49 > 25.4 > c_{1, M} c_{2, M}`$, the ratio $`q_{\mathrm{hi}}(k)/q_{\mathrm{low}}(k+1) \propto (M / (c_{1,M} c_{2,M}))^k`$ is strictly increasing in $`k`$, so $`q_{\mathrm{low}}(k) < q_{\mathrm{low}}(k+1) < q_{\mathrm{hi}}(k)`$ for all $`k \ge k_0`$, and $`q_{\mathrm{low}}(k) \to \infty`$ as $`k \to \infty`$. If $`q > q_{\mathrm{low}}(k_0)`$, taking the largest $`k \ge k_0`$ with $`q_{\mathrm{low}}(k) < q`$ yields $`q \in \big(q_{\mathrm{low}}(k),\, q_{\mathrm{low}}(k+1)\big] \subset \big(q_{\mathrm{low}}(k),\, q_{\mathrm{hi}}(k)\big)`$, contradiction. Therefore $`q \le q_{\mathrm{low}}(k_0)`$. $`\square`$

---

## 6. Complete Resolution of the Small Cases $`l \in \{1, 2, 3, 4\}`$

Suppose $`l \in \{1, 2, 3, 4\}`$. Since $`n = (p^2 - 1)/8`$ divides $`A_l/8`$ with $`p \equiv 3, 5 \pmod 8`$ prime, factoring the four integers

```math
A_1/8 = 3, \qquad A_2/8 = 105 = 3\cdot 5\cdot 7, \qquad A_3/8 = 3570 = 2\cdot 3\cdot 5\cdot 7\cdot 17, \qquad A_4/8 = 121278 = 2\cdot 3\cdot 17\cdot 29\cdot 41
```

enumerates **all** valid tuples $`(l, p, n, c')`$: there are exactly **14** such tuples. For each tuple, Corollary 5.2 gives an explicit integer $`k_0`$ satisfying (4) and hence $`q \le q_{\mathrm{low}}(k_0)`$. Since $`q^2 = p^2 M (8nd' + 1) > p^2 M A_j`$, this forces $`A_j < q_{\mathrm{low}}(k_0)^2 / (p^2 M)`$, giving an explicit integer upper bound $`j \le j_{\max}`$:

| $`l`$ | $`p`$ | $`n`$ | $`c'`$ | $`M`$ | $`k_0`$ | $`j_{\max}`$ | Candidate $`j \in (l, j_{\max}]`$ with $`8n \mid A_j`$ | Solutions |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 3 | 1 | 3 | 49 | 19 | 76 | 75 | 0 |
| 1 | 5 | 3 | 1 | 49 | 20 | 80 | 79 | 0 |
| 2 | 3 | 1 | 105 | 1681 | 5 | 32 | 30 | 0 |
| 2 | 5 | 3 | 35 | 1681 | 5 | 32 | 30 | 0 |
| 2 | 11 | 15 | 7 | 1681 | 6 | 39 | 25 | 0 |
| 2 | 13 | 21 | 5 | 1681 | 6 | 39 | 25 | 0 |
| 2 | 29 | 105 | 1 | 1681 | 6 | 39 | 25 | 0 |
| 3 | 3 | 1 | 3570 | 57121 | 4 | 35 | 32 | 0 |
| 3 | 5 | 3 | 1190 | 57121 | 4 | 35 | 32 | 0 |
| 3 | 11 | 15 | 238 | 57121 | 4 | 36 | 22 | 0 |
| 3 | 13 | 21 | 170 | 57121 | 4 | 36 | 22 | 0 |
| 3 | 29 | 105 | 34 | 57121 | 4 | 36 | 22 | 0 |
| 4 | 3 | 1 | 121278 | 1940449 | 3 | 34 | 30 | 0 |
| 4 | 5 | 3 | 40426 | 1940449 | 4 | 44 | 40 | 0 |

Testing all 489 candidate pairs $`(c, d)`$ in exact integer arithmetic (verified by `verify.py`) confirms that $`8cd + p^2`$ is never a perfect square. Hence **no solution exists with* $`l \in \{1, 2, 3, 4\}`$*.

---

## 7. Explicit Padé Forms and Rickert Overlap for All $`l \ge 5`$

From now on, assume $`l \ge 5`$. Then $`P_{2l+1} \ge P_{11} = 5741`$, so:

```math
nc' = \frac{A_l}{8} \ge \frac{5741^2 - 1}{8} = 4{,}119{,}885, \qquad M = 16nc' + 1 \ge 65{,}918{,}161, \qquad 8nd' > 33.97 \cdot 8nc' > 1.11 \times 10^9.
```

In particular, $`16nc' < M < 16.0000003\, nc'`$, $`8nd' < (X')^2 < 8.00000001\, nd'`$, and $`p X' = \sqrt{8n+1}\sqrt{8nd'+1} < \sqrt{72.0000001}\, n\sqrt{d'}`$.

### 7.1. Five Explicit Padé Linear Forms

Consider the following five functions of $`x \in (0, 1)`$:
\begin{align*}
f_0(x) &:= -2 + \sqrt{1 - x} + \sqrt{1 + x}, \\
g_1(x) &:= -x - \sqrt{1 - x} + \sqrt{1 + x}, \\
f_1(x) &:= -4x + (-2 + x)\sqrt{1 - x} + (2 + x)\sqrt{1 + x}, \\
f_2(x) &:= (-64 - 40x^2) + (32 - 34x + 7x^2)\sqrt{1 - x} + (32 + 34x + 7x^2)\sqrt{1 + x}, \\
f_3(x) &:= (-512x - 80x^3) + (-120 + 196x - 92x^2 + 11x^3)\sqrt{1 - x} + (120 + 196x + 92x^2 + 11x^3)\sqrt{1 + x}.
\end{align*}

**Lemma 7.1 (Exact Taylor expansions, signs, and remainder bounds).** *For all $`x \in (0, 1/65918161]`$:*
1. $`f_0(x) = \sum_{m=1}^{\infty} 2\binom{1/2}{2m} x^{2m}`$, *and* $`0 < -f_0(x) < 0.250001\, x^2`$.
2. $`g_1(x) = \sum_{m=1}^{\infty} 2\binom{1/2}{2m+1} x^{2m+1}`$, *and* $`0 < g_1(x) < 0.125001\, x^3`$.
3. $`f_1(x) = \sum_{m=2}^{\infty} \frac{4(2m-2)}{4m-1}\binom{1/2}{2m+1} x^{2m+1}`$, *and* $`0 < f_1(x) < 0.031251\, x^5`$.
4. $`f_2(x) = \sum_{m=4}^{\infty} \frac{40(2m-4)(2m-6)}{(4m-3)(4m-5)}\binom{1/2}{2m} x^{2m}`$, *and* $`0 < -f_2(x) < 0.02930\, x^8`$.
5. $`f_3(x) = \sum_{m=5}^{\infty} \frac{80(2m-4)(2m-6)(2m-8)}{(4m-1)(4m-3)(4m-5)}\binom{1/2}{2m+1} x^{2m+1}`$, *and* $`0 < f_3(x) < 0.00635\, x^{11}`$.

*Proof.* Using $`\sqrt{1 + x} + \sqrt{1 - x} = 2\sum_{m=0}^\infty \binom{1/2}{2m} x^{2m}`$ and $`\sqrt{1 + x} - \sqrt{1 - x} = 2\sum_{m=0}^\infty \binom{1/2}{2m+1} x^{2m+1}`$, parts (1) and (2) are immediate. For (3)–(5), use the binomial recurrence $`\binom{1/2}{r-1} = -\frac{2r}{2r-3}\binom{1/2}{r}`$ and its iterates:
- For $`f_1(x)`$ (odd $`r \ge 3`$): the coefficient of $`x^r`$ is $`2\big(2\binom{1/2}{r} + \binom{1/2}{r-1}\big) = \frac{4(r-3)}{2r-3}\binom{1/2}{r}`$, which vanishes at $`r = 3`$ and is strictly positive for all odd $`r \ge 5`$ (since $`\binom{1/2}{r} > 0`$ for odd $`r \ge 1`$).
- For $`f_2(x)`$ (even $`r \ge 4`$): the coefficient of $`x^r`$ is
  

```math
2\left(32\binom{1/2}{r} + 34\binom{1/2}{r-1} + 7\binom{1/2}{r-2}\right) = \frac{40(r-4)(r-6)}{(2r-3)(2r-5)}\binom{1/2}{r},
```

  which vanishes at $`r = 4, 6`$ and is strictly negative for all even $`r \ge 8`$ (since $`\binom{1/2}{r} < 0`$ for even $`r \ge 2`$). The constant and $`x^2`$ terms cancel directly: $`-64 + 64 = 0`$ and $`-40 + 2(32(-\frac{1}{8}) + 34(\frac{1}{2}) + 7(1)) = -40 + 40 = 0`$.
- For $`f_3(x)`$ (odd $`r \ge 5`$): the coefficient of $`x^r`$ is
  

```math
2\left(120\binom{1/2}{r} + 196\binom{1/2}{r-1} + 92\binom{1/2}{r-2} + 11\binom{1/2}{r-3}\right) = \frac{80(r-5)(r-7)(r-9)}{(2r-3)(2r-5)(2r-7)}\binom{1/2}{r},
```

  which vanishes at $`r = 5, 7, 9`$ and is strictly positive for all odd $`r \ge 11`$; direct check confirms cancellation at $`r = 1, 3`$.

For the numerical upper bounds, note that for all $`r`$ in the summation range, the rational prefactor equals $`2`$ in (1)–(2), is strictly below $`2`$ in (3), and is strictly below $`10`$ in (4)–(5) (since $`2r - 3 > 2(r-4)`$, $`2r - 5 > 2(r-6)`$, and similarly for $`f_3`$), while $`|\binom{1/2}{r}|`$ decreases with $`r`$. Bounding the tail by a geometric series with ratio $`x^2 \le 65918161^{-2} < 3 \times 10^{-16}`$ yields all five bounds immediately from the leading coefficients $`\frac{1}{4}`$, $`\frac{1}{8}`$, $`\frac{1}{32}`$, $`\frac{15}{512} = 0.029296875`$, and $`\frac{13}{2048} = 0.00634765625`$. $`\square`$

### 7.2. Elimination of Five Overlapping Intervals

We now evaluate the five corresponding integer linear forms at $`x = 1/M`$ and substitute $`\theta_1 = p_1/q + \delta_1`$, $`\theta_2 = p_2/q + \delta_2`$. For every form of type $`\alpha \sqrt{d'} + \beta / \sqrt{d'}`$ ($`\alpha, \beta > 0`$), strict convexity in $`\sqrt{d'}`$ implies its maximum on a closed interval is attained at one of the two endpoints.

**Step 1 (Form $`I_0`$): rules out $`c' < d' \le 180\, n^2 (c')^3`$.**
Define the integer

```math
I_0 := 2q - p_1 - p_2 = 2p T' X' - 4n Z' - p S' Y' = q\big(-f_0(x)\big) + q(\delta_1 + \delta_2).
```

By Lemmas 4.1 and 7.1, $`I_0 > 0`$. Reducing $`2I_0`$ modulo $`p`$ and using $`8n = p^2 - 1 \equiv -1 \pmod p`$ together with $`(Z')^2 = 8p^2 c' d' + 1 \equiv 1 \pmod p`$ gives

```math
2I_0 = 4p T' X' - 2p S' Y' - 8n Z' \equiv Z' \equiv \pm 1 \pmod p.
```

Since $`2I_0`$ is a positive even integer and $`p`$ is an odd prime, we must have $`2I_0 \ge p - 1`$, hence

```math
I_0 \ge \frac{p - 1}{2} \ge \frac{p}{3} \qquad (\text{for all } p \ge 3).
```

On the other hand, by Lemmas 3.2(2), 4.1(4), and 7.1(1), for $`c' < d' \le 180\, n^2 (c')^3`$:

```math
I_0 < 0.250001\, \frac{p X'}{M^{3/2}} + \frac{12.000002\, n p^2 c'}{p \sqrt{16nc' \cdot 8nd'}} < \left(\frac{0.250001\sqrt{8.00000001}}{64}\sqrt{180} + \frac{12.000002}{\sqrt{128 \cdot 33.9705}}\right) p < 0.3303\, p < \frac{p}{3},
```

a contradiction. Thus $`d' > 180\, n^2 (c')^3`$.

**Step 2 (Form $`J_1`$): rules out $`180\, n^2 (c')^3 \le d' \le 200000\, n^2 (c')^4`$.**
Because $`M = (T')^2`$ is a perfect square, multiplying $`g_1(1/M)`$ by $`T' q = p M X'`$ clears the denominator $`M`$ at a cost of only $`T' = \sqrt{M}`$, yielding the integer

```math
J_1 := -p X' - 4n T' Z' + p S' T' Y' = T' q \big(g_1(x) + \delta_1 - \delta_2\big).
```

By Lemmas 4.1(4) and 7.1(2), $`J_1 > 0`$. Since $`p, X', S', T', Y'`$ are all odd and $`4n T' Z'`$ is even, $`J_1 \equiv -1 - 0 + 1 \equiv 0 \pmod 2`$, so $`J_1 \ge 2`$.
On the other hand, using $`T' q = p M X'`$, $`p X' < \sqrt{72.0000001}\, n\sqrt{d'}`$, and $`p/X' < \sqrt{9/8}/\sqrt{d'}`$,

```math
J_1 < 0.125001\, \frac{p X'}{M^2} + 4.000002\, \frac{n p c'}{X'} < 0.004144\, \frac{\sqrt{d'}}{n(c')^2} + 4.2427\, \frac{nc'}{\sqrt{d'}}.
```

At $`d' = 180\, n^2 (c')^3`$ (using $`c' \ge 1`$), the right-hand side is at most $`0.004144\sqrt{180} + 4.2427/\sqrt{180} < 0.372 < 2`$. At $`d' = 200000\, n^2 (c')^4`$, it is at most $`0.004144\sqrt{200000} + 4.2427/\sqrt{200000} < 1.863 < 2`$. By convexity in $`\sqrt{d'}`$, $`J_1 < 2`$ throughout $`[180\, n^2 (c')^3,\, 200000\, n^2 (c')^4]`$, contradiction. Thus $`d' > 200000\, n^2 (c')^4`$.

**Step 3 (Form $`I_1`$): rules out $`1200\, n^3 (c')^3 \le d' \le 3.5 \times 10^9\, n^5 (c')^7`$.**
Define the integer

```math
I_1 := -4q + (-2M + 1) p_1 + (2M + 1) p_2 = M q \big(f_1(x) + (2 - x)\delta_1 - (2 + x)\delta_2\big).
```

Since $`\delta_1 > 1.74\delta_2`$ and $`x < 10^{-7}`$, we have $`0 < (2 - x)\delta_1 - (2 + x)\delta_2 = 2(\delta_1 - \delta_2) - x(\delta_1 + \delta_2) < 2(\delta_1 - \delta_2)`$. Together with $`f_1(x) > 0`$, this gives $`I_1 \ge 1`$.
Meanwhile,

```math
I_1 < 0.031251\, \frac{p X'}{M^{7/2}} + 8.000004\, \frac{M^{1/2} n p c'}{X'} < 1.6186 \times 10^{-5}\, \frac{\sqrt{d'}}{n^{5/2}(c')^{7/2}} + 33.942\, \frac{n^{3/2}(c')^{3/2}}{\sqrt{d'}}.
```

At $`d' = 1200\, n^3 (c')^3`$, since $`n(c')^2 \ge nc' \ge 4119885`$, the right-hand side is at most $`1.6186\times 10^{-5}\sqrt{1200}/4119885 + 33.942/\sqrt{1200} < 0.980 < 1`$. At $`d' = 3.5 \times 10^9\, n^5 (c')^7`$, it is at most $`1.6186\times 10^{-5}\sqrt{3.5\times 10^9} + 33.942/(\sqrt{3.5\times 10^9}\cdot 4119885) < 0.958 < 1`$. By convexity, this interval is eliminated.

**Step 4 (Form $`I_2`$): rules out $`7.0 \times 10^8\, n^5 (c')^5 \le d' \le 2.5 \times 10^{14}\, n^9 (c')^{11}`$.**
Define the integer

```math
I_2 := (-64M^2 - 40)q + (32M^2 - 34M + 7) p_1 + (32M^2 + 34M + 7) p_2 = M^2 q\big(f_2(x) - (32 - 34x + 7x^2)\delta_1 - (32 + 34x + 7x^2)\delta_2\big).
```

Since $`f_2(x) < 0`$ and both polynomial coefficients exceed $`31 > 0`$, we have $`I_2 < 0`$, so $`|I_2| \ge 1`$. Moreover, $`(32 - 34x + 7x^2)\delta_1 + (32 + 34x + 7x^2)\delta_2 = 32(\delta_1 + \delta_2) - 34x(\delta_1 - \delta_2) + 7x^2(\delta_1 + \delta_2) < 32(\delta_1 + \delta_2)`$ (since $`\delta_1 - \delta_2 > 0.27(\delta_1 + \delta_2)`$ and $`x < 10^{-7}`$). Thus

```math
|I_2| < 0.02930\, \frac{p X'}{M^{11/2}} + 384.0001\, \frac{M^{3/2} n p c'}{X'} < 5.928 \times 10^{-8}\, \frac{\sqrt{d'}}{n^{9/2}(c')^{11/2}} + 26069.5\, \frac{n^{5/2}(c')^{5/2}}{\sqrt{d'}}.
```

At $`d' = 7.0 \times 10^8\, n^5 (c')^5`$ (using $`n^2(c')^3 \ge (nc')^2 \ge 4119885^2`$), the bound is $`< 0.986 < 1`$; at $`d' = 2.5 \times 10^{14}\, n^9 (c')^{11}`$, it is $`< 0.938 < 1`$. Since $`7.0 \times 10^8\, n^5 (c')^5 < 3.5 \times 10^9\, n^5 (c')^7`$ for all $`c' \ge 1`$, this interval overlaps Step 3.

**Step 5 (Form $`I_3`$): rules out $`2.8 \times 10^{11}\, n^7 (c')^7 \le d' \le 3.5 \times 10^{20}\, n^{13} (c')^{15}`$.**
Define the integer

```math
I_3 := (-512M^2 - 80)q + (-120M^3 + 196M^2 - 92M + 11) p_1 + (120M^3 + 196M^2 + 92M + 11) p_2
```

```math
= M^3 q \big(f_3(x) + (120 - 196x + 92x^2 - 11x^3)\delta_1 - (120 + 196x + 92x^2 + 11x^3)\delta_2\big).
```

Since $`\delta_1 > 1.74\delta_2`$ and $`x < 10^{-7}`$, the error bracket is strictly positive and satisfies $`120(\delta_1 - \delta_2) - 196x(\delta_1 + \delta_2) + 92x^2(\delta_1 - \delta_2) - 11x^3(\delta_1 + \delta_2) < 120(\delta_1 - \delta_2)`$. Together with $`f_3(x) > 0`$, this gives $`I_3 \ge 1`$. Meanwhile,

```math
I_3 < 0.00635\, \frac{p X'}{M^{15/2}} + 480.0003\, \frac{M^{5/2} n p c'}{X'} < 5.019 \times 10^{-11}\, \frac{\sqrt{d'}}{n^{13/2}(c')^{15/2}} + 521390\, \frac{n^{7/2}(c')^{7/2}}{\sqrt{d'}}.
```

At $`d' = 2.8 \times 10^{11}\, n^7 (c')^7`$ (using $`n^3(c')^4 \ge (nc')^3`$), the bound is $`< 0.986 < 1`$; at $`d' = 3.5 \times 10^{20}\, n^{13} (c')^{15}`$, it is $`< 0.939 < 1`$. Clearly $`2.8 \times 10^{11}\, n^7 (c')^7 < 2.5 \times 10^{14}\, n^9 (c')^{11}`$, overlapping Step 4.

**Step 6 (Rickert $`R_k`$ for all $`k \ge 4`$): rules out all $`d' \ge 1.6 \times 10^{21}\, n^9 (c')^9`$.**
For $`M \ge M_{\min} := 65{,}918{,}161`$, we have $`A_M < 0.500001`$, $`B_M < 0.210938`$, $`c_{1, M} < 20.78462`$, $`c_{2, M} < 1.18519`$, and $`c_{1, M} c_{2, M} < 24.6337`$. Testing condition (4) at $`k_0 = 4`$ (and using $`p^2/M = (8n+1)/(16nc'+1) \le 9/16`$):

```math
\frac{M}{(c_{1, M} c_{2, M})^4} \ge \frac{65{,}918{,}161}{(24.6337)^4} > 179.0 > 3.80 > 3.08\, A_M B_M c_{1, M} \cdot \frac{9}{16} \ge 3.08\, A_M B_M c_{1, M} \frac{p^2}{M}.
```

Thus Corollary 5.2 applies with $`k_0 = 4`$, forcing $`q \le q_{\mathrm{low}}(4) = 1.54\, A_M p^2 c_{1, M}^4 M^5`$. Since $`q^2 = p^2 M(8nd' + 1) > 8n p^2 (M - 1) d'`$ and $`p^2/(8n) \le 9/8`$, this yields

```math
d' < \frac{q_{\mathrm{low}}(4)^2}{8n p^2 (M - 1)} \le (1.54\, A_M c_{1, M}^4)^2 \cdot \frac{9}{8} \cdot \frac{M}{M - 1} \cdot M^9 < 1.60 \times 10^{21}\, n^9 (c')^9.
```

On the other hand, Step 5's right endpoint satisfies

```math
3.5 \times 10^{20}\, n^{13} (c')^{15} \ge 3.5 \times 10^{20}\, (nc')^4\, n^9 (c')^9 \ge 1.0 \times 10^{47}\, n^9 (c')^9 \gg 1.60 \times 10^{21}\, n^9 (c')^9.
```

Hence Steps 3–6 completely eliminate **all** $`d' \ge 1200\, n^3 (c')^3`$.

Combining Steps 1–6, any solution with $`l \ge 5`$ must lie in the narrow remaining gap (**Zone 2**):

```math
200000\, n^2 (c')^4 < d' < 1200\, n^3 (c')^3. \tag{5}
```

---

## 8. Elimination of Zone 2 via Pell Strong Divisibility

Assume $`l \ge 5`$ and (5) holds. Substitute $`c' = A_l/(8n)`$ and $`d' = A_j/(8n)`$ into both inequalities of (5):
- From $`200000\, n^2 (A_l/(8n))^4 < A_j/(8n)`$:
  

```math
n > \frac{200000}{512} \frac{A_l^4}{A_j} = 390.625\, \frac{A_l^4}{A_j}. \tag{6}
```

- From $`A_j/(8n) < 1200\, n^3 (A_l/(8n))^3`$:
  

```math
n > \frac{64}{1200} \frac{A_j}{A_l^3} = \frac{4}{75}\, \frac{A_j}{A_l^3}. \tag{7}
```

For all $`m \ge 5`$, Lemma 3.2(1) gives $`0.9999999\,\frac{\beta^{2m+1}}{8} < A_m < \frac{\beta^{2m+1}}{8}`$. Also, since $`c' \ge 1`$, we have $`n \le A_l/8 < \frac{\beta^{2l+1}}{64}`$, while Lemma 3.2(4) gives $`n < \frac{\beta^S}{1024}`$, where $`S := g_1 + g_2 + g_3 + g_4`$.

Applying these bounds to (6) and (7):
1. Comparing (6) with $`n < \beta^S/1024`$:
   

```math
\beta^S > 1024 \cdot \frac{390.625}{512} (0.9999999)^4 \beta^{8l - 2j + 3} > 781.2\, \beta^{8l - 2j + 3} > \beta^{8l - 2j + 6.77} \implies S \ge 8l - 2j + 7.
```

2. Comparing (7) with $`n < \beta^S/1024`$:
   

```math
\beta^S > 1024 \cdot \frac{4}{75} \cdot 64 \cdot 0.9999999\, \beta^{2j - 6l - 2} > 3495.2\, \beta^{2j - 6l - 2} > \beta^{2j - 6l + 2.62} \implies S \ge 2j - 6l + 3.
```

3. Comparing (6) with $`n < \beta^{2l+1}/64`$:
   

```math
\beta^{2j - 6l - 2} > 64 \cdot \frac{390.625}{512} (0.9999999)^4 > 48.8 > \beta^{2.20} \implies 2j - 6l - 2 \ge 3 \implies j \ge 3l + 3.
```

4. Comparing (7) with $`n < \beta^{2l+1}/64`$:
   

```math
\beta^{8l - 2j + 3} > 64 \cdot \frac{4}{75} \cdot 64 \cdot 0.9999999 > 218.4 > \beta^{3.05} \implies 8l - 2j + 3 \ge 4 \implies j \le 4l - 1.
```

Adding the two lower bounds on $`S`$ yields

```math
2S \ge (8l - 2j + 7) + (2j - 6l + 3) = 2l + 10 \implies S \ge l + 5, \qquad \text{with } 3l + 3 \le j \le 4l - 1. \tag{8}
```

Recall that $`\gcd(g_1, g_2) = \gcd(l, j, j+1) = 1`$, so $`g_1 g_2 \mid l`$; similarly $`g_3 g_4 \mid (l + 1)`$. We examine all possibilities for whether any $`g_i`$ reaches its maximum ($`l`$ or $`l+1`$):

- **Case A: $`g_1, g_2 < l`$ and $`g_3, g_4 < l + 1`$.**
  For any integer $`N \ge 2`$ and coprime proper divisors $`a, b < N`$ with $`ab \mid N`$:
  - If $`N`$ is even, then $`a, b \le N/2`$. If $`\min(a, b) = 1`$, then $`a + b \le N/2 + 1`$; if $`a, b \ge 2`$, then $`(a - 2)(b - 2) \ge 0 \implies 2(a + b) \le ab + 4 \le N + 4 \implies a + b \le N/2 + 2`$.
  - If $`N`$ is odd, then $`a, b`$ are odd proper divisors, so $`a, b \le N/3`$. If $`\min(a, b) = 1`$, then $`a + b \le N/3 + 1`$; if $`a, b \ge 3`$, then $`(a - 3)(b - 3) \ge 0 \implies 3(a + b) \le ab + 9 \le N + 9 \implies a + b \le N/3 + 3`$.
  Since one of $`l, l+1`$ is even and the other is odd,
  

```math
S = (g_1 + g_2) + (g_3 + g_4) \le \left(\frac{l+1}{2} + 2\right) + \left(\frac{l+1}{3} + 3\right) = \frac{5}{6} l + \frac{35}{6}.
```

  For $`l \ge 6`$, this is strictly less than $`l + 5`$, contradicting (8). For $`l = 5`$, the only proper divisor of $`5`$ is $`1`$ ($`g_1 + g_2 \le 2`$) and the coprime proper divisors of $`6`$ satisfy $`g_3 + g_4 \le 3 + 2 = 5`$, giving $`S \le 7 < 10 = l + 5`$, contradiction.

- **Case B: $`g_1 = l`$ (i.e. $`l \mid j`$).**
  Since $`3l < 3l + 3 \le j \le 4l - 1 < 4l`$, there is no multiple of $`l`$ in this range. Contradiction.

- **Case C: $`g_4 = l + 1`$ (i.e. $`(l+1) \mid (j+1)`$).**
  Since $`3(l+1) = 3l + 3 < 3l + 4 \le j + 1 \le 4l < 4(l+1)`$, there is no multiple of $`l + 1`$ in this range. Contradiction.

- **Case D: $`g_2 = l`$ (i.e. $`l \mid (j+1)`$).**
  Since $`3l + 4 \le j + 1 \le 4l`$, the unique multiple of $`l`$ is $`j + 1 = 4l`$, i.e. $`j = 4l - 1`$. Then $`S \ge 2j - 6l + 3 = 2l + 1`$. Meanwhile, $`g_1 = 1`$, $`g_2 = l`$, $`g_3 = \gcd(l+1, 4l-1) = \gcd(l+1, 5) \le 5`$, and $`g_4 = \gcd(l+1, 4l) = \gcd(l+1, 4) \le 4`$, so $`S \le l + 10`$. For $`l \ge 10`$, $`l + 10 < 2l + 1`$, contradiction. For $`5 \le l \le 9`$, direct evaluation of $`S = l + 1 + \gcd(l+1, 5) + \gcd(l+1, 4)`$ gives:
  - $`l = 5`$: $`S = 9 < 11`$; $`\quad l = 6`$: $`S = 9 < 13`$; $`\quad l = 7`$: $`S = 13 < 15`$; $`\quad l = 8`$: $`S = 11 < 17`$; $`\quad l = 9`$: $`S = 17 < 19`$.
  Contradiction in every case.

- **Case E: $`g_3 = l + 1`$ (i.e. $`(l+1) \mid j`$).**
  Since $`3l + 3 \le j \le 4l - 1`$, the unique multiple of $`l+1`$ is $`j = 3(l+1) = 3l + 3`$. Then $`S \ge 8l - 2j + 7 = 2l + 1`$. Meanwhile, $`g_3 = l + 1`$, $`g_4 = 1`$, $`g_1 = \gcd(l, 3l+3) = \gcd(l, 3) \le 3`$, and $`g_2 = \gcd(l, 3l+4) = \gcd(l, 4) \le 4`$, so $`S \le l + 9`$. For $`l \ge 9`$, $`l + 9 < 2l + 1`$, contradiction. For $`5 \le l \le 8`$, direct evaluation of $`S = l + 2 + \gcd(l, 3) + \gcd(l, 4)`$ gives:
  - $`l = 5`$: $`S = 9 < 11`$; $`\quad l = 7`$: $`S = 11 < 15`$; $`\quad l = 8`$: $`S = 15 < 17`$.
  - $`l = 6`$ ($`j = 21`$): here $`g_1 = 3, g_2 = 2, g_3 = 7, g_4 = 1`$ and $`S = 13 = 2l + 1`$. Using the sharper bound $`n \le \prod_{i=1}^4 \mathop{\mathrm{odd}}(P_{2g_i})`$ from Lemma 3.2(4) with $`P_2 = 2`$, $`P_4 = 12`$ (odd part $`3`$), $`P_6 = 70`$ (odd part $`35`$), and $`P_{14} = 80782`$ (odd part $`40391`$), we have
    

```math
n \le 35 \cdot 3 \cdot 40391 \cdot 1 = 4{,}241{,}055.
```

    On the other hand, (6) directly gives
    

```math
n > 390.625\, \frac{A_6^4}{A_{21}} = 390.625 \cdot \frac{(1{,}119{,}638{,}520)^4}{103{,}661{,}849{,}250{,}557{,}686{,}298{,}698{,}351{,}729{,}320} > 5{,}921{,}781 > 4{,}241{,}055,
```

    a contradiction.

Thus Zone 2 contains no solutions for any $`l \ge 5`$. Combined with Sections 6 and 7, no Triangular $`D(2k^2 + \varepsilon k)`$-quadruple $`\{2k^2 + \varepsilon k, 2(2k^2 + \varepsilon k), c, d\}`$ exists for any odd $`k \ge 1`$ with $`4k + \varepsilon`$ prime. This completes the proof of Conjecture 1.3. $`\blacksquare`$

---

## 9. Computational Verification

All exact identities, inequalities, Rickert bounds, Zone 2 integer bounds, and all 14 finite cases ($`l \in \{1, 2, 3, 4\}`$, 489 candidate pairs tested directly from raw triangular definitions) as well as an independent raw search over all 42 primes with odd $`1 \le k \le 101`$ are verified by `verify.py` using exact rational (`fractions.Fraction`), arbitrary-precision integer, and 80-digit `decimal.Decimal` arithmetic (exit code `0`).
