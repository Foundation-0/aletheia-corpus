# SOP-27 Why-Peel: Exact Three-Support Davenport Spectrum of Integer Rectangles $D^{(3)}(R) = 4mn - \delta(m,n)$

## 1. Bare Geometric-Algebraic Mechanism

For any three-vector minimal zero-sum sequence $a_1 v_1 + a_2 v_2 + a_3 v_3 = (0, 0)$ in $R = ([-m, m] \times [-n, n]) \cap \mathbb{Z}^2$ ($2 \le m \le n$):

1. **Rank-one (collinear) exclusion (`collinear_le_threshold`):** If $\det(v_1, v_2) = 0$, the three cross determinants vanish together, none of the $v_i$ can be $(0,0)$, and minimality collapses to a 1D minimal zero-sum sequence in $[-M, M] \setminus \{0\}$ ($M \in \{m, n\}$). Splitting by sign into $a_1 c_1 + a_2 c_2 = a_3 c_3$ forces $a_1, a_2 < c_3$ (else $(c_3, 0, c_1)$ or $(0, c_3, c_2)$ is a proper zero-sum subsequence), hence $a_3 < 2M$ and $L = a_1 + a_2 + a_3 \le 4M - 3 \le 4n - 3 \le 4mn - 2m$.
2. **Rank-two normalization & primitive area identity (`rank2_normalizes_to_circuit`, `band`):** When $\det(v_1, v_2) \ne 0$, sorting by first coordinate ($x \le y \le z$), reflecting $y \mapsto -y$ if needed to orient $D_3 = xv - yu > 0$, and applying $(x, y) \mapsto (-x, y)$ with index reversal $(1, 2, 3) \mapsto (3, 2, 1)$ when $u > w$ preserves the rectangle, orientation, and minimality while placing the triple in canonical form with $x \le y \le z$ and $u \le w$. Because minimality in rank two is equivalent to $\gcd(a, b, c) = 1$, Cramer's rule gives $(D_1, D_2, D_3) = g(a, b, c)$ for a positive integer $g$, so
   $$gL = D_1 + D_2 + D_3 = 2\operatorname{Area}(\triangle v_1 v_2 v_3) = (z - x)(w - v) - (z - y)(w - u).$$
   Geometrically, twice the triangle's area equals the bounding box $(z-x)(w-v)$ minus the excised corner rectangle $(z-y)(w-u) \ge 0$.
3. **Why $gL + (z-y)(w-u) = (z-x)(w-v)$ locks $D^{(3)}(R)$ above $4mn - 2m$:**
   - Dropping either span ($z - x \le 2m - 1$ or $w - v \le 2n - 1$) caps $(z-x)(w-v) \le 4mn - 2m$, violating $L > 4mn - 2m$. Thus $(x, z, v, w) = (-m, m, -n, n)$.
   - Taking $g \ge 2$ forces $2L \le 4mn \implies L \le 2mn \le 4mn - 2m$. Thus $g = 1$ and $L = 4mn - ij$ where $i = m - y \ge 0$, $j = n - u \ge 0$.
   - The boundary cases $i = 0$ or $j = 0$ force $m \mid 1$ or $n \mid 1$, contradicting $2 \le m \le n$, so $i, j \ge 1$.
   - The Bézout primitivity condition $\gcd(n(2m-i), m(2n-j), 4mn - ij) = 1$ is unconditionally equivalent (`test_iff_spectrumTest`) to $\gcd(i, m) = \gcd(j, n) = \gcd(2m - i, 2n - j) = 1$ via the exact ideal decompositions
     $$4mn - ij = 2m(2n - j) + j(2m - i) = 2n(2m - i) + i(2n - j).$$

### Square vs. Rectangular Separation
On a square ($m = n$), $(i, j) = (1, 1)$ is always forbidden because $\gcd(2m-1, 2m-1) = 2m-1 \ge 3$. On a rectangle $m < n$, $\delta(m, n) = 1$ (attaining the absolute ceiling $D^{(3)}(R) = 4mn - 1$) holds **precisely when** $\gcd(2m - 1, 2n - 1) = 1$ — for instance on every consecutive rectangle $n = m + 1$ since $\gcd(2m - 1, 2m + 1) = 1$.

## 2. Next-Level Open Wall

Our Lean 4.36.0 proof now closes the **entire** three-support problem $D^{(3)}(R)$ end-to-end with zero prose gap (collinear bound, rank-two normalization, Bézout-coprimality equivalence, spectrum above $4mn - 2m$, and exact extremum $4mn - \delta(m, n)$).

The genuine next-level wall is lifting from **three-support** $D^{(3)}(R)$ to **unrestricted-support** Davenport constant $D(R)$ (starting at four-support $D^{(4)}(R)$) on $R = ([-m, m] \times [-n, n]) \cap \mathbb{Z}^2$:
- For three vectors, the kernel of the $2 \times 3$ coordinate matrix is 1-dimensional, so minimality collapses to the single scalar condition $\gcd(D_1, D_2, D_3) = 1$ and $L = 2\operatorname{Area}(\triangle)/g$.
- For $s \ge 4$ vectors, the kernel has dimension $s - 2 \ge 2$: a minimal zero-sum sequence is a Hilbert-basis element of $\ker(V) \cap \mathbb{Z}_{>0}^s$, where length is no longer locked to a single determinant identity $gL = 2\operatorname{Area}$. Determining whether $D(R) = D^{(3)}(R) = 4mn - \delta(m, n)$ for all rectangles (or classifying $(m, n)$ where a four-support Hilbert-basis circuit exceeds $4mn - \delta(m, n)$, especially when $\gcd(2m-1, 2n-1) > 1$ forces $\delta(m, n) \ge 2$) is completely open.

## 3. Escalation Tag

`LPI174_ESCALATE: YES`
**1-Equation Wall:** For $2 \le m \le n$ with $\delta(m, n) \ge 2$, does the unrestricted Davenport constant satisfy $D([-m, m] \times [-n, n]) = D^{(3)}(R) = 4mn - \delta(m, n)$, or does a support-4 Hilbert-basis circuit $a_1 v_1 + a_2 v_2 + a_3 v_3 + a_4 v_4 = 0$ achieve $a_1 + a_2 + a_3 + a_4 > 4mn - \delta(m, n)$?
