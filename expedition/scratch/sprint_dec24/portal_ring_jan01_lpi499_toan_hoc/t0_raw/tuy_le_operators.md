# Layer-2 — Hoàng Tụy DC programming and Lê Dũng Tráng Lê cycles

Domain: **Layer-2 Modern Vietnamese Mathematical School (20th–21st c.)**.
Hoàng Tụy (1927–2019), difference-of-convex programming and intersection cuts.
Lê Dũng Tráng (1947–), Lê cycles of non-isolated hypersurface singularities.
Nothing here is 15th–19th c. *Toán pháp*.

Probe: `t0_raw/tuy_le_dc_probe.py` (pure Python, `fractions` + `math`).
Frontier read: `grok_gtz63_real_barrier_assault/gtz_README.md` and
`gtz_repo/Gtz/Complex/SharpConstantLedger.lean`, `TrineStationaryData.lean`
(`windowChartValue = (2 - sqrt(5)) / 6`).

## 1. Hoàng Tụy — `GtzWeighted 6 3` as a reverse-convex program

### 1.1 The cell

A real weighted design of size `(6, 3)` is atoms \(g_i \in \mathbb{R}^3\) and weights \(t_i > 0\) with

\[
\sum_{i=1}^6 t_i = 1, \qquad \sum_{i=1}^6 t_i\, g_i g_i^\top = I_3.
\]

Write \(M_i = g_i g_i^\top\), leverage \(\ell_i = \operatorname{tr} M_i\), share \(s_i = t_i \ell_i\), and \(P_i = M_i / \ell_i\) (trace 1) when \(\ell_i > 0\). Domination of a triple \(C\) is \(\lambda_{\min}(\sum_{i \in C} M_i) \ge 1\). The cell says every real design has at least one such triple. The chart form of the same statement (`chartObjectiveRaw`) is

\[
\max_{|C|=3} \lambda_{\min}\big((P_{\mathrm{chart}} - \operatorname{diag} t)[C]\big) \ge 0,
\]

where \((P_{\mathrm{chart}})_{ij} = \sqrt{t_i t_j}\,\langle g_i, g_j\rangle\). For uniform \(t_i = 1/6\) and a square triple, the two readings differ by the exact shift \((\lambda_{\min}(S_C) - 1)/6\).

The closing window proved in the kernel is \([-4/27,\, 0)\). A real proof has to consume a fact that fails over \(\mathbb{C}\).

### 1.2 DC decomposition of the minimax

Each \(\lambda_{\min}(S_C)\) is concave in \((M_1,\ldots,M_6)\), so \(h_C := -\lambda_{\min}(S_C)\) is convex. With 20 triples,

\[
\varphi = \max_C (-h_C) = \max_C \Big(\sum_{D \ne C} h_D\Big) - \sum_D h_D.
\]

The first summand is a maximum of sums of convex functions, hence convex. So \(\varphi = g - h\) is a Hoàng Tụy DC objective on the nose.

### 1.3 The rank-1 constraint is reverse-convex on the trace-1 slice

On trace-1 real symmetric matrices the spectraplex \(\{P \succeq 0,\ \operatorname{tr} P = 1\}\) is convex, 5-dimensional (\(\dim \operatorname{Sym}_3 = 6\)). For every such \(P\),

\[
\|P\|_F^2 = \sum \lambda_k^2 \le \big(\sum \lambda_k\big)^2 = 1,
\]

with equality if and only if \(P\) has rank at most 1. The rank-1 locus is the extreme set. The constraint \(\|P\|_F^2 \ge 1\) cuts the complement of an open convex sublevel of the convex function \(\|P\|_F^2\). That is Tuy's reverse-convex constraint, on each fixed-trace slice.

The same inequality holds for trace-1 Hermitian matrices (\(\dim \operatorname{Herm}_3(\mathbb{C}) = 9\), trace-1 slice dimension 8). The reverse-convex inequality by itself is field-blind.

### 1.4 A valid Tuy cut cannot shrink the real spectraplex

The convex hull of the trace-1 rank-1 matrices is the whole spectraplex. Any closed convex set that contains every feasible rank-1 matrix contains the center \(I/3\). A Tuy intersection cut is required to keep every feasible point. It therefore keeps the center. Iterating linear cuts does not produce a stricter convex outer approximation than the spectraplex itself.

Explicit segment, used as a check. If \(\sum_i s_i u_i u_i^\top = I\) with \(\sum_i s_i = 3\) and \(\ell_i = 3\), \(t_i = 1/6\), the matrices

\[
P_i(\alpha) = (1-\alpha)\, u_i u_i^\top + \alpha\, I/3, \qquad \alpha \in [0,1],
\]

stay trace-1 PSD and keep Parseval. Eigenvalues scale and shift by the identity, so

\[
\varphi(\alpha) = (1-\alpha)\,\varphi(0) + 3\alpha.
\]

On the 6 icosahedral axes (below) this identity matched at \(\alpha \in \{0, 0.2, 0.5, 1\}\) to \(10^{-8}\). Whenever the rank-1 endpoint satisfies \(\varphi(0) \ge 1\), the whole segment satisfies \(\varphi(\alpha) \ge 1 + 2\alpha\).

Consequence for the open window: this outer approximation does not push the real chart value out of \([-4/27, 0)\). The real cell stays open.

### 1.5 The complex witness, exactly

`trineDesign` (`trineLeft(j) = (√2, 0, ω^j)`, `trineRight(j) = (0, √2, ω^j)`, \(t_i = 1/6\)):

| quantity | value |
|---|---|
| Parseval error | \(2.22 \times 10^{-16}\) |
| \(\max_C \lambda_{\min}(S_C)\) | \(3 - \sqrt{5} \approx 0.7639320225\) |
| \(\min_C \lambda_{\min}(S_C)\) | \(0\) on the two axis triples |
| triples tied at the maximum | **18 / 20** |
| chart value, from \(S_C\) and from \(W[C]\) | \((2-\sqrt{5})/6 \approx -0.0393446629\) |
| window floor \(-4/27\) | \(\approx -0.148148\) |

The kernel name of this constant is `windowChartValue`. The decimal \(-0.0137\) printed in `gtz_README.md` is a different number. The trine sits deeper in the window than that decimal, and still strictly above \(-4/27\).

### 1.6 What actually separates \(\mathbb{R}\) from \(\mathbb{C}\)

**Bargmann, exact.** On the left trine, \(\langle L_0, L_1\rangle = 2+\omega\). Then

\[
(2+\omega)^2 = 3(1+\omega) = -3\omega^2, \qquad (2+\omega)^3 = -3(1+2\omega^2) = 3\sqrt{3}\, i.
\]

The three pairwise moduli are all \(\sqrt{3}\), so a real triple product with those moduli equals \(\pm 3\sqrt{3}\). The trine product is purely imaginary. Its real part is \(0\).

**Real-Veronese Gram determinant, exact.** Normalize \(M_i = g_i g_i^\ast / 3\). Frobenius products are the integer overlap matrix \(K\) divided by 9:

\[
K = \begin{pmatrix} 6I_3 + 3J_3 & J_3 \\ J_3 & 6I_3 + 3J_3 \end{pmatrix},
\]

so \(\langle M_i, M_j\rangle\) is \(1\) on the diagonal, \(1/3\) inside a trine, \(1/9\) across. The real unit vector \(v = (1,1,0)/\sqrt{2}\) satisfies \(\langle M_i, vv^\top\rangle = 1/3\) for every \(i\), because the phase of each atom sits in coordinate 2. The resulting \(7\times 7\) Gram determinant is the rational number

\[
\det G_7 = \frac{256}{729} \approx 0.3511659808.
\]

Over \(\mathbb{R}\) every 7-tuple of matrices in the 6-dimensional space \(\operatorname{Sym}_3\) has Gram determinant \(0\). The same \(v\) appended to the 6 icosahedral axis projectors gives determinant \(0\) in floating point (underflow to \(0.0\)).

The six trine atoms, as real 9-coordinate Hermitian matrices, have span rank 6, and the coordinates \(\operatorname{Re} H_{01}\) and \(\operatorname{Im} H_{01}\) are identically zero. They are Frobenius-orthogonal to \(E_{01}+E_{10}\). The Hermitian excess over \(\operatorname{Sym}_3\) has dimension \(9-6 = 3\).

**Sign lifts, exact in \(\mathbb{Q}(\sqrt{3})\).** Vector Gram: diagonal \(3\), within-trine absolute value \(\sqrt{3}\), cross absolute value \(1\). Gauge-fix the five edges out of atom 0 to be positive. The remaining \(2^{10} = 1024\) sign patterns were tested by exact principal minors in \(\mathbb{Q}(\sqrt{3})\) (a PSD Gram has rank equal to its largest nonzero principal minor):

- \(7/1024\) are positive semidefinite in some dimension \(\le 6\),
- \(0/1024\) have rank \(\le 3\),
- among the 7 PSD lifts, the largest absolute principal \(4\times 4\) minor is at least \(29.56921938\).

So the overlap moduli of `trineDesign` do not occur for six vectors in \(\mathbb{R}^3\).

### 1.7 Real controls

Six icosahedral axes, raw vectors \((0,\pm 1,\pm\varphi)\) and cyclic, one from each line, normalized. Frame identity \(\sum u_i u_i^\top = 2I\) holds with error \(0\). With \(\ell_i = 3\), \(t_i = 1/6\):

\[
\varphi = \max_C \lambda_{\min}(S_C) \approx 1.65835921 > 1, \qquad \text{chart} \approx +0.10973.
\]

This frame satisfies the real inequality strictly. It is a positive control, and it is a different point from the exact-tie \(\mathbb{Q}(\sqrt{5})\) designs in the GTZ kernel.

The integer Gram on the same six axes splits in half (`t0_raw/tuy_icosa_floor.py`, arithmetic in \(\mathbb{Z}[\varphi]\)):

- 10 triples, including \((0,1,2)\), have \(\lambda_{\min} = 2-\varphi\). The \((0,1,2)\) spectrum is \(2-\varphi,\ 2\varphi^2,\ 2\varphi^2\), and \(\det = 4(1+\varphi)\).
- the other 10 have \(\lambda_{\min} = 2\) (double).

Each raw vector has squared length \(2+\varphi\). Dividing by that length sends the weak value to \((2-\varphi)/(2+\varphi)\). The leverage-3 matrix used above is \(S_C = 3\sum_{i\in C} u_i u_i^\top\), so the same triples become

\[
\lambda_{\min}(S_C) = \frac{3(2-\varphi)}{2+\varphi} = \frac{15-6\sqrt{5}}{5}
\]

on a weak triple and

\[
\varphi_{\mathrm{icosa}} = \max_C \lambda_{\min}(S_C) = \frac{6}{2+\varphi} = \frac{15-3\sqrt{5}}{5} \approx 1.658359213500
\]

on the frame. The unit-Gram number is the weak triple. The GTZ objective on this frame is the maximum.

\(\det G_7 = 0\) is the statement that seven matrices in the 6-dimensional space \(\mathrm{Sym}_3(\mathbb{R})\) are dependent. It holds for every real 7-tuple, icosahedral or otherwise, and the \(3\times 3\) triple determinants here are all nonzero (\(0/20\)). The vanishing does not determine \(2-\varphi\) or \((2-\varphi)/(2+\varphi)\). The two lines sit side by side. Neither one moves \([-4/27,0)\).

Real-symmetric shadow of the trine: replace each \(g g^\ast\) by its entrywise real part. Imaginary Parseval cancels, so \(\sum \operatorname{Re}(G_c)/6 = I\) with error \(0\). Ranks are \((1,2,2,1,2,2)\). The point lies in the PSD relaxation and off the rank-1 locus. Its minimax is \(\varphi \approx 1.585786 > 1\). Stripping the imaginary off-diagonal removes the complex counterexample.

Random search, not a certificate: 800 whitened real rank-1 frames, best \(\varphi \approx 1.358\), none below \(1\). 600 random trace-1 PSD 6-tuples produced 16 positive-share solutions of \(\sum s_i P_i = I\), best \(\varphi \approx 1.591\), none below \(1\).

### 1.8 What Swarm AM can take

The complex-lift kill gate is exact and field-sensitive:

1. Bargmann gap \(3\sqrt{3}\, i\) against \(\pm 3\sqrt{3}\),
2. \(\det G_7 = 256/729\) against the real identity \(0\),
3. \(0/1024\) real rank-\(\le 3\) sign lifts.

The DC convex envelope does not close `GtzWeighted 6 3` and does not move \([-4/27, 0)\).

## 2. Lê Dũng Tráng — non-isolated strata

Milnor number \(\mu = \dim \mathcal{O}/(\partial f)\) is finite only for an isolated critical point. Lê cycles \(\Lambda^k(f)\) and Lê numbers \(\lambda^k(f,0)\) are defined from the polar varieties when \(\Sigma(f) = V(\partial f)\) has positive dimension. The Euler characteristic used below, checked on every model in this note, is: for a function germ on \(\mathbb{C}^d\),

\[
\widetilde\chi(F) = \sum_{i=0}^{d-1} (-1)^{d-1-i} \lambda^i, \qquad \chi(F) = 1 + \widetilde\chi(F).
\]

### 2.1 Whitney umbrella (the model non-isolated germ)

\(f = x^2 - y^2 z\). Partials \(2x,\ -2yz,\ -y^2\). Then \(\Sigma = V(x,y)\), a line, so \(\mu = \infty\).

\[
V(f_x, f_y) = V(x, yz) = V(x,y) \cup V(x,z).
\]

The polar is \(\Gamma^1 = V(x,z)\), the Lê cycle \(\Lambda^1 = V(x,y)\) has \(\lambda^1 = 1\), and

\[
\lambda^0 = \dim \mathbb{C}[[x,y,z]] / (x, z, y^2) = 2
\]

with basis \(\{1, y\}\). Then \(\widetilde\chi = 2 - 1 = 1\) and \(\chi(F) = 2\).

### 2.2 Vassiliev discriminant of depressed quartics (swallowtail)

Sylvester resultant of \(t^4 + a t^2 + b t + c\) and its derivative, computed by the Leibniz formula over \(\mathbb{Z}[a,b,c]\), has six monomials:

\[
\Delta = -4 a^3 b^2 + 16 a^4 c - 27 b^4 + 144\, a b^2 c - 128 a^2 c^2 + 256 c^3.
\]

Checks: \(\Delta(2,0,1) = \Delta(-2,0,1) = \Delta(0,0,0) = 0\) (repeated roots), \(\Delta(0,0,1) = 256\), \(\Delta(0,1,1) = 229\).

Polynomials with a triple root are the curve

\[
\gamma(r) = (-6r^2,\ 8r^3,\ -3r^4)
\]

coming from \((t-r)^3(t+3r)\). Substituting \(\gamma(r)\) into \(\Delta\) and into all three partials yields the zero polynomial. The whole curve lies in \(\Sigma(\Delta)\). The Milnor number of \(\Delta\) is infinite.

At \(r = 1\), point \((-6, 8, -3)\), tangent direction \((1,-2,1)\). Coordinates \((u,v)\) on the transverse plane along \((2,1,0)\) and \((1,0,-1)\): the 2-jet is \(-62208\, u^2\), and the 3-jet completes the square to

\[
-2048\Big(\frac{243}{8} w^2 + v^3\Big).
\]

That is an \(A_2\) germ, transversal Milnor number \(2\). Isolated-singularity methods on the unsliced function stop at \(\mu = \infty\); the slice recovers a finite Lê number.

### 2.3 Lee–Yang shape for a 3-spin path (`Pal` family, two couplings)

Spins \(\sigma \in \{\pm 1\}^3\), edge variables \(x = e^{-2K_1}\), \(y = e^{-2K_2}\), magnetic variable \(z = e^{-2h}\). The polynomial factor of the partition function is

\[
P(z) = z^3 + s z^2 + s z + 1, \qquad s = x + y + xy = (1+x)(1+y) - 1.
\]

Eight spin configurations produce exactly these coefficients (the linear and quadratic coefficients are equal). The discriminant in \(z\) was checked against the Sylvester resultant for every integer \(s \in [-2, 5]\):

\[
\Delta(s) = - \operatorname{Res}(P, P') = (s-3)^3 (s+1).
\]

As a function of one variable, \(s = 3\) is a root of order 3, Milnor number \(2\). As a function of \((x,y)\), \(\nabla\Delta = \Delta'(s)\, \nabla s\) vanishes on the whole curve

\[
(1+x)(1+y) = 4
\]

because \(\Delta'(3) = 0\). Dimension of \(\Sigma\) is 1, so the Milnor number in the coupling plane is infinite. In transverse coordinate \(u = s-3\), \(\Delta \sim 4 u^3\) is independent of the longitudinal coordinate, the polar curve is empty, and

\[
\lambda^0 = 0, \qquad \lambda^1 = 2, \qquad \chi(F) = 3.
\]

The simple factor \(s+1\) is an isolated node at \((x,y) = (-1,-1)\), ordinary \(\mu = 1\), where \(P = (z+1)(z-1)^2\).

Real ferromagnetic square \(x,y \in (0,1]\): \((1+x)(1+y) = 4\) forces \(x = y = 1\). The non-isolated Lê cycle touches the ferromagnetic regime only at the zero-coupling corner, where \(P = (1+z)^3\).

A single fixed polynomial \(\mathrm{Pal}_n^G(x) \in \mathbb{Z}[x]\) is univariate, so its zeros are isolated. The Lê content appears when the couplings vary and the discriminant is pulled back to coupling space, as in this path.

### 2.4 `mockingbird` CERT8 quintic — outside the Lê range

Coefficient tuple \((15/8,\ -10/8,\ 3/8)\) on \((x, x^3, x^5)\):

\[
f(x) = \tfrac{15}{8} x - \tfrac{10}{8} x^3 + \tfrac{3}{8} x^5.
\]

Exact values at \(1\): \(f(1) = 1\), \(f'(1) = 0\), \(f''(1) = 0\), \(f'''(1) = 15\). The germ \(\psi = f - 1\) has multiplicity \(3\), so \(\mu(\psi) = \operatorname{ord}(\psi') = 2\). The fixed-point defect \(f(x) - x\) has derivative \(-1\) at \(x = 1\), a simple root. One variable, isolated critical point. Higher Lê numbers are zero. This germ stays with Milnor.

### 2.5 GTZ tie stratum, scoped honestly

At `trineDesign`, 18 of the 20 triple eigenvalues sit on the same value \(3-\sqrt{5}\), and the other two sit at \(0\). The active set of the minimax is a large tie, which is the shape of a positive-dimensional stratified critical locus (the GTZ tie manifold in the kernel). Milnor's isolated count does not apply to that stratum. This note does **not** compute the Lê numbers of the GTZ minimax function. The computed Lê numbers are the Whitney umbrella, the swallowtail slice, and the two-coupling Lee–Yang discriminant.

## 2.6 Arc-field shortfall is not a Lê stratum

The *Đại thành* patch \((cv + v^2)/2\) on the unit circle is a smooth real function of one sagitta \(v\). On \((0, 1]\) the book area lies strictly below the true segment (relative shortfalls \(-19.4\%, -17.3\%, -14.4\%, -9.1\%, -4.51\%\) at \(v = 0.05, 0.10, 0.20, 0.50, 1\)). The derivative of the shortfall at \(0.2, 0.5, 0.8\) is approximately \(-0.133, -0.077, -0.016\), so the error is not a positive-dimensional critical locus. Lê cycles stay on the strata in §§2.1–2.3.

## 2.7 The linear form the skeptic asked for

Let \(\ell(Q) = \operatorname{Im}(Q_{01})\) on a \(6\times 6\) chart. Probe: `t0_raw/tuy_linear_form.py`.

| point | \(\ell\) |
|---|---|
| `trineDesign` chart \(P_{cd} = \langle g_c, g_d\rangle / 6\) | \(\sqrt{3}/12 \approx 0.1443375673\) |
| real `windowChartProjection` (ClassRouteCost matrix \(WP\)) | \(0\) |

The half-space \(\ell(Q) \le 0\) is violated by the trine and holds with slack \(0\) on \(WP\). The same chart has objective \(+0.09164117\), while its four active triples sit at \((2-\sqrt{5})/6 \approx -0.03934466\). Atom-level skew coordinates are \(\operatorname{Im}(H_{02})(L_1) = -\sqrt{6}/2\), \(\operatorname{Im}(H_{02})(L_2) = +\sqrt{6}/2\), \(\operatorname{Im}(H_{12})(R_1) = -\sqrt{6}/2\), \(\operatorname{Im}(H_{12})(R_2) = +\sqrt{6}/2\), and \(0\) on \(L_0, R_0\). The six atoms are not contained in any one open half-space \(\operatorname{Im}(H_{ij}) > 0\).

This \(\ell\) is a coordinate equation of \(\mathrm{Sym}_3 \subset \mathrm{Herm}_3\) (kernel Form 35). Every real chart returns \(0\). The real feasible set is unchanged, and \([-4/27, 0)\) is unchanged.

## 3. Verdict

| object | reading |
|---|---|
| Bargmann \(3\sqrt{3}\, i\), \(\det G_7 = 256/729\), \(0/1024\) | complex-lift kill gate for Swarm AM |
| Tuy convex envelope of the rank-1 constraint | keeps the spectraplex; real window unchanged |
| Whitney, swallowtail cusp edge, Lee–Yang curve \((1+x)(1+y)=4\) | Lê numbers finite where \(\mu = \infty\) |
| CERT8 quintic | \(\mu = 2\), isolated, univariate |
| Layer-1 *Toán pháp* | absent from both operators |
