# Door 8A · Sharp projected swap tariffs and complementary saturation

**The sharp uniform denominator at the source scale is \(63/2\).** Write \(\ell=\log 2\), \(t=x/\ell\) and \(\rho=6/(\gamma n)\). The same row and local comparison hypotheses give

\[
 \boxed{\quad n^2t\ge \frac{8\gamma}{7},
 \qquad x\ge\frac{2\gamma^3\ell}{63}\rho^2.\quad}
\]

The factor over the source is \(16/7\). The denominator sequence is \(72\to36\to63/2\). Uniform sharpness allows both \(n\) and \(\gamma\) to vary. It follows by taking \(n\to\infty\) and then \(\gamma\downarrow0\). Thus denominators 18, 16 and 8 fail for this projection. At fixed \(\gamma\) there is more information.

* **The movable optimum at \(n=2,\gamma=1\) is \(2/5\)**. At \(n=3,\gamma=1\) it is \((\sqrt{177}-11)/14\). All 20 requested optima with \(n\ge3\) are irrational. Arithmetic over \(\mathbb Q\) certifies them by isolating a real root and checking polynomial identities and signs.
* **The exact fixed-margin limit** is given in Section 5 as a definite integral using a Fredholm resolvent. There is also a convergent series with a geometric error bound. These expressions require no optimization over grids. No elementary closed form is claimed.
* **Saturation** follows from two simultaneous caps, subadditivity on complements and the attained total. An extreme maximizer on two atoms can have complementary excess 1. The elementary displacement lower bound has asymptotically exact leading coefficient \(1/2\).

[Lean proof](SharpTariffAndSaturation.lean) · [Python oracle](verify_tariff_and_saturation.py) · [full LP receipts](r4-default.txt) · [verification and hashes](VERIFICATION.txt) · [replay](verify.sh)

## 1. Source interface and quantifiers

I used [Round 2, sections 3–5 and 9](../../ASTRA_ROUND2_GLN_PINGPONG_REPORT.md), [the handoff](../../FALSE_BEDROCK_PEEL_GLN_ROUND2_ASTRA.md), [the earlier oracle](../../astra_round2_oracle/verify_gln_seed_and_tariff.py) and the cached [SupportingFunctionalsPrice/Main.lean, lines 28–115](../../astra_round2_oracle/sources/GaussianModel/Foundations/CostComplexityMeasures/SupportingFunctionalsPrice/Main.lean#L28). The branch from the crossing claim supplies **one** \(\gamma>0\) for all \(n>0\), then **one** price for the entire chosen grid. The price may depend on \(n\).

Let \(A(i,k),B(j,l)\) be within-row distances, \(d_{ij}=d(A_i,B_j)\). The projection is a pseudometric on the \(2(n+1)\) parties. It has nonnegative symmetric distances, zero self prices, all triangles, and

\[
\begin{aligned}
 d_{0n}+d_{n0}&\ge1+\gamma,& d_{00}+d_{nn}&\le1,\\
 A(0,i)+A(i,n)+B(0,j)+B(j,n)&\le1 &&(0\le i,j\le n),\\
 A(i,i+1), B(i,i+1)&\le 1/n &&(0\le i<n).
\end{aligned}
\]

Clamping indices above \(n\) reproduces `partyIndex`. Wire symmetry alone does not identify \(d_{ij}\) with \(d_{ji}\). Row exchange and simultaneous reversal act on feasible metrics. Averaging over their four transformations is legitimate for the linear objectives below and for every fixed nonnegative trial \(t\). This follows by writing the cell bound against **each** denominator separately.

Put
\[
 M_{ij}=d_{i,j+1}+d_{i+1,j}-d_{ij}-d_{i+1,j+1},\qquad
 H_{ij}=\min(d_{ij},d_{i+1,j+1}),\qquad
 G=\sum M=d_{0n}+d_{n0}-d_{00}-d_{nn}.
\]
Here \(M\) telescopes. \(H\) is the denominator used in the Round 2 LP. \(G\) ranges from \(\gamma\) to 1. For the upper bound, route both crossings via the same row, apply the vertical budget and average the two row bounds. The maximum is attained by the mass witnesses below and the minimum by the joint optimizers.

Routing \(d_{ij}\) via both verticals and adding gives \(2d_{ij}\le d_{00}+d_{nn}+\text{broken}(i,j)\le2\). Routing the two crossings via \(d_{ij}\) gives \(1+\gamma\le2d_{ij}+\text{broken}(i,j)\). Consequently
\[
 \gamma/2\le d_{ij}\le1.
\]
In particular \(\gamma\le1\). The two diagonal prices of a cell differ by at most \(2/n\), so \(A(i,i+1)+|d_{ij}-d_{i+1,j+1}|\le3/n\le H_{ij}\rho\), and the analogous required \(B\)-step fits as well. The source's local SWAP comparison then gives \(M_{ij}\le tH_{ij}\). If \(t\le0\), all cells are nonpositive, contradicting \(G\ge\gamma>0\). Summing with \(H\le1\) gives \(n^2t\ge\gamma\), hence denominator 36. No sign assumption on \(x\) was required.

The sharp quantity for that argument is
\[
 t_n^*=\min_{\text{feasible grids}}\max_{ij}M_{ij}/H_{ij},\quad
 R_n=n^2t_n^*/\gamma,\qquad
 c^*(\gamma,n)=\gamma^3\ell R_n/36 ,
\]
where \(c^*\) multiplies \(\rho^2\). Bounds here concern the projection with the source scale fixed. Extending a witness to a supporting functional on all array stocks or optimizing over other choices of \(\rho\) would be additional problems.

**Opposite outer quantifier.** Maximizing over grids as well as cells gives exactly \(4/(\gamma n)\) for \(n\ge2\). Two adjacent triangles give \(M\le2/n\) and \(H\ge\gamma/2\). Set \(a_i=\min(i/n,1/2)\), use distances \(|a_i-a_j|\) on both rows and \(d_{ij}=\gamma/2+|a_i-a_j|\). Cell \((0,0)\) attains both bounds. This witness can be asymmetric under reversal. The oracle checks the full metric for all 24 cases.

## 2. The uniform improvement in Lean

The following proof also works over the reals. The [Lean file](SharpTariffAndSaturation.lean#L191) uses rationals. Write \(D\) for the averaged grid, \(a=D_{00}=D_{nn}\), \(T=n^2t\), \(E_i=D_{i0}+D_{in}-2a\). The broken paths give \(E_i=E_{n-i}\le1/2\). For \(i\le n/2\) the strip \([i,n-i]\times[0,n]\) has mixed sum \(2(D_{in}-D_{i0})\le n(n-2i)t\). Together with \(D_{i0}\le a+i/n\), this gives
\[
 E_i\le T/2+(2-T)i/n .
\]

The useful average is \(U_i=E_i+E_{i+1}\). We claim
\[
 \frac1n\sum_{i<n}U_i\le\frac34+\frac{3T}{8}.
\]
For \(T\ge2/3\) this follows from \(U_i\le1\). Otherwise put \(k=(2-T)/n\), \(p_i=((1-T)/2-ki)_+\). The two reflected ramps have disjoint positive supports and \(1/2-E_i\ge p_i+p_{n-i}\). The inequality \(p_i^2-p_{i+1}^2\le k(p_i+p_{i+1})\) telescopes in both directions, so the mean of \(1-U_i\) is at least \((1-T)^2/[2(2-T)]\), which exceeds or equals \(1/4-3T/8\). The difference is \(T^2/[8(2-T)]\).

The two rectangles \([0,i]\times[j,n]\) and \([i,n]\times[0,j]\) give
\[
 2D_{ij}\le 1-\gamma+E_i+E_j+t[n(i+j)-2ij].
\]
Apply this at the two diagonal vertices. Their area terms sum to \(n^2-1-(n-2i-1)(n-2j-1)\). The last product sums to zero. The averaged cell bound is \(2M(D)_{ij}\le t(D_{ij}+D_{i+1,j+1})\). Dropping \(-1\) from the area sum and using the mean estimate yields
\[
 \gamma\le\frac T4(2-2\gamma+T+2(3/4+3T/8))
 \quad\Longleftrightarrow\quad
 (1+T/2)(\gamma-7T/8)\le0 .
\]
This proves the boxed tariff. In Lean, `Rows.comparison` discharges the local price thresholds, `Rows.positive` handles the sign, `Rows.uniform` proves the improved coefficient, and `Rows.tariff` substitutes \(n s=1\), \(\gamma\rho=6s\) and any positive scalar \(\ell\). No logarithm implementation is needed for this substitution.

## 3. Exact finite optimizers

The entries in the four right columns are \(\lfloor10^7R_n\rfloor\), provided for comparison. The exact answer in every column is the specified real root in the [receipt](r4-default.txt), converted by the formula in Section 1. The maximum mass is the same at all four margins.

| \(n\) | \(\max\sum H\) | \(1/4\) | \(1/2\) | \(3/4\) | \(1\) |
|---:|---:|---:|---:|---:|---:|
| 2 | 5/2 | 16000000 | 16000000 | 16000000 | 16000000 |
| 3 | 13/2 | 14091129 | 14334133 | 14574675 | 14812294 |
| 4 | 25/2 | 13162596 | 13533130 | 13910850 | 14294910 |
| 5 | 199/10 | 12723489 | 13071439 | 13535297 | 14015684 |
| 6 | 175/6 | 12610933 | 12772842 | 13295544 | 13843794 |
| 8 | 107/2 | 12335734 | 12601232 | 13008479 | 13645845 |

### The mass LP

Use nonnegative variables \(a_i=A(0,i)=B(0,i)\) after averaging, \(a_0=0\), and one nonnegative \(H\) per cell orbit. Maximize with orbit multiplicities. Use \(a_i+a_{n-i}\le1/2\), \(|a_{i+1}-a_i|\le1/n\). For \(u=i+r,v=j+r,\ r=0,1\), use both bounds \(H_{ij}\le1/2+a_u+a_v\) and \(H_{ij}\le1/2+a_{n-u}+a_{n-v}\). Every row follows from the original constraints. The oracle solves this relaxation with rational Bland pivots, verifies \(Ax\le b,\ y\ge0,\ A^\top y\ge c,\ b^\top y=c^\top x\), then supplies a full feasible extension at that value. In the receipt `pair` denotes the first bound, `step` the signed step, and `h i,j/r/v` a diagonal choice and vertical route. Unlisted multipliers vanish.

The printed coordinates, with \(a_n=1/2\), give both row metrics \(|a_i-a_j|\) and \(d_{ij}=1/2+\min(a_i+a_j,1-a_i-a_j)\). The verifier rechecks every triangle and original budget including the actual minima. This extension proves tightness even though the small LP omitted triangles. At \(n\ge3\) in the table, \(\gamma/\max\sum H\) is **strictly smaller** than \(t_n^*\).

For completeness the limiting maximum mass divided by \(n^2\) is \(43/48\). For the upper bound interpolate \(a_i\) linearly, so \(a(x)\le x\) and \(a(x)+a(1-x)\le1/2\). Bound \(D(x,y)\) by either vertical route. Give weight 1 to the first route for \(x+y<1\), 0 for \(x+y>1\), and weight \(1/2\) throughout the central square \([1/4,3/4]^2\). Its row integrals are \(1-x,1/2,1-x\) on the left, middle and right intervals. By reflection the integrated upper bound is \(1/2+4\int a(x)w(x)\,dx\) for those weights \(w\). Pairing \(x,1-x\) maximizes it at \(a(x)=\min(x,1/4)\) on the first half and \(a(1-x)=1/2-a(x)\). This choice makes the weighted routes tight and the integral equals \(43/48\). Sampling it gives matching metrics. Replacing an integral by the cell minima changes the normalized value by \(O(1/n)\) by the step bounds.

### The two-by-two challenge

Take \(A=B=|i-j|/4\). At \(\gamma=1\),
\[
 d=\begin{pmatrix}1/2&3/4&1\\3/4&4/5&3/4\\1&3/4&1/2\end{pmatrix},
\quad
 H=\begin{pmatrix}1/2&3/4\\3/4&1/2\end{pmatrix},
\quad
 M=\begin{pmatrix}1/5&3/10\\3/10&1/5\end{pmatrix}.
\]
The Farkas combination uses one copy of each outer diagonal bound at the endpoints, half of both bounds on each remaining cell, half of each of the four flank triangles, two copies of the vertical budget and half the broken budget at \((1,1)\). Thus
\[
 \sum H\le d_{00}+d_{22}+\tfrac12(d_{01}+d_{12}+d_{10}+d_{21})
 \le2(d_{00}+d_{22})+\tfrac12\operatorname{broken}(1,1)\le5/2.
\]
Then \(1\le\sum M\le(5/2)t\), attained cell by cell. [`Two.optimum`](SharpTariffAndSaturation.lean#L572) checks both directions, including a metric in twentieths. For any \(0<\gamma\le1\), changing the crossings to \((1+\gamma)/2\) and the center to \(1-\gamma/5\) gives \(t_2^*=2\gamma/5\) with the same row metrics.

## 4. Joint primal and dual method

There is a product \(tH\). Thus fixing \(t\) gives a linear feasibility problem, while optimizing the common ratio is a parametric LP. In particular an exact rational **optimizer** cannot exist at \(n=3,\gamma=1\), since the dual and primal below force \(7t^2+11t-2=0\). The infimum over rational metrics agrees with the real minimum by rational polytope density and \(H\ge\gamma/2\). The oracle also gives explicit rational brackets.

For the averaged grid put \(q=M\), \(P_{ij}=\sum_{u<i,v<j}q_{uv}\), \(S_i=P_{in}\), \(G=P_{nn}\), \(f_i=D_{i0}-a\). Rectangular telescoping gives
\[
 D_{ij}=a+f_i+f_j-P_{ij},\qquad f_{n-i}=f_i+G/2-S_i .
\]
From \(f_i\le i/n,\ f_i+f_{n-i}\le1/2,\ f_{n-i}\le1-i/n\) we obtain
\[
 f_i\le \min\left\{\frac in,\ \frac{1-G}{4}+\frac{S_i}2,\ 1-\frac in-\frac G2+S_i\right\}. \tag{1}
\]
These are the three branches numbered 0, 1, 2 in the receipt. They apply to signed \(q\) and arbitrary feasible \(G\ge\gamma\).

Use one variable per cell orbit and \(w\) for their multiplicities. Choose one branch at every row index and one diagonal endpoint per cell representative. Replacing \(a\) by \(1/2\) and \(f\) by the selected upper bounds gives the affine vector \(b+Lq\). Each entry bounds the corresponding \(H\) from above. For a feasible trial \(t\),
\[
 (I-tL)q\le tb,\qquad w^\top q=G\ge\gamma .
\]
The oracle constructs
\[
 J=\det(I-tL),\quad Q=t\,\operatorname{adj}(I-tL)b,\quad
 Y^\top=w^\top\operatorname{adj}(I-tL),\quad
 p(t)\ \propto\ w^\top Q-\gamma J .
\]
It checks the two residual identities coefficient by coefficient. At the selected root, \(J>0,\ Q>0,\ Y>0\), and \(q=Q/J\) extends to the printed pseudometric with \(M=tH\) in every cell. The dual \(y=Y/J\) has \(y^\top(I-tL)=w^\top\) and \(t y^\top b=\gamma\). Any strictly smaller feasible ratio would make every row strict at the certified root because \(H>0\). Multiplying by \(y\) contradicts the required mass. This argument excludes all smaller ratios without a global monotonicity assumption on the polynomial. Selecting candidate branches is only a search procedure. The checked primal and dual decide correctness.

**Reading the exact certificates.** In [`r4-default.txt`](r4-default.txt), brackets enclosing polynomial coefficients list powers starting at 0. Each `root` interval isolates a single real root of the printed primitive polynomial, whose derivative is strictly positive there. Entries of the cross grid, within-row table, orbit curvatures and dual vector are numerators divided by the common \(J\). The sign test reduces modulo \(p\) and uses rational interval Horner bounds, accepting a zero remainder exactly. For irrationality, the denominator of a rational root must be at most the absolute leading coefficient. The nearest fraction with that denominator bound to the midpoint lies outside the interval. No floating-point reconstruction enters the test.

`rational LP lower` gives the rational trial where the dual is evaluated, followed by its exact bound on \(G\). At an irrational optimum this is strictly below \(\gamma\). To reproduce the rational upper witness, evaluate \(Q/J\) at that lower trial, rescale to total \(\gamma\), take the minimum in (1), and reconstruct \(D\) with \(a=1/2\). For each pair of row indices use the maximum absolute difference between the two cross rows. The verifier checks every metric inequality and measures the actual maximum ratio. Each bracket has width less than \(10^{-16}\). In the rational cases the endpoints coincide.

### Cochains and the quotient LP

Give the grid the orientation in which the top horizontal edge of each cell is positive. Put the 1-cochain \(u_{ij}=d_{i,j+1}-d_{ij}\) on horizontal edges and zero on vertical edges. The 2-cochain \(d^1u=M\) pairs with cell weights \(z\) as
\[
 \langle z,M\rangle=\sum_{i=0}^n\sum_{j<n}(z_{ij}-z_{i-1,j})u_{ij}
\]
with zero weights off the grid. For \(z=1\) the interior edges cancel, leaving the four corners after summing in \(j\). The horizontal projection matters since the full coboundary of a gradient would vanish. The Python `stokes` test compares coefficient dictionaries for both unit and nonconstant weights.

The precise connection to the local [Foundation-0/quotient-lp-bounds proof](../../../../../repos/quotient-lp-bounds/PROOF.md) at `abceb7f1e16f10252a7aec92140790b6b3d96df9` is a collection of directed paths. At fixed \(j\), ground \(h_n=0\) by setting \(h_i=u_{ij}-u_{nj}\). Then
\(h_i-h_{i+1}\le tH_{ij}\). On the exhibited joint witnesses all costs are positive, \(h_i\ge0\), and every edge is tight. Use unit demand at the initial vertex, a unit flow down the path and the grounded goal as sink. The objective \(h_0\) equals the sum of costs. A dummy cap above all these values may be given zero multiplier. The oracle checks all paths. This is precisely the potential and flow identity in that repository. Coupling the costs through movable prices requires the additional dual above. No quotient theorem for arbitrary variable edge costs is being assumed.

## 5. Exact fixed-margin limit

Here is a formula for the entire curve. The continuum work in this section is a mathematical proof with rational numerical enclosures. The standalone Lean scope is listed in Section 7.

### A positive operator for the sharp constant

Let \(\Omega=[0,1]^2\) with area one. Take a probability density \(p\) invariant under exchange and simultaneous reversal, with \(1/2\le p\le2\). Write
\[
 S(x)=\gamma\int_{[0,x]\times[0,1]}p,\quad
 P(x,y)=\gamma\int_{[0,x]\times[0,y]}p,\quad
 f(x)=\min\{x,(1-\gamma)/4+S(x)/2,1-x-\gamma/2+S(x)\}.
\]
Define
\[
 F(p)(x,y)=\tfrac12+f(x)+f(y)-P(x,y).
\]
The discrete version \(F_n\) takes \(p\) constant on the \(n^2\) equal cells and returns on each cell the smaller of the two diagonal vertex values of \(F(p)\).

**Feasibility.** Write \(f=S/2+h\). Then \(h\) is symmetric about \(1/2\), nonnegative because \(S(x)\le2x\) and \(\gamma-S(x)\le2(1-x)\), and at most \((1-\gamma)/4\). The quantity \(S(x)+S(y)-2P(x,y)\) is the mass in two disjoint opposite rectangles, between 0 and \(\gamma\). Thus \(1/2\le F(p)\le1\). Also \(f(0)=0,\ f(1)=\gamma/2,\ f(x)+f(1-x)\le1/2\). The corner budgets have equality.

For \(x<x'\), let \(d=x'-x,\ s=S(x')-S(x)\). Since \(0\le s\le2d\), the changes of the three candidate branches, \(d,s/2,s-d\), all lie in \([s-d,d]\). So does the change of their minimum. Subtracting the change of \(P\), in \([0,s]\), proves the coordinate Lipschitz bound 1. Use the supremum distance between cross rows as each same-row distance. This gives triangles by construction, including the remaining triangle since a same-row distance is at most \(1/2\) and any two cross prices sum to at least 1. The distances from a row index \(x\) to the endpoints are \(f(x),f(1-x)\). Indeed, the differences before taking absolute values range between \(f(x)-S(x)\) and \(f(x)\) at the first endpoint, with \(f(x)\ge S(x)/2\). Reflection handles the second. These facts prove all broken paths and steps, on the continuum and on any sampled grid. The curvature of the sampled \(F(p)\) is exactly the mass of \(\gamma p\) in each cell.

**Positivity of the linear branches.** For \(x\in[1/4,3/4]\) the middle branch suffices. On the left quarter only the first and middle can be needed, and on the right quarter only the middle and last. Indeed \(x-S(x)/2\ge(1-\gamma)x\), with the reflected bound at the other end. Keep these choices when extending \(F,F_n\) homogeneously to positive functions. For an allowed selection write its branch as
\[
 b_x+\lambda_x(S(x)-\gamma/2),\qquad
 (b_x,\lambda_x)=(x,0),\ (1/4,1/2),\ (1-x,1)
\]
respectively. Put \(b(x,y)=1/2+b_x+b_y\). With input coordinates \((u,v)\) and \(I=[u<x], J=[v<y]\), set
\[
 L(x,y;u,v)=\lambda_x(I-1/2)+\lambda_y(J-1/2)-IJ ,
\]
averaging this kernel over simultaneous reversal of the input, and optionally over input exchange. Boundary choices on null sets do not affect the integrals. Each selected homogeneous branch is the integral operator \(K=b\int+\gamma L\), where \(L\) also denotes integration against the displayed kernel.

To see \(|L|\le1/2\), first use both coefficients \(1/2\). The kernel becomes \(-[IJ+(1-I)(1-J)]/2\). Each correction after reversal averaging lies between 0 and \(1/4\) because the first branch occurs on the left and the last on the right. Consequently \(K\) has nonnegative kernel. On input \([1/4,3/4]^2\) the kernel is at least \(1/4\). With a middle branch this follows from \(b\ge3/4\). With two outer branches the indicators are fixed there and \(L\ge0\). The pointwise minimum is order preserving. The same argument applies to the two endpoint choices of \(F_n\).

### Exact solution without a fitted extrapolation

Use \(A=F\) or \(F_n\) and set \(p_0=1,\ r_j=\int A(p_j),\ p_{j+1}=A(p_j)/r_j\). These densities stay in \([1/2,2]\). There is a unique normalized fixed point \(p_*\) in this class. Here is an elementary convergence proof.

For two such densities \(p,q\), let \(m=\inf p/q,\ M=\sup p/q\). Each quotient \(A(p)/A(q)\) is bounded below using a branch attaining the minimum for \(p\), and above using one attaining it for \(q\). In each comparison the ratio of two linear outputs is a weighted mean of \(p/q\) with weights \(Kq/\int Kq\) at that output point. **For the lower comparison**, its denominator may exceed \(A(q)\). A uniform safe bound on any branch denominator is \(3/2\), from \(b\le1\) and \(|L|\le1/2\). Thus all these means have a common weight density at least \(1/12\) on the central square, of total mass \(1/48\). Their range has width at most \((47/48)(M-m)\) and minimum at least \(m\). Normalization preserves the ratio of the extreme ratios. Therefore \(M/m-1\) contracts by at least the factor \(47/48\). Applying this to consecutive iterates gives a uniformly Cauchy sequence since their integrals agree and their suprema are bounded. Continuity and the same estimate give existence and uniqueness.

In particular an exact absolutely convergent expression is
\[
 r(A)= r_0+\sum_{j\ge0}(r_{j+1}-r_j),\qquad
 \boxed{R_n=1/r(F_n),\quad R_\infty=1/r(F),\quad
 c^*(\gamma)=\frac{\gamma^3\log 2}{36\,r(F)}} . \tag{2}
\]
For instance the error after \(r_j\) is at most \(3(47/48)^j\) by comparison to the fixed point, order preservation and \(r(F)\le1\). The next argument proves that the eigenvalue gives precisely the minimum, including against signed curvatures.

At the finite fixed point take the vertex grid \(D=F(p_*)\). Then \(q_{ij}=\gamma p_{*,ij}/n^2,\ H_{ij}=r(F_n)p_{*,ij}\), so all ratios equal \(t_n=\gamma/(n^2r(F_n))\). For a competing averaged grid let \(v_{ij}=n^2M_{ij}/\gamma\), a possibly signed step function with \(\int v=G/\gamma\ge1\). Select at each cell the branches and endpoint active for \(p_*\). Formula (1) gives \(H_{ij}\le b+\gamma Lv\le Kv\), using \(b\ge0\) and the total inequality. Let \(c=\max v/p_*>0\). Since these kernels are nonnegative, \(Kv\le cKp_*=c\,r(F_n)p_*\). At a maximizing cell this forces \(t\ge t_n\). The same proof with essential suprema works for continuum densities. The finite proof alone suffices to identify the grid limit.

Indeed \(p_*=F(p_*)/r(F)\) for the continuum is coordinate Lipschitz with constant at most 2. Take its cell averages \(v\). All vertex prefix integrals are unchanged. Hence \(|F_n(v)-r(F)v|\le2/n\). For any positive test density \(v\), order comparison at the extreme ratios to the finite eigenfunction gives
\[
 \inf F_n(v)/v\le r(F_n)\le\sup F_n(v)/v .
\]
It follows that \(|r(F_n)-r(F)|\le4/n\). This proves the asserted limit.

Finally as \(\gamma\downarrow0\), uniformly over input densities,
\[
 F(p)\longrightarrow\tfrac12+\min(x,1/4,1-x)+\min(y,1/4,1-y).
\]
Its integral is \(7/8\). Thus \(\inf_{n,\gamma} R_n=8/7\) by Section 2. This is the sharp universal factor at the specified scale.

### A definite-integral formula for \(r(F)\)

One can eliminate the unknown fixed point from (2). This gives an exact expression in terms of a standard integral-operator resolvent, or equivalently the explicitly convergent integrals below. For \(0\le a\le1/4\), choose the first branch for \(x<a\), middle for \(a\le x\le1-a\), and last for \(x>1-a\), likewise in \(y\). Denote the resulting functions and kernels above by \(b_a,L_a,K_a\). There is such a common threshold at the true fixed point, since \(x-S(x)/2\) is nondecreasing, the right expression is its reflection, and the middle cap is constant. Ties can be put in the middle.

For \(1/2<z\le1\) define the explicit Fredholm resolvent applied to \(b_a\)
\[
 W(a,z)=(zI-\gamma L_a)^{-1}b_a
 =\sum_{k=0}^\infty\frac{\gamma^k}{z^{k+1}}L_a^k b_a .
\]
In particular the \(k\)-th integral is over \(\Omega^k\) with integrand
\(L_a(x_0,x_1)\cdots L_a(x_{k-1},x_k)b_a(x_k)\), using two-coordinate points \(x_i\). The bound \(|L_a|\le1/2\) gives absolute convergence with geometric ratio at most \(\gamma/(2z)\). Write \(\Theta(u)=1\) for \(u>0\), 0 otherwise. An exact quadrature for every \(0<\gamma\le1\) is
\[
 \boxed{
 r(F)=1-\int_{1/2}^1
 \Theta\left(\int_0^{1/4}\left(1-\int_\Omega |W(a,z)|\right)_+\,da\right)\,dz ,
 \qquad c^*(\gamma)=\frac{\gamma^3\ell}{36r(F)} .
 }
\]
The value of the integrand at \(z=1/2\) may be assigned arbitrarily. This form uses no root selection, free boundary to solve for, or unspecified optimizer.

To prove it, suppose \(\|W\|_1<1\). Then \(zW=b_a+\gamma L_a W\ge(1-\gamma\|W\|_1)/2>0\). Also
\(K_aW=zW-(1-\int W)b_a\), so \(K_aW\le(z-\epsilon)W\) for some \(\epsilon>0\) since \(W\) is bounded. On the true fixed point \(K_a p_*\ge r(F)p_*\). Positivity and iteration, or comparison of the extreme ratios, imply \(z>r(F)\).

Conversely for \(z>r(F)\) choose the active threshold \(a_*\). Then \(K_{a_*}p_*=r(F)p_*\). Positivity bounds the series \(V=\sum_{k\ge0} K_{a_*}^k b_{a_*}/z^{k+1}\) by a constant times a geometric series times \(p_*\), since \(b_{a_*}\le2p_*\). From \((zI-K_{a_*})V=b_{a_*}\) one obtains \(W(a_*,z)=V/(1+\int V)\), of norm strictly less than one. This persists on a positive-length interval of thresholds. Indeed every finite integral in the Neumann expansion is continuous in \(a\) in \(L^1\) by bounded convergence off the moving lines, and the tail is uniformly geometric for fixed \(z\). Thus the outer integrand is exactly the indicator of \(z>r(F)\). This proves the formula. It is a resolvent quadrature, with the simpler sharp rational coefficient \(2/63\) available when a uniform bound is wanted.

### Independent rational enclosures

These are outward bounds in millionths, independent of the finite optimizer polynomials.

| \(\gamma\) | \(10^6\lim n^2t_n^*\) | \(10^6R_\infty\) |
|---:|---:|---:|
| 1/4 | [290826, 291379] | [1163306, 1165514] |
| 1/2 | [597127, 598290] | [1194254, 1196580] |
| 3/4 | [930411, 932294] | [1240548, 1243059] |
| 1 | [1315773, 1318598] | [1315773, 1318598] |

The oracle chooses a symmetric normalized step density \(p\) on \(N=192\) cells per axis by integer midpoint iteration. Rounding only chooses the test density. It checks the range needed to obtain \(1/2\le D=F(p)\le1\) and coordinate Lipschitz constant 1. Let \(r\) be the average of the exact midpoint values of \(D\), and \(e=\max|D_{\rm mid}-rp|\). For every prefix rectangle the integral of \(D-rp\) has absolute value at most \(E=e+3/N^2\). Full cells away from the branch switches have exact midpoint quadrature because \(D\) is bilinear there. The rectangle cuts at most \(2N\) cells and the four switch lines affect at most \(4N\) further cells. On any partial or full cell the integral of absolute deviation from its midpoint is at most the integral of the two coordinate deviations, \(1/(2N^3)\). This accounts for the stated error even if a switch occurs inside a cell.

For each allowed branch the perturbation from \(rp\) to \(D\) is bounded by \(5E\), from the mass term \(E\), the two centered prefix terms at most \(3E\), and the rectangle term \(E\). Taking the minimum preserves that bound. Hence \(|F(D)-rD|\le5E\) for the homogeneous extension, giving \(|r(F)-r|\le10E\) by positive comparison. [The receipt](r4-default.txt) records the exact \(r,e\) for each margin. Inverting the interval yields the table. This check bounds the continuum directly.

## 6. Complementary saturation and displacement

The source uses the same attained volume throughout [Cube/Volumes/Main.lean](../../astra_round2_oracle/sources/GaussianModel/Foundations/Cube/Volumes/Main.lean#L103). On complementary subsets their symmetric difference is the universe. Join subadditivity gives the same two-term inequality.

For any fixed \(Z\), the two deficits \(c(Z)-\mu(Z), c(Z^c)-\mu(Z^c)\) are nonnegative. Their sum is
\[
 \mu(\mathrm{univ})-\mu(Z)-\mu(Z^c)\le0.
\]
Both vanish and the complementary sum equals the total. This proof uses no finiteness or monotonicity. If the cap is modular on all pairs, equality everywhere transfers that full law. In particular \(c(Z)=D|Z|\) gives exact proportionality. An arbitrary cap satisfying only the complementary equalities need not itself supply the full two-set modular identity. [`Saturation.complementary` and `modular`](SharpTariffAndSaturation.lean#L584) keep these hypotheses separate.

**Extreme counterexample.** With empty rank zero take the compact real polytope \(0\le a,b\le u\le1,\ u\le a+b\), where \(a,b\) are singleton values and \(u\) is the full rank. This is the monotone subadditive two-atom slice. Its vertices are the origin and \((1,0,1),(0,1,1),(1,1,1)\). The final vertex maximizes \(u\), yet \(1+1\ne1\). In any proper convex decomposition every coordinate bounded by 1 must equal 1 in both summands. [Lean](SharpTariffAndSaturation.lean#L619) checks every rational weight strictly between 0 and 1. The same argument applies over the reals. The Python oracle enumerates the active triples, checks submodularity, and exhausts 23,625 half-step three-atom tables between zero and cardinality. Of these, 2,215 are subadditive and exactly one attains its total cap. There are also 28,561 signed scalar tests. On four atoms the independent and shared-parity examples have identical singleton masses and totals 4 and 2 respectively. The shared example fails the attained-total step.

**Quantitative positivity.** The [source positivity argument](../../astra_round2_oracle/sources/GaussianModel/Foundations/Cube/Volumes/SwapDisplacement.lean#L110) extracts an unshifted singleton cost \(m>1\) from a supporting rank attaining an expensive gate row. Shift and column comparison give a lower envelope. Its integral is
\[
 \Delta_{\rm env}=\int_0^{\log m}(me^{-a}-1)\,da=m-1-\log m .
\]
The actual displacement can be larger. With \(z=(m-1)/(m+1)\in(0,1)\), integrate the finite geometric identity for \(2/(1-u^2)\) from 0 to \(z\). For the \(k\)-term sum \(L_k=2\sum_{j<k} z^{2j+1}/(2j+1)\) the remainder is between zero and \(2z^{2k+1}/((2k+1)(1-z^2))\). All endpoints are rational for rational \(m\). In particular
\[
 2z\le\log m\le\frac{2z}{1-z^2}=\frac{m^2-1}{2m},\qquad
 0<\frac{(m-1)^2}{2m}\le\Delta_{\rm env}\le\frac{(m-1)^2}{m+1}.
\]
The ratio to the lower estimate lies in \([1,2m/(m+1)]\), tending to one. The oracle checks 12 nested enclosures for each of 363 inputs up to and including a near-one test \(m=1+2^{-64}\), whose relative excess is at most \(1/(2^{65}+1)\).

[Lean](SharpTariffAndSaturation.lean#L643) proves the geometric majorization of every rational truncation, the algebraic lower certificate and strict positivity for every rational \(m>1\) and every truncation length. Passage to the real logarithm follows from the displayed remainder estimate in this report. The proof does not identify a rational truncation with the actual logarithm. Neither this finite argument nor the Boolean one constructs the upstream supporting rank or establishes the source's infinite compactness and place-limit results.

## 7. Verification boundary and replay

From this directory run `./verify.sh`. The script hides CUDA, disables bytecode, calls the specified standalone Lean binary directly and runs the oracle without third-party packages. The proof imports only `Init`, sets `autoImplicit false`, and uses no proof holes, custom axioms or native decision procedure. Every explicit theorem has a `#print axioms` request. The replay checks each name and its full axiom list against `propext`, `Classical.choice` and `Quot.sound`.

| Check | Recorded result |
|---|---|
| Lean 4.33.1, `-j4 -DwarningAsError=true` | Exit 0, 49 theorem receipts, 4146 ms on the recorded run |
| Python 3.14.8, `-I -B`, `-I -O -B`, `-I -B -W error` | 3 exits 0, pairwise byte comparison passed |
| Each R4 output | 99,720 bytes, SHA-256 `700dc184120971bebfa15b0a2e2e211fe1254737116c6aa8dc60eb9659d1254a` |
| Oracle arithmetic | Integers and `fractions.Fraction`, no bare assertions or floating-point operations |
| Machine-checked scope | Lean rational inequalities and the exact two-cell-per-axis challenge, Python finite primal and dual certificates, signed and Boolean tests, rational continuum and log enclosures |
| Analytic scope | The continuum identification, sharpness limit and real integral arguments are proved in this report |

[Verification log](VERIFICATION.txt) · [axioms](axioms.txt) · [default output](r4-default.txt) · [optimized output](r4-optimized.txt) · [warnings-as-errors output](r4-warnings.txt)

# VERDICT: DOOR8_TARIFF_AND_SATURATION_CERTIFIED
