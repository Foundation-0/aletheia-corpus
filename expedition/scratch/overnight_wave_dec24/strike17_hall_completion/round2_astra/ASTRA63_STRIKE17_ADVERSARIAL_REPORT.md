# Strike 17, Round 2 | Independent adversarial audit

**The rank-one uniqueness theorem survives every perturbation. The rank-two obstruction already occurs on a 3 by 4 matrix with two holes.** For a square, regular, perfectly incoherent example use §6.2. Its entire lower certificate fits in two short vectors.

## Verdicts and scope

| Claim | Verdict | What to carry forward |
|---|---|---|
| HO-1 | PASS with sign correction | Weak Hall plus connectivity characterizes uniqueness. The displayed quadratic is for nonnegative steps. Negative steps require an absolute value. |
| HO-2 | PASS lattice and orthogonality. FAIL unrestricted threshold | Size permits a crossing on a sufficiently rich mask. On a fixed mask use the cycle criterion in §2. Weighted 3 by 3 already works. |
| HO-3 | PASS optima and parity. TIGHTENED KKT | A positive multiplier in one KKT solution is insufficient. The asymmetric rational test value in the treatise is wrong. |
| HO-4 | PASS and converse | Even allowing signed reweighting, saturation forces the uniform incidence weights and the design identity. |
| HO-5 | PASS wall. FAIL proposed descent recipe | The wall is exact for one missing rectangle. Strictness needs endpoint qualifications. Equal coefficient vectors give descent for every violation. |
| HO-6 | PASS obstruction. FAIL cut labels and one PF application | 24 directed nonempty holes, 100 full neighborhoods. The factorization works. The six-row frames lack a common positive direction. Smaller counterexamples are exact. |

All indices in examples start at zero. Write \(E_S\) for a coordinate projector, \(C=T^c\), \(T=N_\Omega(S)\), and \(\mathcal T\) for the tangent space. A hole is a missing entry. A nonempty missing rectangle requires both \(S,C\ne\varnothing\). The field is real or complex, star means adjoint, and the pairing is the real part of the Frobenius pairing. All explicit witnesses are real. A contraction has operator norm at most one. Strictness of a dual certificate refers to its normal part. Throughout, \(U,V\) are isometries with the same column count, \(M=U\Sigma V^*\) with positive diagonal \(\Sigma\), and \(F=UV^*\).

The proofs use finite sums, inner products, positive matrices and elementary geometry. For the usual nuclear norm one may use the finite SVD. In particular
\[
 \|LR^*\|_*\le(\|L\|_F^2+\|R\|_F^2)/2.
\]
Pair with the polar isometry of the product and apply scalar \(2ab\le a^2+b^2\) columnwise. Equality is attainable for any matrix by splitting the singular values evenly between factors. Equivalently the SVD itself follows by choosing a unit maximizing direction of \(X^*X\) via its Rayleigh quotient, testing sums with an orthogonal vector with either sign and phase, and inducting on the complement. The formal arithmetic layer can instead take factor witnesses as inputs. Section 8 separates those statements from the analytic interfaces.

## 1. HO-1 | Exact primal formula and global uniqueness

Let \(u,v\) be strictly positive unit vectors, with masses \(a_i=u_i^2,b_j=v_j^2\). Use \(a=a(S),b=b(T)\) for cut masses. Weak Hall means \(a(S)\le b(N(S))\) for **all** row subsets, including the full set. Strict Hall also requires strictness on each nonempty proper row subset. Keep coverage even in dimension one.

### 1.1 The two singular values

For \(\Delta=-E_Su(E_Cv)^*\), the normalized disjoint restrictions in the question are orthonormal. Every column and row lies in the corresponding span. Taking each of the four inner products in those bases gives
\[
 K=\begin{pmatrix}\sqrt{ab}&(1-t)\sqrt{a(1-b)}\\
 \sqrt{(1-a)b}&\sqrt{(1-a)(1-b)}\end{pmatrix}.
\]
Set \(x=a(1-b), y=(1-a)b\). The trace of \(K^*K\) is \(h=1-2tx+t^2x\), its determinant \(t^2xy\). Hence the singular values are
\[
 s_\pm=\sqrt{(h\pm\sqrt{h^2-4t^2xy})/2},\qquad
 (s_++s_-)^2=1-2tx+t^2x+2|t|\sqrt{xy}.
\]
Zero restrictions just delete zero rows or columns. For \(t\ge0\) this is precisely the requested quadratic. At a proper tight cut the increment is \(xt^2\) for \(t\ge0\) and \(x(t^2-4t)\) for \(t<0\). At \(a=b=1/2,t=-1\) the answer is \(9/4\), contradicting the two-sided formula \(5/4\).

If \(a>b\), complete the square. The minimizer is \(1-\sqrt{y/x}=1-1/\rho\) with \(\rho^2=x/y\) and \(1/\infty=0\). The minimum squared is \(1-(\sqrt x-\sqrt y)^2=(\sqrt{ab}+\sqrt{(1-a)(1-b)})^2<1\). The step \(t=(x-y)/(2x)\) is strictly between zero and the minimizer since \((1-t)^2-y/x=t^2>0\). This proves strict descent by rational comparisons alone. For \(a=2/3,b=1/3\) the optimal step is \(1/2\), squared value \(8/9\).

### 1.2 Constructing a transport without integrality assumptions

A feasible transport \(Z\) has nonnegative supported entries and margins \(a_i,b_j\). Summing entries proves necessity of Hall. For sufficiency, delete zero masses and induct on the total vertex count, with a single row or column immediate. A proper nonempty tight set splits the problem into \(S,T\) and their complements. Hall on the latter follows by applying Hall to \(S\cup R\) and subtracting the tight equality. If all proper inequalities are strict, allocate on any edge \(ij\) the minimum of the two endpoint masses and the slacks of all sets excluding \(i\) whose neighborhood contains \(j\). Omit an empty slack list. Only those slacks can decrease. The amount is positive, and either a vertex disappears or a tight split becomes available. Add the allocation back after solving the smaller problems. This works over the reals and preserves rational data.

### 1.3 The adversary may change every unobserved entry at once

Take any feasible completion \(X=LR^*\), with balanced SVD factors. Scale their rows to \(r_i=L_i/u_i,c_j=R_j/v_j\). Every observed edge gives \(\langle r_i,c_j\rangle=1\). Margins alone give the exact identity
\[
 2(\|X\|_*-1)=\sum_{ij} Z_{ij}\|r_i-c_j\|^2.
\]
Consequently \(uv^*\) is optimal. Equality forces \(r_i=c_j\) on positive transport edges. Each vertex has such an edge, and the observed inner product on it gives squared norm one. Now **every** observed pair has squared distance \(1+1-2=0\), including every bridge carrying zero mass. Connectivity forces the same unit vector everywhere. This determines even the unobserved entries, \(X_{ij}=u_iv_j\). No rank restriction, tangent assumption, or one-block assumption on \(X-uv^*\) entered the proof.

More precisely, all minimizers are obtained by assigning an arbitrary unit vector per observed component and using its Gram entries between components, scaled by \(u_iv_j\). The converse follows from the factor bound with cost one. Flipping the sign on one component gives a distinct minimizer whenever disconnected. Together with §1.1 this proves the full trichotomy.

### 1.4 Strict certificates and census

For strict Hall first reserve a small positive amount on **every** edge. Choose it small enough to retain positive residual masses and every proper Hall inequality, possible by finiteness. Solve the residual transport. Strict Hall implies connectedness since otherwise components are balanced tight sets. With \(Y_{ij}=Z_{ij}/(u_iv_j)\) we have \(Yv=u,Y^*u=v\). Rowwise weighted Cauchy gives
\[
 \|h\|^2-\|Yh\|^2=\sum_{ij}Z_{ij}|h_j/v_j-(Yh)_i/u_i|^2 .
\]
Equality implies a common ratio on the connected support, so on \(v^\perp\) every nonzero vector contracts strictly. Conversely the cut test for any supported tangent solution is
\[
 (E_Su-au)^* W(E_Tv-bv)=a(1-b),\qquad
 x^2\le \|W\|^2 a(1-a)b(1-b),\quad W=Y-uv^* .
\]
Expand using the two tangent identities and the empty block. Strictness excludes every proper tight or violating cut. Positive vectors and the tangent equations force coverage.

The verifier enumerates the full masks, constructs integer transports by augmenting paths for every tight connected and weak disconnected case, contracts the equality classes and then adds all observed bridges. It checks join, meet, and neighborhood intersection, plus rational descent for every connected failure. Here columns list disjoint classes among covered masks except for disconnected failures, which are omitted.

| Row and column masses before normalization | Strict | Connected tight | Connected fail | Disconnected weak |
|---|---:|---:|---:|---:|
| 111 / 111 |34|162|9|51|
| 144 / 144 |54|90|61|23|
| 333 / 144 |91|0|114|0|
| 1111 / 1111 |6785|27068|2464|3970|
| 1234 / 1234 |8795|8500|19022|608|
| (5,5,5,5) / (2,4,6,8) |14325|1620|20372|54|

Totals are 512 and 65,536 masks, 265 and 41,503 covered, 205 and 36,317 connected, respectively. All 37,440 connected tight profile-mask pairs passed. The extra 634 tests use rational unit profiles, arbitrary block sizes and every single bridge location for shapes 3 by 3, 5 by 5, 6 by 6 and both 5 by 6 orientations. Every bridge carried zero flow yet forced equality. Deleting it always left two free unit-vector classes. These tests examine the entire minimizing face through its equality conditions.

## 2. HO-2 | Tight lattice and the correct fixed-mask crossing test

Neighborhoods preserve unions and contain the neighborhood of the intersection in their intersection. For two tight sets the sum of their masses equals the sum of their neighborhood masses. Submodularity bounds the latter below by the two neighborhood masses of join and meet. Hall bounds these below by the corresponding row masses, whose sum is the starting value. Every inequality is equality. Positivity even gives equality of the intersection neighborhoods. The lattice inherits distributivity from the power set.

For a tight set all demand in \(T\) is supplied from \(S\), so \(Z_{S^c,T}=0\). A signed contraction instead satisfies \(Y E_Tv=E_Su\) since its rows in \(S\) already use the whole allowed squared norm \(a=b\). Adjunction and equality in Cauchy give \(Y^*E_Su=E_Tv\). Thus \(H=Y_{S^c,T}\) satisfies \(Hv_T=0,H^*u_{S^c}=0\). A one-row or one-column crossing vanishes. On an unrestricted crossing this linear space has dimension \((|S^c|-1)(|T|-1)\) over the chosen field. With complete diagonal blocks use \(u_S v_T^*/a\) and \(u_{S^c}v_C^*/(1-a)\). The crossing acts between the orthogonal residual spaces, so every such \(H\) of norm at most one works. This establishes exactly the **existential** size threshold.

For uniform 4 by 4 use diagonal blocks \(J_2/2\) and lower crossing \(\epsilon(1,-1)^t(1,-1)\). In block mean and difference bases the singular values are \(1,1,2|\epsilon|,0\). At \(1/2\) the margins hold, both \(Y,W\) have norm one, and the crossing has four nonzeros. Retain only one observed crossing edge with both diagonal blocks complete. This connected weak mask has the same sizes, yet orthogonality forces the entire crossing to vanish.

A smaller **weighted** witness is
\[
 25u=(15,12,16)^t,\quad25v=(9,12,20)^t,\quad
 25Y=\begin{pmatrix}15&20&0\\16&-12&15\\-12&9&20\end{pmatrix}.
\]
Here \(S=\{0\},T=\{0,1\}\), \(a=b=9/25\), \(Y^*Y=I,Yv=u\). Each side needs at least three vertices. Uniform square masses require \(|S|=|T|\), hence order four in that case.

### Exact refinement for sparse masks

Take a transport positive on the union of all usable edges by averaging one witness per usable edge. Contract the connected components of its support. Draw arrows from a row component to a different column component along observed edges. This graph is acyclic. A directed cycle could be opened by adding a small amount on each crossing edge and alternating subtraction and addition on positive paths from entering columns to exiting rows inside each component. This preserves all margins, a contradiction. The same path argument includes every observed internal edge in the usable support. Tight sets are precisely unions of row components closed under outgoing arrows. Indeed tightness forbids positive flow entering their neighborhoods from outside, and closed unions are balanced. The nonempty join-irreducibles are the successor closures of individual components, since every closed set is a union of these.

Apply the contraction identities to each successor closure and to that closure minus its initial component, then subtract. Each component's restricted \(v\) maps to its restricted \(u\), and conversely under the adjoint. Hence **each ordered pair of distinct components** separately has both weighted sums zero. Scaling entries by \(u_i v_j\) identifies the allowed block with zero-sum edge arrays. These have dimension \(e-p-q+c\) on a bipartite block with \(p+q\) vertices, \(e\) edges and \(c\) components including isolates. A spanning forest gives one alternating cycle per chord and leaf elimination kills the remaining forest. All small arrays of this kind are attainable together, since the normalized positive transport is strictly contractive on the complement of component means by §1.4. Therefore a given tight crossing can be nonzero **iff some constituent ordered component pair contains a cycle**. Sum the displayed dimensions over its pairs. This also explains why block size alone fails.

## 3. HO-3 | Exact signed and nonnegative minima

Write \(Z=D_u Y D_v\), so the affine constraints are the supported margins. Let \(f(Z)=\|Y-uv^*\|\), and denote its signed and nonnegative minima by \(\sigma_*,\sigma_+\). They exist by closedness and bounded sublevel sets. For a nonnegative routing the transition matrices \(K=D_a^{-1}Z,L=D_b^{-1}Z^t\) obey \(D_u K L D_u^{-1}=YY^t\). Thus the two-step gap uses \(1-\sigma^2\). Round 1's speedups use \(1-\sigma\).

### 3.1 KKT quantifiers

At a positive-orthant optimum \(Z_0\), let \(D\) be the linear space of supported zero-margin variations. An orthant KKT solution is a supporting functional \(g\) of \(f\) there and an array \(\mu\ge0\) supported at zero coordinates such that \(g|_D=\mu|_D\). A strict signed gap holds iff **no** such solution has \(\mu=0\). Indeed zero multipliers give signed global optimality by the supporting inequality. Conversely a signed optimum admits a support constant on the affine space. In particular any strictly positive optimum precludes a gap, also by taking a short segment toward a proposed better signed point.

For an elementary support argument, \(f\) is the maximum of affine forms from pairs of unit test vectors, with signs included. Project the convex hull of its active slopes onto \(D\). It intersects the cone of projected active coordinate functionals. Otherwise closest points of the compact hull and closed finitely generated cone give a separating direction in \(D\) with negative pairing on the hull and nonnegative on the cone (expand squared distances on segments). The cone is closed since one can eliminate dependencies with nonnegative coefficients until each representation uses an independent subset, of which there are finitely many. The hull is compact by the analogous affine-dependence elimination. A small step in the separating direction is feasible and lowers the maximum. Indeed slopes uniformly near the active set have negative pairing, and the compact remainder has a uniform value gap and bounded slopes. This contradicts optimality. The same proof without the orthant uses the zero cone. This supplies the stated KKT supports without differentiation.

If one optimum vanishes on an edge, deleting it preserves \(\sigma_+\). A positive multiplier in **one** solution is insufficient for strict improvement. At \(p=1/3\) below both a zero multiplier and a positive one exist. Deleting one edge need not eliminate all signed gains in an arbitrary graph. For example split the hub row of the \(p=1/9\) star into two identical-neighborhood rows of equal half mass. Dividing its flows equally preserves the norm by isometric embedding. The leaf test still lower-bounds the positive norm by \(7/8\) plus the sum of the two hub entries in flow units divided by \(1-p\), so both multipliers can be positive. Delete one hub-loop copy. Starting at the split optimum, decrease the other copy by \(\delta>0\), increase each of its two leaf spokes and each leaf-to-hub flow by \(\delta/2\), and decrease the leaf loops by \(\delta/2\). The leaf difference remains a separate singular mode, strictly reduced. The other residual modes start at most \(1/8\), and their changes are bounded by \(\delta\) times the fixed perturbation's Frobenius norm per unit \(\delta\). A sufficiently small signed step therefore still beats \(7/8\).

### 3.2 One pair of dual tests for all the stars

Place the hub first on both sides. There are \(d\ge2\) matched leaves, all hub spokes and the hub loop. Hub masses are \(p,q\) and the remaining mass on each side is uniform. Put \(t=Z_{00}\), \(s=\sqrt{pq}, k=\sqrt{(1-p)(1-q)}\). Every feasible routing has
\[
 f(Z)\ge\max(|L(t)|,|H(t)|),\qquad
 L=(1-p-q+t)/k,\quad H=(t-pq)/(sk).
\]
For \(L\), average the bilinear tests using the same unit leaf difference \((e_i-e_j)/\sqrt2\) on both sides over all unordered leaf pairs. The sum of leaf diagonal flows is \(1-p-q+t\), and off-diagonal leaf flows vanish. For \(H\) use the centered hub indicator divided by its standard deviation on each side, multiplied coordinatewise by \(u,v\) respectively. Its covariance is \(t-pq\). Both tests are norm-one functionals or averages thereof on **all** routings.

For the upper bound put \((p-t)/d\) in each hub-row spoke, \((q-t)/d\) in each hub-column spoke and \((1-p-q+t)/d\) on each leaf diagonal. The leaf differences map by \(L\), the centered hub vector maps by \(H\) to the corresponding left vector, and \(Wv=0\). These orthogonal spaces exhaust the domain. Thus the lower bound is attained for every signed \(t\), and for every nonnegative feasible \(t\in[\max(0,p+q-1),\min(p,q)]\).

The convex combination \((L-sH)/(1+s)=k/(1+s)\) is a **constant signed dual lower bound**. At
\[
 t_*=\frac{pq-s(1-p-q)}{1+s},\qquad \sigma_*=\frac{k}{1+s}
\]
both \(L,-H\) equal it. Since \(t_*<pq\) and \(1-p-q+t_*>0\), only \(t_*\ge0\) remains for nonnegative feasibility. When \(t_*<0\), the positive lower support \(L(t)=L(0)+t/k\) has multiplier \(1/k\) and equality is attained at zero. Indeed \(-H(0)<L(0)\) and \(H(0)<0\). This supplies both KKT certificates. At \(t_*=0\) either supporting combination works.

* **Weighted symmetric order three.** With \(p=q,d=2\), \(t_*=p(3p-1)/(1+p)\), \(\sigma_*=(1-p)/(1+p)=\rho\) from a singleton leaf. The positive answer is \((1-2p)/(1-p)\) below \(1/3\), and \(\sigma_*\) otherwise. At \(1/9\), \(t_*=-1/15,Y_{00}=-3/5\). The two norms are \(4/5,7/8\), difference \(3/40\), gap ratio \(8/5\). In general the ratio below threshold is \(2(1-p)/(1+p)\), tending to two. Removing the loop forces \(t=0\) even for signed flows. At \(1/9\) both minima then equal \(7/8\), and the new hub singleton has squared odds \(1/64\), leaving the maximum \(\rho=4/5\).
* **Asymmetric order three.** Move original row 2 first and use \(p=1/3,q=1/9\). Now \(L=(5+9t)/(4\sqrt3),-H=(1-27t)/4\). Singular values require absolute values. Only singleton leaves have a missing column, giving \(\rho^2=2/5\). The optimum loop flow is \((7-8\sqrt3)/117\). Thus
\[
 \sqrt{2/5}< (6\sqrt3-2)/13=\sigma_* < \sigma_+=5/(4\sqrt3).
\]
Squaring the middle term gives \((112-24\sqrt3)/169\). The comparisons reduce to \(120\sqrt3<222\) and \(1151<1152\sqrt3\). At \(-1/17\) the squared tests are \(361/867,121/289\). Their maximum is **\(121/289\)**, exceeding the printed \(3969/9488\) by \(1007/2742032\). This trial alone would certify only an upper bound on \(\sigma_*\).
* **Uniform order \(d+1\).** Put \(p=q=1/(d+1)\). Here the normalized entry \(Y_{00}=(2-d)/(d+2)\) differs from the flow \(t_*=Y_{00}/(d+1)\). The minima are \(d/(d+2),(d-1)/d\), strictly ordered for \(d>2\). Their gap ratio is \(2d/(d+2)\). A set of \(j\) leaves gives squared odds \(j(d-j)/(j(d-j)+d+1)\), maximal nearest \(d/2\) by completing the square. Sets containing the hub have full neighborhoods. Even \(d\) gives equality with \(\sigma_*\), odd \(d\) gives squared odds \((d-1)/(d+3)\), strictly smaller by \(4/((d+2)^2(d+3))\).

| \(d\) | \(\rho^2\) | \(\sigma_*\) | \(\sigma_+\) |
|---:|---:|---:|---:|
|3|1/3|3/5|2/3|
|4|4/9|2/3|3/4|
|5|1/2|5/7|4/5|
|6|9/16|3/4|5/6|

**Minimality checks.** With two rows \(W\) has rank at most one, so squared norm is squared Frobenius norm. Single-neighbor columns are fixed. On doubly allowed columns the first-row allocations \(z_j\) minimize a constant multiple of \(\sum (z_j-a_1 b_j)^2/b_j\) for a prescribed sum. Weighted Cauchy gives \(z_j/b_j\) constant, in \([0,1]\) by nonnegative feasibility. Transposition handles two columns. For uniform 3 by 3 strict Hall the holes are a matching, of sizes \(0,1,2,3\) with counts \(1,9,18,6\). No holes allow the mean matrix. One hole allows the single-cell correction in §5 (the incident entries become \(1/2\), the four others \(1/4\)). Two holes give the threshold star. Three holes give the design below. All 34 have zero gap.

## 4. HO-4 | Design rigidity and cycles

Take a simple \(k\)-regular square bipartite incidence matrix \(A\) of order \(v>1\), \(1\le k\le v\), uniform masses. Write \(J\) for all ones. If \(AA^*=(k-\lambda)I+\lambda J\), row sums give \(k(k-1)=\lambda(v-1)\). For \(W=A/k-J/v\),
\[
 WW^*=\frac{k-\lambda}{k^2}(I-J/v),\qquad
 \frac{k-\lambda}{k^2}=\frac{v-k}{(v-1)k}.
\]
This equals the singleton wall, so both optimized norms and the maximum cut bound coincide. It covers the stated complements of matchings and projective planes with parameters \((7,3,1),(13,4,1)\).

**Converse even with arbitrary signed or complex weights.** Row sums one and Cauchy imply \(\|Y\|_F^2\ge v/k\), with equality only at \(A/k\). The margin identities give
\[
 v/k-1\le\|W\|_F^2\le(v-1)\|W\|^2.
\]
Saturation of the singleton wall forces both equalities. The positive slack \(\rho^2(I-J/v)-WW^*\) has trace zero, hence vanishes (all diagonals vanish, then all two-coordinate tests force off-diagonals zero). Expanding gives the design identity. For \(1<k<v\) this is exactly a symmetric BIBD, with the transpose identity following by invertibility on the mean-zero space. Include permutations and complete masks as degenerate cases if the design convention excludes them. Exhaustive labeled enumeration for orders 2 through 5 gives 306 saturating out of 4,476 positive-degree regular masks, including degeneracies.

**Cycles.** Index rows by consecutive edges of an \(m\)-gon and columns by vertices. Averaging over rotations and reflections preserves the margins and cannot increase the norm, so the optimum puts \(1/2\) at either endpoint. The Fourier vectors \((1,\zeta^j,\ldots,\zeta^{(m-1)j})\), \(\zeta=e^{2\pi i/m}\), are orthogonal by the finite geometric sum. The singular values are \(|1+\zeta^j|/2\). Removing the constant leaves \(\sigma_*=\sigma_+=\cos(\pi/m)\). For \(j\) chosen edges, at least \(j+1\) vertices occur when \(0<j<m\), attained by a run. Maximize \(j(m-1-j)/(j(m-1-j)+m)\). Thus \(\rho^2=(m-2)/(m+2)\) for even \(m\), and \(\rho=(m-1)/(m+1)\) for odd \(m\).

For \(m=3,4,6\) the squared pairs (spectral, cut) are \((1/4,1/4),(1/2,1/3),(3/4,1/2)\). For all \(m\ge4\), \(1-\rho\ge2/(m+2)>\pi^2/(2m^2)\ge1-\cos(\pi/m)\), using \(\pi^2<10\) and \(4m^2>10(m+2)\). The elementary unit-circle sector bounds \(\sin x<x<\tan x\) squeeze \(\sin x/x\) to one as \(x\to0^+\) since \(1-\cos x=2\sin^2(x/2)\le x^2/2\). Hence \(m(1-\rho)\to2,\ m^2(1-\sigma_*)\to\pi^2/2\), proving the \(4m/\pi^2\) asymptotic without calculus.

## 5. HO-5 | Arbitrary rank, noncommutation, and endpoint cases

Let \(P=UU^*,Q=VV^*, A=U^*E_SU,B=V^*E_TV\). Thus \(0\preceq A,B\preceq I\). We use \(\|\cdot\|\) for operator norm on matrices and Euclidean norm on vectors.

### 5.1 Direct expansion

Multiplying \(\mathcal P_{\mathcal T}Y=PY+YQ-PYQ=F\) on the right by \(V\) gives \(YV=U\), and on the left by \(U^*\) gives \(U^*Y=V^*\). Conversely substitution gives the projection identity. Thus \(W=Y-F=(I-P)Y(I-Q)\).

For \(X=E_SU-UA,\ Z=E_TV-VB\), direct multiplication gives \(X^*X=A-A^2,\ Z^*Z=B-B^2\). The four terms of \(X^*WZ=X^*YZ\) are, in order,
\[
 U^*E_SYE_TV=A,\quad -U^*E_SYVB=-AB,\quad
 -AU^*YE_TV=-AB,\quad +AU^*YVB=+AB .
\]
The first uses \(E_SYE_C=0\). Consequently
\[
 (Xc)^*W(Zd)=c^*A(I-B)d,\quad
 |c^*A(I-B)d|^2\le\|W\|^2[c^*A(I-A)c][d^*B(I-B)d].
\]
No interchange of \(A,B\) occurred. Using the complementary column restriction changes the sign because \((I-Q)E_CV=-Z\).

### 5.2 Whitened compression and sharp extension

First assume \(A\prec I,B\succ0\). Write \(O=A(I-A)^{-1}\), \(R=(I-B)B^{-1}\). On the ranges of the two Gram matrices the whitened map is
\[
 [A(I-A)]^{-1/2} A(I-B)[B(I-B)]^{-1/2}=O^{1/2}R^{1/2}=K.
\]
Use zero on the kernels. Factors only cross functions of **the same** matrix. Thus \(K^*K=R^{1/2}OR^{1/2}\), \(KK^*=O^{1/2}RO^{1/2}\). The squared norm is \(\lambda_{\max}(OR)\). The product need not be Hermitian. To see the spectral identity including zeros, eliminate either diagonal identity block of the matrix with block rows \((I,tD),(E,I)\) to obtain \(\det(I-tDE)=\det(I-tED)\). Apply this with \(D=O^{1/2},E=O^{1/2}R\). In particular if \(B\prec I\) also, \(R=\mathrm{Odds}(B)^{-1}\). At eigenvalue one of \(B\) use \(R\) directly.

Here is a second derivation giving **equality for any single missing rectangle**. Write \(L=U_S,N=V_C\) in local coordinates, and \(J_S,J_C\) for coordinate inclusions. Set
\[
 D=(I-P)J_S,\quad E=(I-Q)J_C,\quad G=D^*D=I-LL^*,\quad H=E^*E=I-NN^* .
\]
The missing block prescribes \(D^*WE=-LN^*\). When \(G,H\) are positive definite the exact variational supremum over supported vectors is
\[
 \sup_{x,y\ne0}\frac{|x^*LN^*y|}{\sqrt{x^*Gx}\sqrt{y^*Hy}}
 =\|G^{-1/2}LN^*H^{-1/2}\|.
\]
Indeed substitute \(G^{1/2}x,H^{1/2}y\). The two tall factors have Grams \(L^*G^{-1}L=O,\ N^*H^{-1}N=R\), since \(GL=L(I-A), HN=NB\). Removing their isometric factors gives \(\|K\|\). This also proves that kernel components omitted in §5.1 cannot improve the quotient. For exactly this missing rectangle choose
\[
 W_0=-D G^{-1} L N^* H^{-1} E^* .
\]
It is normal and has the prescribed block. Its norm equals the supremum since \(DG^{-1/2},EH^{-1/2}\) are isometries. Additional holes can force a larger norm. For a single cell this gives
\[
 W_0=-\frac{F_{ij}(I-P)e_i e_j^*(I-Q)}{(1-P_{ii})(1-Q_{jj})},
 \qquad \|W_0\|^2=\frac{|F_{ij}|^2}{(1-P_{ii})(1-Q_{jj})}.
\]
All 36 deletions were solved independently. Zero numerator can give rank zero. The same proof treats rectangular dimensions and complex frames.

### 5.3 Order without a commutation hypothesis

For \(A,B\prec I\), subtraction of resolvents gives
\[
 \mathrm{Odds}(B)-\mathrm{Odds}(A)
 =(I-B)^{-1}-(I-A)^{-1}
 =(I-B)^{-1}(B-A)(I-A)^{-1}.
\]
The middle expression proves Hermiticity. For \(X,Y\succ0\), completing the square in the block matrix with rows \((X,I),(I,Y^{-1})\) gives either Schur complement \(X-Y\) or \(Y^{-1}-X^{-1}\). Both test the same positivity, strict or weak. Apply to the two resolvents. With \(0\prec B\prec I\), congruence by \(\mathrm{Odds}(B)^{1/2}\) shows \(K^*K\preceq I\) iff \(O\preceq\mathrm{Odds}(B)\), and likewise strictly. This proves both directions by elementary algebra. The reversed subtraction gives the opposite order.

A simpler test covers **all endpoints**. Define wall \(w\) as the least \(s\ge0\) bounding \(|x^*LN^*y|\le s\|Dx\|\|Ey\|\) for all \(x,y\), infinite if none. Then
\[
 w\le1\iff
 \begin{pmatrix}G&-LN^*\\-NL^*&H\end{pmatrix}
 =I-\binom{L}{N}\binom{L}{N}^{*}\succeq0
 \iff L^*L+N^*N\preceq I\iff A\preceq B .
\]
The first equivalence follows from the quadratic discriminant after phasing and scaling one vector (or \(2ab\le a^2+b^2\)). The second follows by eliminating either identity block of the corresponding two-by-two dilation. If \(G,H\succ0\), whitening gives the strict version \(w<1\iff A\prec B\), including \(A\) singular and \(B\) with eigenvalue one.

If \(G\) or \(H\) is singular, finiteness requires and suffices that \(LN^*\) annihilate \(\ker H\) and its adjoint annihilate \(\ker G\). Equivalently \(\ker(I-A)\subseteq\ker(I-B)\) and \(\ker B\subseteq\ker A\), by identifying \(\ker G=L\ker(I-A)\) and \(\ker H=N\ker B\). Failure precludes even tangent feasibility. Otherwise restrict the Gram formulas and extension to the orthogonal complements of the kernels, or use inverse zero on the kernels. The shared one and zero directions reduce both \(A,B\). Remove \(\ker(I-A)\oplus\ker B\) in latent space, and apply the regular formulas on the remainder, with empty norm zero. Strictness holds there iff \(B-A\) is positive definite **there**. A zero denominator in a one-cell problem likewise requires zero numerator, then \(W=0\) suffices. For \(U=V=I_2\), only \((0,1)\) missing, \(Y=I_2\) has \(W=0\), yet \(A=B=\operatorname{diag}(1,0)\). Full neighborhoods impose only \(I-A\succeq0\).

In particular the strict equivalence concerns the **cut wall**, or the minimum over a lone missing rectangle. It cannot identify the norm of an arbitrary feasible \(W\), nor guarantee simultaneous feasibility below one for multiple blocks.

### 5.4 A failed recipe and an inverse-free repair

Round 1 requires \(z^*(O-\mathrm{Odds}(B))z>0\) and sets \(c=(I-A)^{-1}z,d=B^{-1}z\). This is insufficient. Take
\[
 A=\operatorname{diag}(1/10,9/10),\quad B=\operatorname{diag}(1/2,7/8),\quad z=(1,1)^t .
\]
These are realizable by stacking the square roots of each matrix and its complement. The odds are \((1/9,9),(1,7)\) on the diagonal. The prescribed vectors give squared residual lengths \(82/9,8/7\), and cross term \(1/9+9/7\), whose square is smaller than their product. The proposed direction has no descent. Indeed the lower supporting functional \(F+W\) can take a normal contraction attaining the normal nuclear norm on this direction, so convexity excludes descent at every positive step. In the interior, changing \(d\) to \((I-B)^{-1}z\) works, as then the cross term and first squared length both equal \(z^*Oz\), greater than the second squared length \(z^*\mathrm{Odds}(B)z\).

**Preferred repair, including singular endpoints.** Pick any \(z\) with \(z^*(A-B)z>0\). Set \(x=E_SUz,\ y=E_CVz,\ \Delta=-xy^*\). Expanding the squares gives
\[
 2\operatorname{Re}(x^*F y)-\|(I-P)x\|^2-\|(I-Q)y\|^2
 = z^*(A-B)z+\|(A-B)z\|^2>0 .
\]
Indeed the left matrix is \(2A-AB-BA-A+A^2-B+B^2\). The normal cost for this rank-one \(\Delta\) is at most half the sum of those two squared residuals. Thus the support is valid and there is a strict margin. On Circ6 with offsets \(0,1,3\) the violating row sets are exactly \(\{1,4\},\{1,2,4\},\{2,3,5\}\). For the first, \(z=(-6/5,1)^t\) works. Round 1's code comment suggests \(\{0,3,4\}\), where the actual \(B-A=\operatorname{diag}(4/9,5/18)\).

### 5.5 Finite descent lemma for both ranks

Given any unobserved \(\Delta\), write \(B_0=(I-P)\Delta(I-Q)\) and let \(c_0\) bound \(\|B_0\|_*\) from above. Suppose \(\beta=-\langle F,\Delta\rangle-c_0>0\). With \(L=U\sqrt\Sigma,R=V\sqrt\Sigma\) put
\[
 G_1=\Delta V\Sigma^{-1/2},\qquad H_1=(I-Q)\Delta^*U\Sigma^{-1/2},\quad
 q_0=\|G_1\|_F^2+\|H_1\|_F^2 .
\]
Expand exactly
\[
 M+t\Delta=(L+tG_1)(R+tH_1)^*+tB_0-t^2G_1H_1^* .
\]
The factor inequality gives for \(t>0\)
\[
 \|M+t\Delta\|_*\le\|M\|_*-t\beta+t^2 q_0 .
\]
Here \(\langle L,G_1\rangle=\langle F,\Delta\rangle,\langle R,H_1\rangle=0\), and \(q_0>0\) by the strict margin. Use \(t=\beta/(2q_0)\). This proves actual strict decrease with no differentiability, separation theorem, or appeal to dual attainment. For \(\Sigma=I\) all these checks use rational arithmetic on rational inputs.

## 6. HO-6 | Exact obstruction and smaller replacements

### 6.1 The six-row data

Use offsets \(j-i\bmod6\in\{0,1,2,3\}\). Here are the scaled frames and a short feasible solution for direct integer verification.
\[
 6U=\begin{pmatrix}1&3\\2&-3\\2&3\\3&2\\3&-2\\3&-1\end{pmatrix},
 \quad30V=\begin{pmatrix}17&-6\\15&5\\5&-15\\-6&-17\\1&-18\\18&1\end{pmatrix},
 \quad100Y=\begin{pmatrix}
 -110&159&-3&0&0&0\\0&30&110&0&0&0\\0&0&0&-156&64&0\\
 120&0&0&64&-156&0\\0&260&0&0&120&-140\\30&-233&-39&0&0&260
 \end{pmatrix}.
\]
The column Grams before division are \(36I,900I\). Maximum squared row length is \(13/36\) for both, so coherence is \(13/12\). Multiplication gives \(YV=U,Y^*U=V\). Independently the verifier solves the normal equations on the 12 holes. Their projected coordinate matrices have invertible Gram, so there is no nonzero tangent matrix supported on the holes. There are 24 observations and tangent dimension \(2(6+6-2)=20\).

**Corrected cut ledger.** In either orientation the missing neighbors of a row form a consecutive pair. A nonempty common missing neighborhood occurs for the six singletons and six cyclically consecutive pairs only. A set of five has full neighborhood, with \(I-A\) of rank one. All other full-neighborhood proper sets have positive definite \(I-A\) since any two remaining rows are independent.

| Both directions counted | Number | Strict \(B-A\) |
|---|---:|---:|
| Nonempty missing rectangle |24|24|
| Full neighborhood, complement at least two |88|88|
| Full neighborhood, complement singleton |12|0|
| Total |124|112|

Thus 112 is the number of positive definite comparisons **among all 124**, and the claimed 112 nonempty missing rectangles do not exist. There are 62 proper nonempty subsets per side. Counting both directions can repeat a rectangle. The minimum determinant among the 24 is \(83/1296\). Every trace and determinant there is positive. Eighteen pairs fail to commute, twelve allow both full odds in the resolvent check. The squared wall has rank-at-most-one product and maximum \(3511/5005\), giving a norm between \(0.837555\) and \(0.837556\). These values use the extended formulas of §5. The example refutes sufficiency for strictness on nonempty rectangles. Requiring strictness on **every** proper subset is impossible at rank at least two in square dimensions at least two, since omitting one row gives \(B-A\preceq I-A\) of rank at most one on the right.

**Variational certificate.** Let \(P'=I-P,Q'=I-Q\) and
\[
 200D_q=\begin{pmatrix}
 0&0&0&0&49&64\\-135&0&0&0&0&-166\\-44&-199&0&0&0&0\\
 0&-216&49&0&0&0\\0&0&53&-59&0&0\\0&0&0&-105&-72&0
 \end{pmatrix},\qquad
 100S_q=\begin{pmatrix}59&160&11&-2\\37&-97&-7&-1\\-16&194&7&-3\\-42&152&12&-3\end{pmatrix}.
\]
Set \(L_q=P'_{:,0:4}S_q\) using the first four columns. Solve \(L_q R_q^*=P'D_q Q'\) by row elimination. There are four independent pivots and all six rows agree, so this defines the same \(R_q\) uniquely without Round 1's inverse construction. Exact results are
\[
 g=-\langle F,D_q\rangle=3999/4000,\qquad
 c=\tfrac12(\|L_q\|_F^2+\|R_q\|_F^2)=135395056062845371/169516962737424000.
\]
The actual identities are \(\mathcal P_\Omega D_q=0,\ \langle Y,D_q\rangle=0,\ \mathcal P_{\mathcal T}D_q\ne0\). In fact \(\langle F,D_q\rangle\ne0\) rules out the proposed zero tangent part and the proposed equality of pairings. The factor cost bounds the nuclear norm of **the normal projection**, not the full perturbation. For every supported tangent solution, including complex ones,
\[
 g=\langle W,P'D_q Q'\rangle=\langle W,L_qR_q^*\rangle\le\|W\|c,\qquad
 g/c=\frac{169474583496739644}{135395056062845371}>1.251704>5/4.
\]
The last inequality follows by integer cross multiplication. The inequality before it follows by Cauchy and AM-GM on columns. Section 5.5 gives a strictly better primal completion with \(\Delta=D_q\). No bug was found in the actual triple.

### 6.2 Minimal square, regular and perfectly incoherent

Delete the diagonal on order four. Take
\[
 2U=\begin{pmatrix}1&1\\-1&1\\1&1\\-1&1\end{pmatrix},\quad
 10V=\begin{pmatrix}-1&7\\1&7\\-7&-1\\-7&1\end{pmatrix},\quad
 125Y=\begin{pmatrix}0&72&-100&21\\72&0&-21&100\\75&28&0&-96\\28&75&96&0\end{pmatrix}.
\]
Both column Grams after normalization are identity and every leverage is \(1/2\). Multiplication gives the two tangent equations. All nonempty rectangles are single cells. The diagonal of \(F\) is \((3,3,-4,4)/10\), so the wall norms are \(3/5,3/5,4/5,4/5\). Equivalently \(B-A\) has trace one and determinant \(1/4-|F_{ii}|^2>0\). The projected hole matrices are independent, hence tangent injectivity holds too.

For \(D=\operatorname{diag}(-1,-1,7,-7)\),
\[
 -\langle F,D\rangle=31/5,\qquad
 P'DQ'=\tfrac14(1,1,-1,-1)^t(-1,-1,-7,7).
\]
The latter has nuclear norm \(2\cdot10/4=5\), forcing \(\|W\|\ge31/25\). For the displayed \(Y\), let \(a=(1,1,-1,-1)^t,b=(1,-1,-1,1)^t\). Direct multiplication gives \(WW^*=(31^2 aa^*+17^2 bb^*)/(4\cdot25^2)\). Thus **the exact optimum is \(31/25\)**. There are 12 observations, equal to tangent dimension. The search varied two rotations over four Pythagorean choices each, with 12 failures of contractibility in 16 cases. This example has coherence one, the smallest possible.

### 6.3 Minimal rectangle and two-hole square with surplus observations

Delete only \((0,0),(1,1)\). Use
\[
 3U=\begin{pmatrix}1&-2\\-2&1\\2&2\end{pmatrix},\quad
 5V=\begin{pmatrix}0&3\\3&0\\0&4\\4&0\end{pmatrix},\quad
 60Y=\begin{pmatrix}0&36&-50&-2\\36&0&-2&-50\\36&36&23&23\end{pmatrix}.
\]
The column Grams are identity after scaling and the tangent equations hold. Each hole has \(|F_{ii}|=2/5\), residual diagonal factors \(4/9,16/25\) and wall \(3/4\). Thus both pass strictly. Put ones on the two holes in \(D\), zero elsewhere. Then \(P'=hh^*\) with \(h=(2,2,1)^t/3\). The first two projected column coordinates \(Q'e_0,Q'e_1\) are orthogonal with length \(4/5\). Consequently
\[
 -\langle F,D\rangle=4/5,\qquad
 \|P'DQ'\|_*^2=128/225,\qquad
 \min\|W\|^2=9/8>1 .
\]
The pairing proves the lower bound and the displayed \(Y\) attains it by direct Frobenius norm since \(W\) has rank one. For a rational cost in §5.5 use \(34/45\) since its square exceeds \(128/225\) and it is less than \(4/5\).

**Direct rational alternative for Lean.** Write \(k=(32,32,-24,-24)^t/75\), \(L_0=h(2/5,4/5)\), \(R_0=k(1/2,1)\). Then \(L_0R_0^*=hk^*=P'DQ'\) with cost \(34/45\). Take \(G_1=DV,H_1=Q'D^*U\) as in §5.5. Concatenate columns to form
\[
 L'=[U+G_1/64,\ L_0/8,\ G_1/64],\qquad
 R'=[V+H_1/64,\ R_0/8,\ -H_1/64].
\]
The exact product is \(F+D/64\) and the exact factor cost is **\(307147/153600<2\)**. This proves nonoptimality by two small rational identities.

Replacing the last row of \(U,Y\) by two rows weighted \(3/5,4/5\) is an isometric embedding. It preserves the two holes, their projected coordinate Grams, the lower certificate and the attaining norm. This yields a 4 by 4 example with **14 observations exceeding tangent dimension 12**. In both examples the projected holes are independent, so restriction is injective on the tangent space. A single missing cell cannot do this by §5.2.

**Minimality under the stated tangent feasibility and strict nonempty cut hypotheses.** If a side has dimension two at rank two, its residual projector vanishes and every tangent solution is \(F\). In 3 by 3 both residual projectors have rank one. Write every normal correction as \(\alpha h k^*\) for fixed unit generators. At any hole with nonzero \(h_i k_j\) the magnitude \(|\alpha|\) equals that single-cell wall, strictly below one. Singleton cell tests follow from the neighborhood tests by enlarging \(T\) to the complement of the chosen column. If no such hole exists, feasibility implies \(F\) already vanishes on all holes. Thus a contractive certificate always exists, which certifies optimality by the polar pairing. This proves smallest square order four and smallest rectangular dimensions three by four up to transpose for **failure of optimality**. It does not assert a uniqueness theorem for unrelated masks.

### 6.4 Mandatory negativity

Assume \(Y\ge0\) and a common positive paired direction \(u_1=Uc_1>0,v_1=Vc_1>0\) with unit \(c_1\). For a unit \(c_2\perp c_1\) set \(u_2=Uc_2,v_2=Vc_2\). The transport \(Z_{ij}=u_{1i}Y_{ij}v_{1j}\) has the correct squared margins. The identity
\[
 \sum Z_{ij}|u_{2i}/u_{1i}-v_{2j}/v_{1j}|^2
 =\|u_2\|^2+\|v_2\|^2-2\operatorname{Re}(u_2^*Yv_2)=0
\]
forces equality of ratios on each support component. There is no requirement that the ambient mask be disconnected. If there are more than \(r\) distinct ratios on either side, the component restrictions of \(v_1\) span an isometric subspace for \(Y\) of dimension greater than \(r\), since the equations hold separately on components. It contains a nonzero vector orthogonal to \(V\). Thus \(\|W\|\ge1\), with equality by §1.4's contraction identity. In fact the same reasoning uses distinct **tuples** of ratios across a whole orthogonal basis. The implication concerns real entrywise nonnegativity, even on the complete mask.

For the supplied six-row example the common positivity hypothesis fails. If \(Uc>0\), then \(c_1>0\) by pairing with the first positive column, and \(c_2/c_1>-1/3\) from row zero. Row three of \(V\) requires \(c_2/c_1<-6/17\) for \(Vc>0\). More directly \(Y^*U_{:,0}=V_{:,0}\) has a negative coordinate on the right, impossible for any nonnegative \(Y\). Thus **even non-strict tangent feasibility with nonnegative entries fails** here. A valid illustration of the ratio theorem takes \(V=U=U_6\) instead. All six ratios are distinct, so only diagonal support is possible, and the identity is feasible but non-strict. Merely counting ratios without checking the positivity hypotheses was an incomplete test.

## 7. Reproducibility and attribution

The independent verifier uses only standard-library integers and fractions for mathematics, including coefficient pairs for \(\mathbb Q(\sqrt3)\). It consumes no Round 1 source, output or modules. The fixed input frames, witness constants and published counts are data. The code builds actual transports, computes equality classes, solves for normal corrections via projected-hole Grams, recovers the published right factor by independent elimination, and checks exact upper **and** lower norms via singular PSD slacks. Additional rational full-rectangle tests for ranks 2 to 5 compare all power sums up to ambient dimension and check strict and weak orders with noncommuting inputs. A finite test suite supports the proofs and does not establish their universal quantifiers.

Run each command from this directory.

    python3 -I -B verify_strike17_round2_astra.py
    python3 -I -O -B verify_strike17_round2_astra.py
    python3 -I -B -W error verify_strike17_round2_astra.py

All three returned zero with byte-identical stdout on Python 3.14.8. SHA-256 of stdout is **d6b5c07f664bad4606613682cc425eb5eebf55e68e8e427d3b5e05faabf18b76**. Static syntax inspection found zero bare assertions and zero float literals. All **16/16** mutations were rejected by their intended checks, including the incorrect asymmetric value, wrong descent direction, cut count, either variational factor, support, tangent equations and an excessive claimed norm lower bound. Mutations run by default.

**Round 1 script audit.** A separate rerun reproduced 63/63 and its published ordinary stdout digest in all three modes. With the fault option the matching three-mode digest was 721b54b374eea57f62dbe08a10a4d787965a9a15deea94f706c8e87425de617d. The script actually enumerates three profiles per order, despite the introductory four-profile claim for order three. It classifies via Hall, without testing equality propagation. Its cut test checks an aggregate total of 124 and full-neighborhood semidefiniteness. It never checks the printed assertion of 124 strict cuts or the treatise's 112 nonempty rectangles. A positive count of successful resolvents is weaker than verifying every applicable one. Its asymmetric trial uses the correct maximum internally. The algebraic comparisons of proposed optima alone do not establish optimality. A failed norm bound at an arbitrary small offset is only a bracket. Some status strings are unconditional. Floating-point formatting occurs in Round 1 even though the main comparisons are rational. Its PF mutation checks a list of ratios only.

**Prior-art caution.** The novelty labels are provisional. In particular [Capponi and Stojnic, equations 17–19 and 27](https://arxiv.org/pdf/2401.00578#page=11) already study the product of two projected Gram factors for one missing block. In our nonsingular notation the least-norm lift of \(L\) through a restricted complementary isometry \(D^*\) is \(DG^{-1}L\), with Gram \(O\), and similarly the other Gram is \(R\). This is concrete overlap with the central product in HO-5. Do not claim first discovery of that spectrum. The general cut interpretation, endpoint statements and explicit counterexamples should be evaluated separately. The [Xiao–Boyd averaging problem](https://web.stanford.edu/~boyd/papers/fastavg.html) and [Haemers interlacing bounds](https://www.sciencedirect.com/science/article/pii/0024379595001992) supply related background. [Cossé and Demanet](https://arxiv.org/abs/1801.00368) study a two-round semidefinite relaxation, and [Yan et al.](https://arxiv.org/pdf/2612.05894) study random observation guarantees. Those subjects alone do not substantiate attribution of the entire deterministic Hall equivalence to those papers. This is a targeted provenance check, with no priority claim for HO-1 through HO-6.

## 8. Round 3 | Zero-Mathlib theorem specifications

Use finite arrays indexed by separate row, column and rank types. Define dot, squared length, matrix product, transpose, coordinate masking, and Frobenius pairing by finite sums. Use rational inequalities after clearing positive denominators. For a real matrix let **BoundSq**\((W,s)\) mean \(s\ge0\) and \(\|Wh\|^2\le s\|h\|^2\) for every rational vector \(h\). Use PSD as nonnegativity of a quadratic form, PD as strict positivity for nonzero inputs. Explicit rational sums of squares or weighted LDL factors avoid square roots. For complex algebra use conjugation and real pairings. No Lean build was run.

| Suggested declaration | Precise hypotheses and conclusion |
|---|---|
| hall_transport | Nonnegative equal total margins and Hall on all row sets imply existence of a supported nonnegative transport. Induct as in §1.2. |
| connected_factor_unique | Positive normalized margins, a transport, graph connectivity, observed unit inner products of scaled factors, weighted squared cost at most two imply every scaled row and column vector is equal and unit. |
| scalar_cut_bound_sq | Positive unit \(u,v\), support, both tangent equations, BoundSq on the residual imply \(a^2(1-b)^2\le s\,a(1-a)b(1-b)\). |
| hellinger_step_sq | \(x>y\ge0,\ 2xt=x-y\) imply \(0<t<1,\ 4y<(2-t)^2x\). Separately certify the two-by-two trace and squared determinant. |
| tight_meet_join | Weak Hall and two tight sets imply tight union, tight intersection and equality of intersection neighborhoods. |
| crossing_zero_sums | Supported contraction with both margin equations and tight cut implies both weighted crossing sums vanish. Instantiate §2's two witnesses and one-edge obstruction. |
| star_lower_forms | Given margins and star support, leaf-difference average and centered hub covariance are the two forms in §3.2. Their signed convex combination is constant. Under \(t\ge0\) the leaf form is at least its intercept. |
| star_exact_instances | Instantiate \(p=q=1/9\), \(p=1/3,q=1/9\), and \(p=q=1/(d+1)\). Verify each symmetric-leaf upper Gram decomposition, the two supports, and integer maximization of \(j(d-j)\). Use pairs \(a+b\sqrt3\) with squared comparisons after signs. |
| regular_wall_rigidity | Regular mask, signed unit sums and BoundSq at \((v-k)/((v-1)k)\) imply \(kY=A\) and constant row intersections. Reverse by the design Gram identity. |
| tangent_cut_compression | Isometric frames and supported tangent equations imply the three Gram and cross identities of §5.1. Deduce the squared bilinear bound for every \(c,d\). |
| resolvent_order | With explicit two-sided inverses of positive definite complements, prove the subtraction identity and the strict and weak Schur equivalences. |
| rectangle_extension | Given invertible local Grams, verify \(D^*W_0E=-LN^*\), normality, and the one-cell squared bound. Encode the general weak threshold by the block PSD equivalence in §5.3. |
| common_vector_descent | If \(z^*(A-B)z>0\), the supported rank-one direction in §5.4 has strictly positive twice-gain minus projected squared costs. No inverse assumptions. |
| finite_factor_descent | For \(M=UV^*\), supplied normal factors with cost smaller than gain imply an explicit feasible alternative of factor cost below \(r\) at §5.5's rational step. Use a positive rational square step below \(\beta/q_0\) to concatenate all factors over the rationals, as in §6.3. |
| rank_two_two_holes | Verify §6.3's integer arrays, margins, strict singletons and rank-one normal Gram. Deduce \(s\ge9/8\) for every supported tangent solution satisfying BoundSq. |
| rank_two_regular_four | Verify §6.2's arrays and outer product. Deduce \(625s\ge961\) and the matching upper decomposition. |
| rank_two_circ_six | Verify §6.1's short tangent solution, 24 strict nonempty comparisons, 100 full comparisons including 12 singular, and the two-factor cost identity. Deduce \(16s>25\). |
| ratio_components | Given common positive paired first direction and a second unit direction, prove zero weighted sum of squared ratio differences. More than \(r\) components yield a nonzero vector in the component span annihilated by \(V^*\), contradicting BoundSq with \(s<1\). |

**Recommended first target.** The two-hole example uses only two nontrivial cut inequalities up to transpose. The regular order-four example offers the smallest square with coherence one. Start with their factor inequalities and the finite-step lemma. An exact rational factor cost below \(r\) plus the polar lower bound \(r\) on the target is already a primal refutation. Formalizing existence of balanced SVD factors for arbitrary real completions, compactness for KKT, and the Fourier asymptotic would require additional infrastructure. A proof of rational witness identities alone does not supply those interfaces.
