# LPI-158 · What the Green matrix remembers about arithmetic information

**The common mechanism is minimum-norm interpolation in a finite Hilbert space.** Restrict the data and the Gram matrix restricts with them. The inverse form then minimizes over the forgotten coordinates. Carry one more vector, the information point, and the same operation measures exactly how much of it the remaining data can recover.

There is a constructive converse. **Every finite positive network has a scaled Green Gram inside a single full-norm prime-residue chart**, including networks with cycles. Encode the floating components of spanning two-forests by disjoint intervals of logarithmic measure. In this particular construction a simple graph recovers all the information precisely when it is a tree and every hidden vertex has degree two. The detector is a **nonnegative residual**, even when a geodesic comparison matrix has a negative eigenvalue.

| Result | Exact prediction | Where to try to break it |
|---|---|---|
| A. Trace and information | Only the restriction of the covariance is needed to recover the entire grounded response. A joint Gram certifies the budget. | Square with opposite taps, all subsets of a weighted tree, product grid |
| B. Two different changes of kernel | The path excess is a squared circulation norm entry by entry. Its matrix has both signs on a cycle. Squaring path lengths is a second operation. | Tripod, triangle, all cycle lengths, \(K_{2,3}\) |
| C. Weighted prime powers | Every skipped block loses a sum of squared differences of digit weights divided by their squared length. | Unit weights give zero loss with the last tap retained |
| D. Two-forest arithmetic chart | Lost energy is the hidden inverse precision applied to deviations of expected spanning-tree degrees from two. | Degree-three or higher hidden branch, parallel edges, a different presentation of \(K_4\) |
| E. Optimal arithmetic observations on a cycle | At fixed tap count, exactly the balanced circular gaps maximize the recovered information. | All placements on \(C_3,\ldots,C_9\) |

The classical linear algebra and the forest inclusion formula are prior mathematics. The new claims here are deductions for this bridge, especially C–E and the exact distinctions in B. No priority claim is made. Proofs below cover the quantified statements. The rational program checks finite instances. The appendix contains six compiled Lean lemmas and identifies what remains to formalize.

## Evidence at \(T^0\)

Paths on the arithmetic side are relative to [the portal](../../). Short names used below are as follows.

* [LPI-157 report](../REPORT_NT_TO_PHYSICS_CONTINUUM.md) §§1 and 3 and [its verifier](../verify_lpi157.py) separate the grounded response from the full boundary matrix and require an extra entropy certificate. I reran all six sections against the PR #70 verifier extracted from git. The original 120 chains and 1,434 nonempty tap choices passed.
* [U, UniversalCurvatureRigidity.lean](../../astra_unlocks/LPI153_UNIVERSAL_LAW/UniversalCurvatureRigidity.lean) lines 26–92, 108–235, 509–582, 640–829 and 939–966 give the cone defect, splitting, signed tests, height, clocks and tripod. [B, BrownianGramDirichlet.lean](../../astra_unlocks/STRIKES_LPI152/BrownianGramDirichlet.lean) lines 34–76, 113–177 and 238–246 give the difference matrices, inverse and Gibbs clock. U contains an adaptation of B.
* [R, the arithmetic source tree](../../repo/src/New/) was at `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`. In particular `ModP/DigitProfile/Integral.lean` lines 35–39 and 161–167 define the Haar pairing and mass. `Lift/DigitPoint/DigitFiltration.lean` line 328 defines `HasFullNorm`. `Lift/FullNorm/Rules.lean` lines 71–80 and 412–419 supply the pairing and uniform-box rules. The entropy convention is in [Lib/Entropy/Basic.lean](../../repo/src/Lib/Entropy/Basic.lean) lines 129–145.
* The [continuum checkout](https://github.com/Foundation-0/continuum/tree/1f61088aae6cfa7eff5ad767bc5c8119c0cea06d) was on `1f61088`. I read [PR #70](https://github.com/Foundation-0/continuum/pull/70) from merge `4e222a8` in local git. Its [Network/Energy.lean](https://github.com/Foundation-0/continuum/blob/4e222a8/studies/thomson-schur-resistance-gram/Network/Energy.lean#L25-L52) uses vertex-by-edge incidence, transposed relative to this report. [Network/Reduction.lean](https://github.com/Foundation-0/continuum/blob/4e222a8/studies/thomson-schur-resistance-gram/Network/Reduction.lean#L9-L36) clears a two-dimensional interior pivot. [verify.py](https://github.com/Foundation-0/continuum/blob/4e222a8/studies/thomson-schur-resistance-gram/verify.py#L227-L345) constructs the Laplacian and terminal reductions. Its 639 checks passed in a temporary directory.
* The later local branch `feat/brownian-tap-schur-tripod-obstruction` at [2269124, TapTripod.lean](https://github.com/Foundation-0/continuum/blob/22691245364e60b8097183e4d8e2365338c5080a/studies/brownian-tap-schur-tripod/TapTripod.lean#L144-L263) already proves `tap`, `tap_inverse`, `minimum_energy`, `entropy`, `negative` and `determinants` for the stated clocks and examples. The chain theorem is a starting point here.
* [KahlerSchur.lean](https://github.com/Foundation-0/continuum/blob/1f61088/packages/kahler-schur-ptkrein/KahlerSchurPTKrein/KahlerSchur.lean#L441-L602) lines 441, 500, 548 and 586 give cleared congruence, diagonal evaluation, PSD persistence and a PSD correction. [TaylorAD/SchurInertia.lean](https://github.com/Foundation-0/continuum/blob/1f61088/studies/taylor-tower-ad-schur-inertia/TaylorAD/SchurInertia.lean) gives scalar pivot tests. [exact_triad_witnesses.py](https://github.com/Foundation-0/continuum/blob/1f61088/studies/curvature-triad-and-transform-crossover/exact_triad_witnesses.py#L424-L449) checks the tripod. Lines 272 and 519 separately implement four-point hyperbolicity and a Kirchhoff solve.
* [INTERPOSE_LPI158.json](INTERPOSE_LPI158.json) returned one of seven pillars, with terms “inertia” and “schur complement”. Its guard makes these candidates only. The other six supply no operator needed here. No retrieval score establishes any implication below.

## \(W_0\) · Why is the chain match exact?

Use positive resistances \(r_i=t_i-t_{i-1}\), \(t_0=0\). Put \(P_{ij}=1_{j\le i}\), \(D_r=\operatorname{diag}(r_i)\) and \(\Delta u_i=u_i-u_{i-1}\), with \(u_0=0\). The two calculations share the same invertible map \(\Delta P=P\Delta=1\).

\[
 G=P D_rP^\top,\qquad G_{ij}=t_{\min(i,j)},\qquad
 K=\Delta^\top D_r^{-1}\Delta=G^{-1},\qquad \det G=\prod_i r_i .
\]

On the arithmetic side \(P\) sums orthogonal increments of squared Haar norm \(r_i\). On the electrical side \(\Delta\) takes voltage drops, costed at conductance \(1/r_i\). Thus the tridiagonal precision and its free last endpoint follow before invoking probability. Between retained taps a minimizer has constant current, so resistances add. Beyond the last tap the minimizing current is zero. A zero increment makes the full Gram singular.

U's `filtration_inner_min` needs compact support and orthogonality. A second route is nested indicators, since the product of two is the smaller one. Order alone fails for \(b,2b\) of squared lengths 1 and 4 with pairing 2 (U line 817). B's `eqAClock_δ` gives \(\log q\,\Pr_\beta(U\le i)>0\). Its Gibbs parameter and the residue base have distinct roles. Neither Gibbs self-similarity nor a probability law for the original digit values follows from matrix inversion.

## \(W_1\) · Why does forgetting nodes invert restriction? Theorem A

Let \(V\) be finite, \(o\in V\), \(N=V\setminus\{o\}\), \(T\subseteq N\), \(I=N\setminus T\), \(J=\{o\}\cup T\). Use connected undirected loopless graphs, with parallel edges allowed unless specified and \(c_e>0,\ r_e=1/c_e\). Orient edges arbitrarily. \(B\) is edge-by-vertex incidence, \(B_0\) omits the ground column, \(W=\operatorname{diag}(c_e)\). Set

\[
 L=B^\top W B,\qquad K=L_{NN}=B_0^\top W B_0,\qquad G=K^{-1}.
\]

A zero-energy function is constant by connectivity and vanishes when grounded. Hence \(K\succ0\). Write \(R_T:\mathbb R^N\to\mathbb R^T\) for restriction and \(G_T=R_TGR_T^\top\). The full response \(\Lambda_J\) obtained by eliminating \(I\) in \(L\) annihilates constants. Its **grounded block** is

\[
 S_T=(\Lambda_J)_{TT}=A-CD^{-1}C^\top=G_T^{-1},
 \quad A=K_{TT},\ C=K_{TI},\ D=K_{II}.
\]

Indeed the first block column of \(KG=1\) gives \(AG_T+CG_{IT}=1\) and \(C^\top G_T+DG_{IT}=0\). Substitution gives the two-sided inverse. Every principal pivot is positive definite. This proof works for any SPD \(K\). With \(I=\varnothing\) the correction is zero. With \(T=\varnothing\) the trace is the unique form in dimension zero and minimum energy is zero. Disconnection from ground or signed conductances require checking positivity again.

**Why does the same inverse minimize energy?** Define
\[
 E_T=GR_T^\top S_T=\binom{1}{-D^{-1}C^\top},\qquad
 Q_T(v)=v^\top S_Tv .
\]
Then \(R_TE_T=1,\ KE_T=R_T^\top S_T,\ E_T^\top K E_T=S_T\). Explicitly,
\[
 \binom{v}{y}^{\!\top}K\binom{v}{y}
 = Q_T(v)+(y+D^{-1}C^\top v)^\top D(y+D^{-1}C^\top v).                 \tag{1}
\]
The extension \(E_Tv\) is unique, has zero hidden currents and has boundary currents \(S_Tv\). The conventional action is half of (1). For finer observations \(U\supseteq T\), restriction composes and so do the two minimum-energy extensions, by uniqueness. This is associativity of Kron reduction.

**Why is it a statistical operation?** In the centered Gaussian field \(X\sim N(0,G)\), completing the square in the density gives
\[
 X_I\mid X_T=v\sim N(-D^{-1}C^\top v,D^{-1}),\qquad X_T\sim N(0,G_T).
\]
Integration over \(I\) leaves a constant times \(\exp(-Q_T(v)/2)\). Marginal precision is \(S_T\). Conditional precision of \(X_T\) given \(X_I\) is \(A\). The Schur complement of **covariance** on the other side is \(G_{II}-G_{IT}S_TG_{TI}=D^{-1}\). On a path the centered Gaussian increments are independent and give a martingale. Orthogonal square-integrable martingale differences give the same Gram identity. For general centered variables with these second moments, \(E_T X_T\) is the best **linear** predictor. Conditional expectation may differ. For example \(X\) uniform on \(\{-1,0,1\}\) and \(Y=X^2-2/3\) are uncorrelated while \(\mathbb E[Y\mid X]=Y\). A filtration of deterministic profiles alone supplies no stochastic Markov property.

### The second Schur test and the exact equality object

For any \(v\in\mathbb R^T\), \(H\in\mathbb R\), put \(w=S_Tv\), \(s_T=H-Q_T(v)\). Then
\[
 M_T=\begin{pmatrix}G_T&v\\v^\top&H\end{pmatrix},\quad
 \binom{a}{-t}^{\!\top}M_T\binom{a}{-t}
 =(a-tw)^\top G_T(a-tw)+t^2s_T.
\]
Thus \(M_T\succeq0\iff s_T\ge0\), \(\det M_T=\det(G_T)s_T\), and at equality \((w,-1)\) spans the nullspace. A one-tap network \(G_T=[1],v=[2],H=1\) fails. No Laplacian can impose the missing budget on an arbitrary observable.

* In a real Hilbert realization \(G_{ij}=\langle f_i,f_j\rangle,\ v_i=\langle f_i,Y\rangle,\ H\ge\|Y\|^2\), the gap is \(H-\|Y\|^2+\|Y-\sum_{i\in T}w_if_i\|^2\). Equality requires saturation **and** the span condition. For \(f_i=Ge_i\) with inner product \(K\), the sum is \(E_Tv\). For Gaussian coordinate functions the sum is the random variable \(w^\top X_T\) with covariance profile \(E_Tv\). This is the precise linear-functional interpretation.
* In U, assume `X.HasFullNorm a V` with error zero, `Uniform Z`, `V.FactorsThrough Z`, \(f_i\le a\), \(I(f_i,f_j)=(G_T)_{ij}\), \(v_i=M(f_i)=I(f_i,1)\), \(H=\operatorname{entropy} Z\). Write \(\zeta(f)=X.\mathrm{digitPoint}(f,V)\) and \(\mathcal I=\mathrm{info}(X,Z)\). U lines 108–186 give, for \(P_w=\sum w_i^+ f_i\), \(N_w=\sum w_i^- f_i\) with \(w_i^-=\max(-w_i,0)\),
\[
 s_T=\operatorname{dist}(\zeta(P_w),\,\zeta(N_w)\mathbin{\dot+}\mathcal I)^2 .
 \tag{2}
\]
Here \(\dot+\) denotes cone addition. Equality is exactly the cone identity obtained by setting the two arguments equal. No subtraction in the cone is required. **The assertion that \(Z\) itself must be linear is false as typed.** It can even be relabelled by a bijection of a finite set without changing its information. Shannon entropy is measured in nats in R. It becomes a squared norm through the information point and the splitting lemma. An arbitrary scalar entropy is insufficient.
* Singular Gram data require \(v\in\operatorname{im}G_T\) and \(H\ge v^\top w\) for a solution \(G_Tw=v\). Testing a null vector with arbitrary scale proves necessity of the range condition. The square completion still works and the energy is independent of the solution. U's `information_bessel` already accommodates this.

On the unit square grounded at 0, retain vertices 1 and 3. The response has diagonal \(3/2\) and off-diagonal \(-1/2\). For \(v=(1,-3/2)\), the hidden voltage is \(-1/4\), \(Q_T=51/8\), and at \(H=Q_T-1,Q_T,Q_T+1\) the bordered determinants are \(-1/2,0,1/2\).

## \(W_2\) · Why does a tree survive branching? Which operator notices cycles?

### Root paths and finite valuation trees

Orient a rooted tree away from \(o\) with positive drop convention child minus parent. Let \(P_{ue}\) indicate that \(e\) lies on \([o,u]\). Then \(B_0P=PB_0=1\). Consequently
\[
 G=P\,\operatorname{diag}(r_e)P^\top,\qquad
 G_{uv}=\sum_{e\in[o,u]\cap[o,v]}r_e=d_r(o,\operatorname{lca}(u,v)).
\]
This is exact for every vertex, including internal vertices with the ground row extended by zero. Theorem A applies to **every** hidden set. Eliminating a fork generically fills in a clique among its neighbors. Requiring the reduced graph itself to be a tree would discard valid reductions. A tree-indexed Gaussian field uses independent edge increments with these variances. Only along a fixed lineage is there a natural linear time order.

For truncated residue balls modulo \(p^j\), a leaf \(x\bmod p^h\) has ancestors \(x\bmod p^j\). Put resistance \(\log p\) on each inclusion. The leaf Gram is
\[
 (\log p)\min\{h,\operatorname{ord}_p(x-y)\},\quad \operatorname{ord}_p(0)=\infty .
\]
The leaf path length is twice the missing depth in this clock. The usual \(p\)-adic distance is exponential in the common depth. These are different functions. The probe uses the four binary leaves and all their ancestors. The same proof applies to a finite subtree of the Berkovich projective line with finite logarithmic path lengths, including subdivision at meets. Classical type-I endpoints can be infinitely far away in that metric. An inverse on the whole line would require domain and boundary choices. See [Rumely and Baker, §2](https://arxiv.org/pdf/math/0407433#page=21). U's one-residue clock alone establishes no such infinite operator.

### Theorem B · Three kernels on the same points

Fix a symmetric hollow array \(F\) on \(V^2\) and define the linear anchoring map
\[
 \mathcal P_o(F)_{ij}=\tfrac12(F_{oi}+F_{oj}-F_{ij}),\qquad i,j\ne o.
\]
For \(z=(-\mathbf1^\top a,a)\), \(a^\top\mathcal P_o(F)a=-z^\top Fz/2\). Thus PSD is precisely conditional negative semidefiniteness of \(F\) on the zero-sum space. Changing basepoint just changes basis there. The choice of squared-distance input is decisive.

Let \(R\) be effective resistance, \(D_p\) the shortest-path metric with edge lengths \(1/c_e\) (subscript denotes path), \(X=D_p-R\), and \(D_p^{\circ2}\) the **entrywise** square. All lengths are numerical in a fixed unit. On extending \(G\) by zeros at the ground, a unit source and sink give \(R_{ij}=G_{ii}+G_{jj}-2G_{ij}\). Hence
\[
 \underbrace{\mathcal P_o(R)}_{G}
 \ \xrightarrow{+\mathcal P_o(X)}\ 
 \mathcal P_o(D_p)
 \ \xrightarrow{+\mathcal P_o(D_p^{\circ2}-D_p)}\
 \underbrace{\mathcal P_o(D_p^{\circ2})}_{C_o}.
 \tag{3}
\]
The subtraction across powers in (3) is bookkeeping in the chosen unit. Under rescaling, \(G\) is linear and \(C_o\) quadratic. \(G\) realizes **\(\sqrt R\)** as a Hilbert distance, with inertia \((m,0,0)\) on \(m\) distinct nonground taps. \(C_o\) asks whether **\(D_p\)** itself is a Hilbert distance. It is the cone pairing when these distances come from the cone at its apex. General cyclic graph metrics need no CAT(0) interpretation. Both kernels are anchored.

**The first arrow is a cycle projection.** For an oriented unit path flow \(j\) of minimum length from one vertex to another, take \(b=B_0^\top j\) and \(j_*=WB_0Gb\). With resistance inner product \(W^{-1}\),
\[
 P_{\rm cyc}=1-WB_0GB_0^\top,\quad
 X_{uv}=\|P_{\rm cyc}j\|_{W^{-1}}^2 .
 \tag{4}
\]
Indeed \(B_0^\top(j-j_*)=0\), and \(\langle j_*,z\rangle_{W^{-1}}=b^\top GB_0^\top z=0\) for every circulation. Thus the projection is idempotent and self-adjoint in that product. Its rank is \(|E|-|V|+1\). The path costs \(D_p(u,v)\), the minimizing flow costs \(R_{uv}\), and Pythagoras gives (4). For an arbitrary edge the analogous excess is \(r_e-R_{uv}\), potentially larger than \(X_{uv}\).

For distinct vertices, \(X_{uv}=0\) iff their simple path is unique. A path of bridges pairs to zero with every circulation. If there is another route, a detour between two consecutive intersections with the shortest path forms a cycle with a nonempty path segment. Orient the cycle along that segment. The weighted pairing is the positive length of the segment. Equivalently, along an alternate simple path take an excursion off the given path and back, allowing a parallel edge. Thus **the full matrix \(X\) vanishes iff the connected loopless graph is a tree**. A restriction may miss cycles. Loops are electrically invisible and must be excluded. If \(X\ne0\), its diagonal is zero and some off-diagonal \(x>0\) gives eigenvalues \(\pm x\) on that two-coordinate compression. The array is indefinite although the projection in (4) is positive in its own metric. The array is built from different paths for different pairs.

**The second arrow already fails on a tree.** On the unit tripod with the apex retained as basepoint, \(D_p=R\), \(G=I_3\), \(C_o=2I_3-\mathbf1\mathbf1^\top\). The all-ones direction has eigenvalue \(-1\), with two transverse eigenvalues 2. Thus the all-ones test is \(-3\), determinant \(-4\), inertia \((2,1,0)\). Pivoting the first diagonal 1 gives \(\left(\begin{smallmatrix}0&-2\\-2&0\end{smallmatrix}\right)\), a positive and a negative direction. This explains why a zero next scalar pivot cannot certify PSD. Subtracting the apex row and column in the four-point Cayley–Menger border gives \(8\det\mathcal P_o(F)\), hence **8 versus −32** with the same unit arms. PR #70's \(4/3\) uses different arm resistances \(1,1/2,1/3\).

For \(k\) rays and positive radii \(a_i\), the comparison Gram is \(\operatorname{diag}(a)(2I_k-\mathbf1\mathbf1^\top)\operatorname{diag}(a)\). For \(k\ge3\) its inertia is \((k-1,1,0)\). In U's actual cone, three distinct unit rays \(x,y,z\) have \(y\dot+z=0\) and defect \(\langle x,y\dot+z\rangle-\langle x,y\rangle-\langle x,z\rangle=2\). The all-positive coefficient sum therefore cannot be expanded as a Hilbert square. The signed **profile** test (2) depends on full norm and splitting.

### Why the signature is computable without a spectral approximation

For Hermitian \(M=\left(\begin{smallmatrix}A&B\\B^*&D\end{smallmatrix}\right)\) with invertible \(A\), multiply on the right by \(U=\left(\begin{smallmatrix}1&-A^{-1}B\\0&1\end{smallmatrix}\right)\) and on the left by \(U^*\). This gives \(\operatorname{diag}(A,D-B^*A^{-1}B)\). An invertible change preserves positive and negative subspace dimensions and nullity, proving the [Haynsworth inertia formula, §§6.1–6.2](https://ijmaa.in/index.php/ijmaa/article/download/1437/1397/2044#page=8)
\[
 \mathrm{In}(M)=\mathrm{In}(A)+\mathrm{In}(D-B^*A^{-1}B),\quad
 \mathrm{In}=(n_+,n_-,n_0).
\]
Only positive pivots license minimization. The sign decomposition for an indefinite form gives a finite-dimensional indefinite inner product after quotienting its radical. It says nothing by itself about the spectrum of a dynamical generator or a physical Krein collision.

`KahlerSchur.lean` pivots on **\(D\)** over Gaussian integers with Hermitian \(D_\#\), \(DD_\#=D_\#D=dI\). It proves
\[
 d^2Q_M(x,y)=d Q_{dA-BD_\#B^*}(x)+Q_D(dy+D_\#B^*x).
\]
For \(d>0\), Hermitian data and PSD \(D\), `herm_schur_psd_iff` tests PSD on Gaussian-integer vectors. Clearing denominators and continuity extend such a test to complex vectors. The general inertia count above is a separate field-level deduction. Real arithmetic Grams have zero imaginary part. No Berry curvature, PT symmetry or Kähler dynamics has been transferred.

### Exact signatures by cycle length

For a unit \(n\)-cycle, disjoint arcs of lengths \(k,n-k\) in parallel give \(R=k(n-k)/n\), so \(X=D_p^{\circ2}/n\). More generally a weighted simple cycle of total resistance \(l\) gives \(X=D_p^{\circ2}/l\) on the cycle. Trees attached to its vertices contribute the same series lengths to \(D_p\) and \(R\). The discrepancy repeats the cycle rows and columns according to the attachment map and adds one zero direction per added vertex, by subtracting duplicates.

For unit \(C_n\) let \(a=n_+(X)\). Then
\[
 a=\begin{cases}m&n=2m,\\1+2\lfloor m/2\rfloor&n=2m+1,\end{cases}\qquad
 \mathrm{In}(X)=(a,n-a,0),\quad
 \mathrm{In}(C_o)=(n-a,a-1,0).
 \tag{5}
\]
To see this, apply the periodic second difference \(f(k+1)-2f(k)+f(k-1)\) to the first row \(f(k)=\min(k,n-k)^2/n\). It is \(2/n\) minus 2 at the antipode for even \(n\), or minus 1 at each of the two farthest sites for odd \(n\). On Fourier modes \(j\ne0\), division by \(-4\sin^2(\pi j/n)\) gives eigenvalues \((-1)^j/(2\sin^2(\pi j/n))\) for even \(n\) and \((-1)^j\cos(\pi j/n)/(2\sin^2(\pi j/n))\) for odd \(n\). The constant mode is positive. Remove it and reverse signs by the zero-sum identity to get (5). The probe uses rational pivots, independently of this trigonometric proof.

| Unit graph | \(\mathrm{In}(D_p-R)\) | \(\mathrm{In}(\mathcal P_o(D_p))\) | \(\mathrm{In}(C_o)\) |
|---|---|---|---|
| Tripod | (0,0,4) | (3,0,0) | (2,1,0) |
| Triangle | (1,2,0) | (2,0,0) | (2,0,0) |
| Square | (2,2,0) | (2,0,1) | (2,1,0) |
| \(K_4\) | (1,3,0) | (3,0,0) | (3,0,0) |
| \(K_{2,3}\) | (2,3,0) | (3,1,0) | (3,1,0) |
| Two-by-three ladder | (3,3,0) | (3,0,2) | (3,2,0) |

The triangle and \(K_4\) are Euclidean simplices as vertex metrics. A first cycle forces discrepancy, **never a general implication of negative comparison inertia**. Even unsquared path length need not be conditionally negative on all graphs. On \(K_{2,3}\), the zero-sum vector \((3,3,-2,-2,-2)\) gives \(z^\top D_p z=12>0\).

### What would count as an arithmetic cycle?

1. A direct sum of independent, centered prime-coordinate observables with zero cross pairing has block-diagonal covariance. Electrically this is a wedge of chains or trees identified at one common ground. Distinct primes alone do not supply the joint full-norm hypothesis. CRT gives independent coordinates under uniform sampling modulo the product.
2. A Cartesian **network** product has ungrounded Laplacian \(L_1\otimes1+1\otimes L_2\), with 1 denoting identity. Grounding a corner is different from taking a direct sum. On the square the additive features at \(10,01,11\) are \(e_1,e_2,e_1+e_2\) with Gram rank two. The square network Green matrix has rank three. The probe's \(2,3\) grid uses rational resistances 2 and 3 as illustrative axis weights, with no replacement of \(\log2,\log3\) by those integers in a height theorem.
3. At raw scalar level \(a+b-c=0\) can be imposed as a conservation row. In a specified quadratic model with linear restrictions \(F u=b\), full row rank, the minimum is \(b^\top(FGF^\top)^{-1}b\), attained by \(GF^\top(FGF^\top)^{-1}b\). This follows from the same orthogonality as (1). Pullback to a linear subspace preserves PSD. Neither construction makes the relation a circulation in a given adelic graph. Valuations fail even to determine the output depth. At \(p=3\), \(1+1=2\) and \(1+2=3\) have identical input valuations and output valuations 0 and 1. Unequal depths take the minimum, equal depths can cancel. At finite residue level independent uniform \(a,b\) and \(c=a+b\bmod p\) are pairwise independent and jointly constrained. All centered single-coordinate cross covariances can vanish while joint entropy is \(2\log p\) instead of \(3\log p\).
4. The actual inputs in R include Witt carries and pole clearing ([Abc/WittVanishingOnLine.lean](../../repo/src/New/Vojta/Abc/WittVanishingOnLine.lean#L6-L40)), ranks and logarithmic Jacobian minors ([Vojta/Inequality/Determinant.lean](../../repo/src/New/Vojta/Inequality/Determinant.lean#L6-L30)), and integral radii of pointed curves ([SharpMordell/Ring/HeightBound.lean](../../repo/src/New/Curves/SharpMordell/Ring/HeightBound.lean#L5-L20)). No map intertwining these with \(B_0^\top j=0\) has been supplied. Correlations, more terms, hyperbolicity and a negative index are logically separate. A literal cycle requires incidence, weights and a nonzero divergence-free edge vector, or a proved equivalent representation.

**Reverse check.** Are all U charts networks? For an SPD Gram \(G\) the exact grounded network test is nonpositive off-diagonal entries of \(K=G^{-1}\) and nonnegative row sums. Necessity follows from conductances and is preserved by Schur elimination, since each scalar pivot adds nonnegative conductances between neighbors. Sufficiency follows by assigning \(-K_{ij}\) between vertices and \((K\mathbf1)_i\) to ground. SPD excludes any disconnected floating component. Take three disjoint equal Haar bands in one digit, with profile rows \((1,0,0),(0,1,0),(1,1,1)\). Their Gram in band units has inverse entry \(K_{12}=+1\). All three fit one indicator envelope. Thus `HasFullNorm` gives a certified Hilbert calculation on selected profiles, with no general resistor sign constraint.

## \(W_3\) · Why do Strassen and Cantor appear in the same project?

The [LPI-152 peel](../../astra_unlocks/STRIKES_LPI152/LPI152_META_PUZZLE_ARTWORK_PEEL.md) suggests a link. Following the arrows in R gives a specific logical dependency and rules out an operator identification.

**Why duality?** Let \(\mathcal U\) be an additive submonoid of \(\mathrm{TensorClass}(K,P)\times\mathbb R\), with addition on classes given by Kronecker product. Suppose \(\forall a\,\exists x,\ (a,x)\preceq\mathcal U\). Then [Seed/Tensor/Duality.lean](../../repo/src/New/Seed/Tensor/Duality.lean#L220-L245) proves
\[
 [\forall F:\mathrm{Functional}(K,P),\ 
  \mathcal U\le F.\mathrm{logBounds}\Rightarrow F(a)<\exp x]
 \Rightarrow (a,x)\preceq\mathcal U .
\]
The strict inequality matters. Minimal subfunctionals and compactness produce a separating multiplicative valuation. Under the hypothesis that every wire metric is tree-like, [ThinCycles.lean](../../repo/src/New/Seed/Uncrossing/ThinCycles.lean#L75-L104) uses this to deduce the diagonal wire bound with an \(\varepsilon\) margin. The geometric construction uses it again in [Segments.lean](../../repo/src/New/Model/Geodesic/ValuedPoints/Segments.lean#L389). The calculation actually dual to harmonic extension is
\[
 Q_T(v)=\max_a(2a^\top v-a^\top G_Ta),
\]
with loss \((a-w)^\top G_T(a-w)\). This is an attained quadratic optimization on a vector space. The tensor implication has a different domain, quantifier, operation and conclusion. Calling both “duality” supplies neither an LP reduction nor an entropy identity.

**Why diagonalization?** The assumed universal wire inequality would permit repeated vertex reductions of disc models. Distributed evaluation, patching and sorting make the reduced description fit its own input. In [NoVertexReduction.lean](../../repo/src/New/Seed/Diagonalization/NoVertexReduction.lean#L106-L218) two reductions would give \(x,y\in\mathbb R/\mathbb Z\) with
\[
 \|y-x-1/4\|\le1/8,\qquad \|x-y-1/4\|\le1/8.
\]
Adding gives \(1/2\le1/4\), impossible. A quarter maximizes the two-step separation. Even \(3/16\) defeats those tolerances since \(3/8>1/4\). This last observation concerns the norm contradiction alone, with no claim about recompiling the evaluator. The ingredient is a fixed-point obstruction in the circle. It provides no negative covariance and no bound against a specified finite-rank projector.

**What survives the fold?** [Seed/Main.lean](../../repo/src/New/Seed/Main.lean#L86-L120) obtains a wire metric with a unique largest opposite-pair sum. [Model/Geodesic/Main.lean](../../repo/src/New/Model/Geodesic/Main.lean#L127-L136) uses this existence result for a curved homogeneous functional obeying Liouville. [NormedPlane/Minimal.lean](../../repo/src/New/Model/Geodesic/NormedPlane/Minimal.lean#L86-L110) normalizes a second-order expansion to \(\nu(t,1)=1+t^2+o(t^2)\). A local quadratic expansion does not identify a global Gaussian law or a unique Brownian limit. The finite Gram proof can start directly with its full-norm and information hypotheses. There is no Cantor step in (1).

This distinction can itself be falsified by four points. Gromov's four-point tree condition asks that the largest two of the three opposite-pair sums agree. The unit tripod has sums \(3,3,3\) and fails Hilbert isometry. A unit Euclidean square has sums \(2,2,2\sqrt2\) and a PSD distance-comparison Gram. Thus the Seed violation and the cone obstruction are independent tests. Neither one establishes the other.

## \(W_4\) · Meta-fold and the puzzle artwork

**Why can two apparently different minimizations have the same residual?** Start with one map \(F:\mathbb R^N\to\mathcal H\), \(Fe_i=f_i\), into a finite real Hilbert space. Work on the span of the listed vectors and a distinguished \(Y\). The data are
\[
 \boxed{\quad G=F^*F,\quad v=F^*Y,\quad H=\|Y\|^2,\quad
 M=\begin{pmatrix}G&v\\v^\top&H\end{pmatrix}\succeq0 .\quad}
\]
Allow a larger \(H\) by adjoining an orthogonal direction. Conversely every such PSD matrix has this realization by quotienting the coefficient space by its nullspace with pairing \(a^\top Mb\). The minimal realization is unique up to isometry by this same construction. This is the **finite reproducing-kernel Hilbert space with a distinguished vector and trace maps**. In evaluation coordinates its positive definite part is a quadratic form. With the resistor sign condition it is a grounded Dirichlet form. On the arithmetic side (2) certifies exactly the finite data needed for this realization.

| Type | Operation or invariant |
|---|---|
| Objects | Finite index set with PSD \(M\), one marked index for \(Y\), and a specified family of observations. SPD on the ordinary indices when an inverse is requested. |
| Morphisms | For an injection \(j:T\hookrightarrow N\), pull back \(M\) by \(\operatorname{diag}(R_j^\top,1)\) on coefficient vectors. Inclusions of the corresponding spans are isometric. Isometric changes of realization preserve every entry. |
| Trace and adjoint | Covariance pulls back to \(R_jGR_j^\top\). On evaluation values restriction is a quotient map with adjoint \(E_T\) in the energy metrics. \(E_TR_T\) is the \(K\)-orthogonal projector. Composition gives staged reduction. |
| Invariants | The minimal trace cost, signed normal equations, nonnegative residual, and inertia under invertible congruence. Taps preserve all pairwise effective resistances on the retained boundary with ground. |
| Obstructions | Negative index prevents a Hilbert Gram. A null direction paired nontrivially with \(v\) prevents bounded interpolation. Wrong off-diagonal signs or row sums exclude passive networks. Absence of an arithmetic chart or a splitting lemma blocks arithmetic conclusions. |

This identifies the common **finite restriction** of both theories. A general Hermitian form requires the larger class of forms under congruence. Inertia is what survives there. Neither the entire adelic filtration cone nor a general indefinite system is equivalent to the Hilbert category.

**The two pivots are the key.** Eliminating the data block of \(M_T\) leaves \(s_T\). Eliminating \(H>0\) leaves
\[
 C_T^\perp=G_T-v_Tv_T^\top/H,\qquad
 \frac{\det C_T^\perp}{\det G_T}=\frac{s_T}{H}.                      \tag{6}
\]
Here \(v_T\) denotes the restriction of the full mass vector. The determinant formula follows by taking the determinant of \(M_T\) both ways. The transverse matrix loses exactly one rank at saturation, with null vector \(S_Tv_T\). For a height invariant under the permitted information translations, U's `height_rigidity` gives, writing \(h_i=\mathrm{lipschitzHeight}_\lambda(\zeta(f_i))\),
\[
 |h_i-h_j|^2\le\lambda^2(e_i-e_j)^\top C_T^\perp(e_i-e_j).
\]
Indeed one may translate in the nonnegative direction after ordering the two masses, and minimize the scalar quadratic at \(|v_i-v_j|/H\). This bound uses U's height invariance. A Gram alone does not define a height. For a tree chart the right side is \(\lambda^2[d_r(i,j)-(v_i-v_j)^2/H]\) in matching units. Equal masses remove the gain.

**2035 future-back test.** Suppose future proofs can interchange the two implementations without rereading their derivations. What would they have had to store? The blind spot is **compatibility of the marked vector through all restrictions**. U already proves a signed residual, and continuum already proves a trace and a scalar budget. The missing interface in those files is the family of restrictions of *one* marked Gram. A separately chosen budget on each reduced network need not measure the same information. Predict (6), the loss formula below, and two realizations of the same \(G,v\) with different \(H\). All three tests work. This is a retrodictive test of the hypothesis, with no assertion about future results.

**Bedrock.** For \(F_T=FR_T^\top\) let \(\Pi_T=F_TG_T^{-1}F_T^*\). Then \(\Pi_T^*=\Pi_T^2=\Pi_T\), \(Q_T(v_T)=\|\Pi_TY\|^2\), and for \(T\subseteq U\)
\[
 H-Q_T=(H-Q_U)+\|(\Pi_U-\Pi_T)Y\|^2 .                              \tag{7}
\]
This follows by expanding one square since \(\Pi_T\Pi_U=\Pi_T\). The same calculation is (1) in evaluation coordinates, (2) with signed profiles and (4) in current space. Beyond positivity the surviving identity is block congruence. Gaussian conditioning, a reproducing kernel and a Shannon information point are realizations with their own hypotheses. No extra coding theorem, cosmic principle or universal fixed point is needed.

### Recognition map

| Given | Apply | Falsifiable output |
|---|---|---|
| Orthogonal increments with arbitrary positive sizes | Form prefix Gram, project the constant onto each block | C gives the exact loss, including a free tail |
| A grounded network and a request for genuine digit profiles | Factor \(G\) into nonnegative indicator columns by spanning two-forests | D gives a common envelope, the masses and a tree criterion for equality |
| Observations already fixed, new ones expensive | Read the omitted currents from \(Kv\), then use (1) | D predicts which vertices can be removed at zero cost |
| Unit cycle with a fixed number of taps | Interpolate the resistance-to-ground parabola | E predicts optimal placement without enumerating subsets |
| Proposed common metric or physical dictionary | Specify \(F\) in \(\mathcal P_o(F)\), and test inertia and network signs | B separates tree-metric, Hilbert and conductance claims |
