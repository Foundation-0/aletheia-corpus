# LPI-157 · What transfers from the arithmetic proofs to physics?

**The strongest continuum result is an exact network identity.** Pin the first node of a resistor chain and measure at any ordered subset of taps. The inverse Brownian Gram on those taps is exactly the grounded boundary response after eliminating every hidden node. The entropy budget is a separate positive-semidefinite condition. A second result gives a sharp sign test for compact triples and a disjoint counterexample to holographic monogamy.

**There is also a narrow consequence of the number theory itself.** In the equal-flux dyadic Sabra continuation of `fractals` #69, the reduced numerator is exactly a neighboring power divided by three. Slope-two abc and the Erdős #977 order estimate force large prime factors. This is a theorem about rational coefficients of a specified model. It supplies no new measured turbulence exponent, dynamical stability criterion or black-hole selection rule.

| Seam | Verdict | Exact scope |
|---|---|---|
| 1. Brownian precision | EXACT TRANSFER | Grounded chain, tapped Schur reduction, Gaussian shift energy. The budget requires a joint Gram certificate. |
| 2. Projection | PARTIAL | Exact affine-invariant product. Bures fails even the CAT(0) midpoint test. No matching metric supplied by the surveyed Schur or AeST calculations. |
| 3. Tripod | EXACT TRANSFER | Identical four-point obstruction in continuum. It applies to a specified distance convention. |
| 4. Gibbs | KILLED | Scale cancellation inside a counting bound. The actual partition function varies. |
| 5. Compact triples | PARTIAL | Exact planar perimeter and signed overlap formula. Universal MMI and the proposed RT dictionary fail. |
| 6. Arithmetic | PARTIAL | Exact #977 specialization for Sabra and a restricted spin denominator family. Kerr unit selection, generic small divisors and the degree-eight inference fail. |

## Evidence and scope

Paths below are relative to the parent of this directory. Write **U** for [UniversalCurvatureRigidity.lean](../astra_unlocks/LPI153_UNIVERSAL_LAW/UniversalCurvatureRigidity.lean), **S** for [STRIKES_LPI152](../astra_unlocks/STRIKES_LPI152/), and **R** for [repo/src](../repo/src/) at `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`. I used the full [distance-law note](../astra_unlocks/LPI153_UNIVERSAL_LAW/UNIVERSAL_CURVATURE_RIGIDITY_ASTRA.md), both LPI-153 summaries, LPI-154 and the 4A/4B summaries as guides.

* [LPI-154 B4](../astra_unlocks/LPI153_UNIVERSAL_LAW/SUMMARY_LPI154.md) describes a remaining lemma. [LPI-153 Astra](../astra_unlocks/LPI153_UNIVERSAL_LAW/SUMMARY_LPI153_ASTRA.md) matches the actual U file (SHA-256 `e9b3c69c3d2a7f77a0815ff35abb740983ba32be0b701132cccc372c52da96ad`). U:704–726 proves the **mass** statement and equality case. Arbitrary raw cone pairings are a different question. The Mistral dependency audit also distinguishes shared imports from actual use.
* [INTERPOSE_PHYSICS.json](INTERPOSE_PHYSICS.json) reproduced identically on rerunning the brief's SOP-19 query. One of seven pillars matched, through “rigidity”. The physical pillar scored zero. Retrieval scores contributed no proof.
* [harvest.py](harvest.py) reads the JSONL once. The 15 lines extracted 27 calls, all 27 raw stdout/stderr pairs and one assistant text block in under 0.1 s. Raw output matters because log record 16 has an abbreviated display. Records 28 and 226 index the PRs, 54 and 290 the network and tripod, 311–345 the remaining source checks. I refreshed the PR list and checked the actual files. Local `continuum` uses [main snapshot e855d0c](https://github.com/Foundation-0/continuum/tree/e855d0c0e1c049f5c24319eaebde497f9945edc1), abbreviated **C**. Local `gravity-tangential-spectral` uses `b31ddf6`. I read open PR files at their heads. The similarly named local fractal and math0 projects are different repositories.

## 1 · From a clock to a network

### The exact linear operator

Take \(0=t_0<t_1<\cdots<t_m\), \(\delta_i=t_i-t_{i-1}\), \(D=\mathrm{diag}(\delta_i)\), \(L_{ij}=1_{j\le i}\) on indices \(1,\ldots,m\). Let \((\Delta v)_i=v_i-v_{i-1}\) with \(v_0=0\). Then \(\Delta L=I\) and
\[
G_{ij}=\min(t_i,t_j),\quad G=LDL^T,\quad \det G=\prod_i\delta_i,\quad
B=G^{-1}=\Delta^TD^{-1}\Delta,\qquad v^TBv=\sum_i\frac{(v_i-v_{i-1})^2}{\delta_i}.
\]
With \(c_i=1/\delta_i\) and \(c_{m+1}=0\), the diagonal is \(c_i+c_{i+1}\) and adjacent entries are \(-c_{i+1}\). This is the path Laplacian with node 0 fixed and no extra spring beyond the last tap. Repeated times make the inverse singular. See S/`BrownianGramDirichlet.lean`:34–76,113–172, especially `gramInv_apply`, `inv_gram`, `dirichlet_energy`.

The [Thomson study, merged PR #70](https://github.com/Foundation-0/continuum/pull/70) uses exactly this Laplacian convention in [verify.py:227–235,319–345](https://github.com/Foundation-0/continuum/blob/e855d0c/studies/thomson-schur-resistance-gram/verify.py#L227-L345). Its `Network/Reduction.lean:28` proves a denominator-cleared block completion of squares, `schur`. With boundary \(J\) containing 0, hidden nodes \(I\), and full graph Laplacian \(K\), zero interior current gives
\[
u_I=-K_{II}^{-1}K_{IJ}u_J,\qquad \Lambda_J=K_{JJ}-K_{JI}K_{II}^{-1}K_{IJ}.
\]
**Tap theorem.** For any nonempty retained positive indices \(T\), take \(J=\{0\}\cup T\). Then \((\Lambda_J)_{TT}=(G_{TT})^{-1}\). Indeed on each interval of total resistance \(r\), Cauchy–Schwarz gives energy at least \((u_R-u_L)^2/r\), attained by constant current, hence drops proportional to resistance. A hidden free tail carries zero current. This yields the same difference operator on the coarser clock. Equivalently apply block inversion to the grounded Laplacian. Retaining all taps just grounds the path. Retaining only endpoints gives the **ungrounded** singular matrix \(t_m^{-1}\left(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\right)\), then the scalar \(1/t_m\) after grounding. Calling the full precision a two-terminal DtN would give the wrong size and nullspace.

### Where the right side comes from

For arithmetic profiles take \(I(f,g)\) the sum of Haar pairings over digits and sites with measure \(d\mu/\mu\), \(M(f)=I(f,1)\), \(b_i=\sum_{j\le i}d_j\). Require orthogonality, \(\delta_i=I(d_i,d_i)>0\), one zero-error `X.HasFullNorm a V` with \(\sum d_i\le a\), `Uniform Z` and `V.FactorsThrough Z`. Orthogonality gives \(I(b_i,b_j)=G_{ij}\). Mass additivity gives \(v_i=M(b_i)\) and \(\Delta v_i=M(d_i)\). U:108–165,662–747 supplies
\[
\begin{pmatrix}G&v\\v^T&H(Z)\end{pmatrix}\succeq0
\quad\Longleftrightarrow\quad H(Z)-v^TBv\ge0 .
\]
U uses positive and negative profile sums for signed tests. Equality here means \(\zeta_{\sum_i (M(d_i)/\delta_i)d_i}=\mathcal I(Z)\). Nested indicators work. Mere order fails since \(I(b,2b)=2I(b,b)\) for nonzero \(b\) (U:817). The same Schur test over cleared Gaussian integers appears in C/`packages/kahler-schur-ptkrein/KahlerSchurPTKrein/KahlerSchur.lean:548`, `herm_schur_psd_iff`, with positive denominator and an actual two-sided scaled inverse.

A sufficient physical realization is a centered square-integrable martingale with increments \(e_i\) of variances \(\delta_i\), a common \(Y\) with \(\mathbb E Y^2\le H\), and \(v_i=\mathbb E[Y\sum_{j\le i}e_j]\). Orthogonality and Bessel prove the bound. Equality requires saturation of the budget and \(Y\) in the increment span. A general observable in contact with a finite-entropy reservoir has no such normalization. At one unit step \(v_1=2,H=1\) already fails. More generally arbitrary gain scales energy quadratically at fixed reservoir entropy.

### Exactly how much statistical physics follows

* For independent Gaussian increments of variance \(\delta_i\), \(-\log[p(v)/p(0)]=v^TBv/2\). The score for a location shift \(N(\theta v,G)\) is \(v^TB(X-\theta v)\), with Fisher information \(v^TBv\). These are exact identities with different factors. For \(dX=\sqrt{2D_0}\,dW\), the exponent is \(\sum (\Delta v)^2/(4D_0\Delta t)\) in physical time. A drift or variable diffusion needs its own action.
* Piecewise linear interpolation gives exactly \(\int |v'|^2\) in variance time. Consistent values on refining partitions of mesh tending to zero with a common bound yield an anchored absolutely continuous extension by weak compactness in \(H^1\) and continuity of point evaluation. Conversely the slopes are interval averages of the derivative, converging in \(L^2\) for \(H^1\) paths. This gives the Brownian [Cameron–Martin / Onsager–Machlup cost](https://www2.math.uconn.edu/~gordina/Onsager-MachlupComplete.pdf) up to the half factor. It is distinct from sample quadratic variation. For Brownian samples the expected normalized sum is \(m\), while the expected unweighted sum is \(t_m\).
* A [steady-state current TUR](https://arxiv.org/abs/1707.03805) compares current variance and mean with entropy production, e.g. \(\mathrm{Var}(J)\langle\Sigma\rangle\ge2\langle J\rangle^2\) under its dynamical assumptions. [Fisher–Stam](https://arxiv.org/pdf/cs/0605047#page=6) concerns convolution of independent regular variables, \(1/J(X+Y)\ge1/J(X)+1/J(Y)\). Gaussian location information gives equality for the series combination. The arithmetic proof supplies neither a dissipative current model nor a convolution inequality for general laws.

**Check.** [verify_lpi157.py](verify_lpi157.py) tested all 120 paths of lengths 1–4 over \(\{1/2,2/3,3/2\}\), 1,434 nonempty tap choices, and both inverse products. For those three successive resistances and \(v=(1,2,5)\), \(E=19/2\). Augmented determinants for \(H=E-1,E,E+1\) are \(-1/2,0,1/2\). The first fails despite a positive budget.

## 2 · Splitting-ray projection — PARTIAL

In a metric product with axial coordinate \(s=M/\sqrt H\), \(H>0\), translate the lower point along the axis until the coordinates agree. An invariant \(\Lambda\)-Lipschitz height therefore satisfies
\[
|\Delta h|^2\le\Lambda^2\bigl(d^2-(\Delta M)^2/H\bigr).
\]
The gain requires nonzero axial displacement. Applying this to profile norms also requires control of the original distance by the profile distance. CAT(0) alone supplies no splitting.

For affine-invariant SPD distance take \(s(A)=\log\det A/\sqrt n\) and \(\widehat A=A/(\det A)^{1/n}\). The log eigenvalues of \(A^{-1/2}BA^{-1/2}\) lose their mean under normalization. Summing squares gives \(d^2=d(\widehat A,\widehat B)^2+(\Delta s)^2\). For \(A=\mathrm{diag}(4,1)\), \(B=((40,12),(12,10))\), relative eigenvalues \(4,16\) give **20 = 2 + 18** in units of \((\log 2)^2\).

**Bures fails the CAT(0) midpoint test.** Set \(P=A,Q=\mathrm{diag}(1,4),M=9I/4\) and \(Z=((5,3),(3,5))/2\). Averaging the diagonal square roots gives midpoint \(M\). The two-dimensional formula
\(d_B^2(X,Y)=\mathrm{tr}(X+Y)-2\sqrt{\mathrm{tr}(XY)+2\sqrt{\det(XY)}}\)
gives \(d_B^2(P,Q)=2\), both endpoint distances squared to \(Z\) equal to \(10-\sqrt{82}\), and \(d_B^2(M,Z)=1/2\). The midpoint bound would require \(\sqrt{82}\le9\), whereas **\(\sqrt{82}>9\)**.

The Schur certificate in §1 specifies no state-space distance. For [gravity #40, AeST inertia](https://github.com/Foundation-0/gravity/pull/40), the verifier's Hessian slice has determinant \((r-8)/(16r)\), hence signs **−, 0, +** at \(7,8,9\). It cannot serve as a positive metric across that slice.

## 3 · Tripod four-point obstruction — EXACT TRANSFER

U's tripod and [continuum's exact witnesses](https://github.com/Foundation-0/continuum/blob/e855d0c/studies/curvature-triad-and-transform-crossover/exact_triad_witnesses.py) use the same center and three leaves. Unit radii and pair distances two force the centered Gram by polarization to be \(G=2I-\mathbf1\mathbf1^T\). Thus \(\mathbf1^TG\mathbf1=-3\) and \(\det G=-4\). Even these four points preclude a Hilbert isometry or a covariance realizing those increment distances.

The Cayley–Menger determinant is \(8\det G=-32\). Change conventions and the result changes. With arm resistances \(1,1/2,1/3\) and **squared** distances equal to path resistance, the Gram is diagonal and the determinant of the bordered distance matrix is \(8(1)(1/2)(1/3)=4/3\). Branching alone excludes neither Gaussian increments nor a resistance embedding.

## 4 · Gibbs scale-invariance — KILLED

In S/AbcSharp70.lean take \(A=p^{128}\), \(\beta=\log 2/(512A)\). The counting bound chooses a window \(256A\), so its tilt is always \(\log 2/2\). The first positive scaled level \(\beta p/\log 2=1/(512p^{127})\) strictly decreases at \(p=2,3,1801\). The spectra already differ at their first gap, ruling out a common partition function as a function of tilt. The bound's integer budget is \(1034822493844992000000\), strictly between \(2^{69}\) and \(2^{70}\), with exponent surplus \(8105-2(5888)+4000-70-256=3\). This explains the compression constant without a renormalization claim.

## 5 · Compact triples and GHZ — PARTIAL

For homogeneous functionals over number rings, R/New/Model/Gaussian/Layout/RateAdditivity.lean:37,72 gives submodularity with a nonempty common subset and Minkowski additivity. GHZRate.lean:81–91 gives convex-hull invariance and the pair value. For a planar polygon \(P\) with directed edges \(e_i\), \(P-P=\sum_i[0,e_i]\) by merging the oriented edge lists. Hence
\[
V(P)+V(-P)=\sum_i d_F(0,e_i).
\]
For reflection-invariant \(V\) this is exactly half the wire perimeter for \(V(P)\). Otherwise the same conclusion holds for the symmetrized rate. Approximation by inscribed polygons extends the identity by continuity. The verifier checks the difference-body construction on the 3–4–5, 5–12–13 and 7–24–25 triangles.

Define \(I_3=\sum V(A)-\sum V(A\cup B)+V(A\cup B\cup C)\) with sums over singles and unordered pairs. For directional width, project each compact to its hull interval \([l_i,r_i]\). Inclusion–exclusion on the maxima and minima gives the signed overlap
\[
I_3=\min_i r_i-\max_i l_i .
\]
All **3,375** ordered triples of the 15 intervals on endpoints 0 through 4 agree. Integrate this identity against the width measure for a perimeter functional. In particular \(V=w_x+w_y\) is half the Manhattan perimeter. Three disjoint vertical segments at \(x=0,1,2\) spanning \([0,h]\) give \(I_3=h-2\), hence **−1, 0, 1** for \(h=1,2,3\). The positive case violates universal holographic MMI (\(I_3\le0\)) and rules out a universal static RT interpretation of these valuations. This example tests the geometric axioms without assuming every width measure arises from a tensor model.

## 6 · Arithmetic — PARTIAL

**A large prime survives reduction.** In [fractals #69, Sabra](https://github.com/Foundation-0/fractals/pull/69), specialize to \(k_n=2^n\) and both fluxes one. Writing \(x=2^n\Sigma_n,\ y=2^{n+1}\Sigma_{n+1}\), solve \(2y+x=2(-2)^n(y-x)=1\). Then
\[
\Sigma_n=\frac{1-(-1/2)^n}{3\,2^n}=\frac{N_n}{4^n},\qquad N_n=\frac{2^n-(-1)^n}{3}.
\]
Since \(2\equiv-1\bmod3\), \(N_n\) is integral and odd for \(n\ge1\). This fraction is reduced. [SabraPrime.lean](SabraPrime.lean) proves for every \(\eta>0\), eventually \(P^+(N_n)>n^{2-\eta}\). Slope-two abc supplies the #977 estimate on both neighbors. Applying it again at \(\eta=1\) makes the largest prime exceed \(n>3\), so division by three preserves it.

**Lean receipt.** Running [check_sabra.sh](check_sabra.sh) exited 0 at default heartbeats without warnings or sorry. Sabra.cancel uses [propext, Quot.sound]. Sabra.prime_bound uses [propext, Classical.choice, Quot.sound]. The flux identification and rational reduction above are separate algebraic steps.

**Restricted spins.** For \(t=2^{-n}\), \(n\ge1\), \(2t/(1+t^2)=2^{n+1}/(2^{2n}+1)\) is reduced. The plus branch of #977 at base four gives the same eventual lower bound for its denominator. The verifier checked both families for every \(1\le n\le128\).

**Three failed inferences.** At \(t=3/4\) the spin and complementary coordinate are \(24/25,7/25\). The [Kerr threshold](https://github.com/Foundation-0/fractals/pull/70) factors as \(X^3-8X+3=(X-3)(X^2+3X-1)\). The unit follows from the quadratic's constant term. Prime growth supplies no selection rule. Dyadic frequencies admit \(4-3(2)+2(1)=0\), and the check \(8-(14/5)^2=4/25\) controls one approximation only. Neither yields a generic KAM lower bound on nonzero integer combinations. Finally S/ManyTermsUnlocks.lean:308–312 proves finiteness for primitive positive four-term solutions at \(k=7\) or \(k\ge9\). It omits \(k=8\).

## 7 · Top two Stage-1 Lean PRs

1. **Foundation-0/continuum — Tap theorem and tripod obstruction.** Extend Network/Reduction.lean with the grounded Schur identity \((\Lambda_{\{0\}\cup T})_{TT}G_{TT}=I\) for positive rational resistances and any nonempty ordered tap set. Prove the four-point Gram fails PSD on the all-ones vector. Reject a change if any of 1,434 reductions disagree, a free tail adds conductance, or the proof also rejects the positive resistance example.
2. **Foundation-0/fractals — Sabra rational coefficients.** Import the compiled prime bound and prove for \(n\ge1\) that the rational coefficient's absolute reduced numerator is \(N_n\) and denominator is \(4^n\). Rewrite to obtain the eventual prime bound directly on the numerator. Require both unit-flux equations and all 128 exact cases to pass. Reject any loss of parity, extra axiom or change of shell spacing.
