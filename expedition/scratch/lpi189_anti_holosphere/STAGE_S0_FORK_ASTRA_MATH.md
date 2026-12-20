# Mathematical cancellation and recursive self-peel

**Blinded fork B · Part II · independent report.** Only the specification, prior peel and referenced artifacts informed this audit. Paths below start at the expedition root, except that `work/` starts beside this memo. No staging or publication.

**Decision.** Reject the blanket claim that an inverse reveals a unique original geometry. Keep the following exact test. For stored data \(f(x)\) and a proposed observable \(g(x)\), a decoder \(h\) on the image with \(g=h\circ f\) exists iff \(g\) is constant on each fiber of \(f\). Necessity follows by substitution. For sufficiency set \(h(f(x))=g(x)\), which is well defined by constancy. The identity observable tests recovery of the entire input. A single collision with unequal \(g\) kills recovery. For a bijection one must still specify which metric, connection and algebraic operations are transported.

| Operation | Recoverable data | Boundary or extra input |
|---|---|---|
| Nonnegative square map | Real probabilities, or rational probabilities admitting rational roots | Signs, support at faces, field of definition, choice of connection |
| Cayley coordinates | Full group element on one chart | Minus-one eigenspace for the chosen chart. Curvature survives transport |
| Impedance scattering | Finite impedance on the plus-one-free locus | Admittance requires the minus-one-free locus |
| Unit direction, normalized Gram, log derivative | Positive ray, pairwise angles, scale class respectively | Radii, frame if needed, normalization constant |
| Order, valuation, CRT | Separation witnesses, nested divisibility, exact residues | Admissible tests, gluing and the objective must be retained |
| Charge reduction | Positive stiffness ratios | Scale and physical distances |

“Pure untainted original form” below means the least data justified for a stated observable in these examples. No unique prehistory follows from a representation alone.

## Gestalt-first fold (§10)

### Q1 — attractor

Why do the same pictures recur? Positive rescaling creates rays. Choosing a Euclidean section puts those rays on a sphere. Selecting nonnegative coordinates and a sum-one section instead gives a simplex. Separately, conservation can impose a true norm equality before any section is chosen. Distinguish the two by rescaling a raw input and observing the claimed invariant. A fixed energy changes, a direction does not.

### Q2 — erasure boundary

Which operation first identifies distinguishable inputs? A chart loses no covered point. A forgotten radius identifies every positive multiple, and an unmarked real span identifies lattices of different index. A metric swap can change a minimum even when every point is recoverable. At a chart pole the input is outside the decoder domain. A second chart can cover it. These are three different failures.

### Q3 — dual pistons and collision line

The forward piston imposes invariance by projecting, compactifying or taking moments. The reverse piston demands a witness for the original observable. They collide exactly at unequal observables on the same fiber, or at an undefined chart denominator. For a metric claim apply the fiber test to pairs with distance as observable, then compare the decoded distance to the requested target distance. The CRT reconstruction below passes the first test and fails the naive product-distance test.

## Recursive audit of the earlier synthesis

Start every claim as **FALSE_BEDROCK_SUSPECT**. The prior numbering skips 1. Audit the unnumbered boundary/interior premise as layer 1, alongside 0 and 2–6. The line numbers in this table refer to `scratch/SOP27_WHY_HOLOSPHERIC_GEOMETRIES.md`.

| Layer | Why did it look necessary? | What survives a second why? |
|---|---|---|
| 0, lines 11–13 | Retrieval favors named motifs. Does isotropy force a shell? | No. Put half the mass at zero and split the rest uniformly over \(\pm\sqrt{2d}e_i\). Mean zero and covariance \(I\), two separated radii. Withdraw the percentage estimate. External examples alone supply no sampling denominator. |
| 1, lines 6–9 | The word “boundary” merged several constructions. Which boundary? | A ray section, metric completion, ideal boundary and matrix norm boundary have different definitions. Even the open SPD cone with the Euclidean metric is incomplete since \(I/n\to0\). A chosen invariant metric changes this. |
| 2, lines 16–19 | Why degree two? Because polarization or covariance was required. Why require it? | Use the parallelogram test below. A single coordinate projection on \(\ell_1^2\) is contractive. Frame transitivity alone gives no spectral decomposition for a nonnormal Jordan block. The Motzkin obstruction at degree six cannot establish failure for every degree ≥4. Nonnegative univariate quartics factor into real squares and positive quadratic factors, hence sums of squares by the two-square product identity. A PSD form can have a kernel. |
| 3, lines 20–23 | Why symmetric cones? Homogeneity and a metric entered implicitly. | Positive scaling does not imply transitivity. In the cone over a square, a linear automorphism permutes four extreme rays. Fixing the rays forces equal scaling by their unique linear dependence, so the induced projective group is finite. Scattering and Fisher require their own domains below. |
| 4, lines 24–28 | Why a canonical round answer? Averaging, extremizing volume or minimizing radius adds an objective. | A trivial compact group preserves every norm. Haar averaging a chosen positive form gives one invariant form. An inscribed ellipsoid retains neither all faces nor all distances. Interval endpoints in a metric tree have a unique midpoint without any vector space. |
| 5, lines 30–34 | Why did the three obstacles seem absolute? Because the retained data were underspecified. | Reopen index, CRT, signature and third moment separately below. Only specified observation maps have proven losses. |
| 6, lines 36–40 | Why glue everything into an adelic CAT(0) space? Similar local descriptions suggested a global theorem. | No specified transition maps, compatibility, metric or comparison proof. CRT can be glued by explicit idempotents. The seed itself asks for a non-tree metric. A universal global object remains FALSE_BEDROCK_SUSPECT. |

The receipt `scratch/RECEIPT_LPI188_HOLOSPHERIC_WALLS.md:5` distinguishes a coefficient obstruction from a sampled grid. Lines 7–8 compare two different metrics. Lines 9–10 evaluate a proposed tree realization. At `scratch/verify_lpi188_holospheric_walls.py:539` a midpoint distance is inferred from a tripod. No nontrivial ultrametric space contains such a midpoint, since \(d(x,y)\le\max(d(x,m),d(m,y))\) forbids both distances being half. The computation belongs to an enlarged tree. Lines 11–12 of the receipt test a signature model, with no deduction of a global polarization.

## Per-wall sieve (§3.4)

### A. Retrieval and radial quotient

- **T1 · prototype/tooling.** `tools/caelis_interpose.py:26` delegates. `studies/caelis-v1/caelis/caelis_interpose.py:117` already retains a raw signal gate, line 244 constructs Gram and triangle features. `tools/epistemic_rag_graph.py:150` and line 275 register hubs, line 1209 is a quantized cosine proxy. `tools/epistemic_web_indexer.py:161` and line 241 list tags. `tools/portal_ingest_interpose.py:32` routes vocabulary. `tools/epistemic_rag_spectral_rerank.py:104` and line 313 use numerical row norms. `tools/braid_matcher.py:2425` computes a rational priority score. These are distinct interventions.
- **T2 · metric.** A positive ray admits either a sum-one or Euclidean unit representative where defined. \((3k,4k)\) maps to \((3/5,4/5)\) under the latter for every positive \(k\). A unit Gram alone also identifies common orthogonal transformations of all vectors. Fixed anchors may resolve that ambiguity.
- **T3 · quotient.** Keep \(r_i>0\) and direction \(u_i\), then \(x_i=r_i u_i\) and raw Gram \(DGD\) with \(D=\operatorname{diag}(r_i)\). Record zero rows separately. Recompute from raw data if radii are gone.
- **T4 · certificate.** Lost scale is exact. A causal estimate of retrieval bias is FALSE_BEDROCK_SUSPECT pending the balanced tooling benchmark. An exact surrogate for a numerical path needs explicit parity evidence.

### B. Fisher–Rao, mixture, exponential and TV

- **T1 · prototype.** On \(x_i\ge0,\sum x_i^2=1\), set \(p_i=x_i^2\). Nonnegative real roots give both inverse identities on the closed domains. Strict positivity corresponds to the interior. For radius two use \(p_i=x_i^2/4\). Dropping sign restrictions folds orthants. Over \(\mathbb Q\) the image consists exactly of coordinatewise squares. The reduced fraction \(1/2\) has odd denominator valuation at 2, so even \((1/2,1/2)\) has no rational lift.
- **T2 · metric.** With \(\sum u_i=\sum v_i=0\), \(g_p(u,v)=\sum u_iv_i/p_i\) equals the pullback of \(4\,dx\cdot dx\) under the unit square-root embedding. The radius-two sphere has shape operator of magnitude \(1/2\), giving Levi-Civita sectional curvature \(1/4\) by the Gauss equation in dimension at least two. The binary simplex has no tangent two-plane. TV is \(\|p-q\|_1/2\). For tangent vectors \((1,0,-1),(0,1,-1)\) its squared parallelogram defect is 1. No Fisher isometry to that norm follows.
- **T3 · dual.** In the interior use \(\eta_i=p_i\) for \(i<n\), \(p_n=1-\sum\eta_i\), \(F=\sum p_i\log p_i\). Then \(\theta_i=\partial_iF=\log(p_i/p_n)\), \(F^*=\log(1+\sum e^{\theta_i})\), \(D_F(p,q)=\mathrm{KL}(p\Vert q)\). The Hessian \(H_{ij}=\delta_{ij}/p_i+1/p_n\) has inverse \(p_i\delta_{ij}-p_ip_j\). Mixture \((-1)\) has zero coefficients in \(\eta\), exponential \((+1)\) in \(\theta\). In mixture coordinates let \(A_i=H^{-1}\partial_iH\). For coefficients \(tA_i\), differentiating \(H^{-1}H=I\) gives \(R_{ij}=t(t-1)[A_i,A_j]\). Thus both endpoints are flat. The midpoint is Levi-Civita by Hessian symmetry. Direct substitution gives \(R_{ij}v=(e_i g(e_j,v)-e_j g(e_i,v))/4\) there. Logs and this chart require full support.
- **T4 · certificate.** Squaring cancels the spherical coordinate constraint. A change of connection supplies flatness. The metric retains its curvature. Averages of distinct unit vectors lose unit length, so the square map cannot preserve ambient affine mixtures. `work/verify_inverse_cancellation_exact.py:196` checks rational differential identities without evaluating logarithms.

### C. Cayley, HoloSphere and NeDO

- **T1 · prototype.** Write \(C(A)=(I-A)(I+A)^{-1}\). For real skew \(A\), \(Av=-v\) forces \(v=0\) by pairing with \(v\). Transpose and commutation give \(C(A)^TC(A)=I\) and \(\det(I-A)=\det(I+A)\). Conversely for orthogonal \(U\) off the pole, \(C(U)^T=C(U^{-1})=-C(U)\). All operations preserve rational entries. The primitive recovered is a skew operator, equivalently the alternating pairing \(x^TAy\) in the fixed frame. Its identification with an operator uses the frame's metric.
- **T2 · coordinates.** For \(J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)\), \(C(tJ)=xI-yJ\) with \(x=(1-t^2)/(1+t^2), y=2t/(1+t^2)\). In the complex convention \(x+iy=C(-it)\), \(t=y/(1+x)\). The round line element becomes \(4\,dt^2/(1+t^2)^2\). Obtuse rotations are covered. For a unit quaternion \((s,v)=((1-|w|^2),2w)/(1+|w|^2)\) recover \(w=v/(1+s)\). This is the \(SU(2)\) chart in `track-s116-holosphere-persistent-megakernel/lean/HoloSphereCellOpInvariants.lean:130` and line 138. Line 407 concerns reversing an action.
- **T3 · inversion and quotient.** \(I+C(A)=2(I+A)^{-1}\), \(I-C(A)=2A(I+A)^{-1}\), so \(C(C(A))=A\). For the rotation \(R(q)\) of any nonzero real quaternion \(q=(a,v)\), \(N=a^2+v^Tv\), \(R(q)=R(-q)\), \(\det(I+R)=8a^2/N\), \(C(R)=-[v]_\times/a\) when \(a\ne0\). The Euler–Rodrigues numerator is defined at `studies/nedo-caelis-precond-v1/lean/NedoCaelisPrecond.lean:1319`, orthogonality at line 1340, determinant at 1383 and scaled rotation at 1395. The Gram determinant at 1465 is a separate identity. Quaternion \(-1\) maps to the identity rotation. Pure imaginary unit quaternions give half-turns. In \(SO(3)\) the excluded axes form \(\mathbb{RP}^2\), and \(-I_3\) is not a rotation.
- **T4 · certificate.** If \((I+U)v=0\) with \(v\ne0\), a finite \(B(I+U)=I-U\) implies \(0=2v\). Conversely invertibility suffices. Along \(t=n\), \(1+x=2/(1+n^2)\) and the inverse equals \(n\). Compact positive-dimensional real rotation groups cannot have a global chart onto their full noncompact Lie algebras. The pole location depends on chart choice. For example the scalar reciprocal chart covers \(-1\). Neither this compactness argument nor the algebraic determinant test proves a universal spherical topology. The real topology argument does not apply verbatim to rational points.

### D. P538 and passive scattering

- **T1 · prototype.** `studies/unified-schur-certifier-v1/lean/UnifiedSchurCayley.lean:391` proves the scalar difference of squares, line 402 tests passivity and line 412 proves a scaled two-port reciprocal lossless identity. Finite matrices with \(Z+Z^*\succeq0\) have \(I+Z\) invertible by the same eigenvector argument using real parts.
- **T2 · metric.** For \(S=(Z-I)(Z+I)^{-1}\), \(W=I+Z\), direct multiplication gives \(W^*(I-S^*S)W=2(Z+Z^*)\). The target is the operator-norm contraction ball with \(I-S\) invertible. A boundary contraction such as \(\mathrm{diag}(1,0)\) need not be unitary. Zero defect means losslessness. The accretive cone has a flat ambient affine structure and contains the skew-Hermitian lineality space.
- **T3 · inversion.** \(Z=(I+S)(I-S)^{-1}=C(-S)\). The requested \(Y=C(S)\) is \(Z^{-1}\) where both exist. With \(T=I+S\), \(T^*(Y+Y^*)T=2(I-S^*S)\). Thus \(C\) bijects accretive admittances with contractions having invertible \(I+S\). In scalars \(\Re Y=(1-|S|^2)/|1+S|^2\). The same identities hold over Gaussian rationals. `work/verify_inverse_cancellation_exact.py:142` implements the faithful real block representation.
- **T4 · certificate.** \(Z=0\) gives \(S=-I\), recoverable impedance and undefined admittance. \(S=I\) gives \(Y=0\) and no finite impedance. An eigenvalue suffices in either test. The proposed single pole for both inverses is falsified. The full contraction ball is convex and contractible, so its chart pole alone cannot force topological wrapping.

### E. Strassen separation and Cantor diagonalization

- **T1 · prototype.** In `scratch/portal_lsernau_abc_lean/repo/src/New/Seed/Tensor/Duality.lean:51` the bounds form an additive submonoid. Lines 92 and 163 obtain a subfunctional and a functional. Line 220 assumes every tensor class has some implied bound. At `scratch/portal_lsernau_abc_lean/repo/src/New/Seed/Tensor/Duality.lean:244`, if all admissible functionals satisfying \(U\le F.\mathrm{logBounds}\) have \(F(a)<\exp x\), then \((a,x)\preceq U\). The proof uses the equations version at line 226 and the contrapositive witness at lines 236–239. Strictness and finiteness matter. This is a tensor preorder with additive bounds, not a generic separation theorem for every preorder.
- **T2 · basis.** A concrete rational model has generators \((1,0),(1,2)\). The coordinates of \((x,y)\) are \((x-y/2,y/2)\). Two covectors \(2x-y,y\) detect membership without any Riesz identification of vectors and covectors. Removing the first accepts \((1,3)\) incorrectly. An empty test family would also be vacuous.
- **T3 · dual.** Separate a failed bound by an admissible functional. For an independent diagonal obstruction, \(d_i=1-f_i(i)\) differs from row \(i\) at column \(i\). This uses only evaluation and a fixed-point-free operation. The source is more specific. `scratch/portal_lsernau_abc_lean/repo/src/New/Seed/Diagonalization/NoVertexReduction.lean:96` uses a quarter-turn and tolerance on the additive circle, line 116 handles two reductions and line 186 rules out uniform reduction. The abstract Boolean diagonal does not reproduce those resource estimates.
- **T4 · certificate.** No Hilbert norm or spherical section enters the displayed separation contract. Claiming the whole proof loses every metric fails. `scratch/portal_lsernau_abc_lean/repo/src/New/Seed/Main.lean:16` explicitly seeks a violation of the tree four-point condition, line 18 points to quadratic behavior later, and line 22 identifies the diagonal argument. The repository version is not rebuilt here.

### F. Ultrametric and circumcenter

- **T1 · prototype.** For nonzero rational \(x\), take \(v_p(x)=v_p(\mathrm{num})-v_p(\mathrm{den})\), \(|x|_p=p^{-v_p(x)}\), and set \(|0|_p=0\). Use a prime \(p\).
- **T2 · metric.** Clear a common denominator. If \(p^k\) divides both numerators it divides their sum. Taking the smaller valuation and subtracting the common denominator valuation gives \(|x+y|_p\le\max(|x|_p,|y|_p)\). With unequal valuations the smaller one survives by reduction mod \(p\). No quadratic form occurs.
- **T3 · quotient.** Retain all residue classes modulo successive powers. Balls at one level partition, and intersecting balls at different levels nest by the strong triangle inequality. Containment gives a tree of clusters after levels are specified. The field points do not thereby acquire geodesics. Indeed every point of a nonempty bounded ultrametric set of positive diameter has the same maximal distance supremum within the set.
- **T4 · certificate.** For \(\{0,1\}\) the two ambient field points both minimize the maximal distance at 1. An interpolating tree supplies a new center at distance \(1/2\). This disproves automatic transfer of unique CAT(0) circumcenters. Finite checks at four primes support the divisibility proof.

### G. Φ₄ CRT and the cube objective

- **T1 · prototype.** Let \(m\ge2\), \(D=m^2+1\), \(n=mD\), \(c=(1,m,m^2)\), and \(\|a\|_n=\min_{k\in\mathbb Z}|a-kn|\). Minimize \(\max_i\|jc_i\|_n\) over nonzero residues \(j\). See `scratch/lpi186_holospheric_recursion/phi4_lean_pr/Phi4SecondPeak.lean:43`, line 52 for the search, and line 79 for the 222 witness. `scratch/lpi186_holospheric_recursion/phi4_lean_pr/AllRankCrtLift.lean:101` warns against unrestricted higher-rank extrapolation.
- **T2 · metric.** At \(m=6\) cyclic minima of sup norm and squared Euclidean norm are 36 and 1333. Concatenating separately centered coordinates modulo 6 and 37 gives 1 and 1, or 6 and 39 with both factors nonzero. CRT is bijective. Changing the norm or admissible set changes the problem.
- **T3 · inversion.** Invert \((a,b)=(j\bmod m,j\bmod D)\) by \(Da-m^2 b\bmod n\). The coefficients reduce to \((1,0),(0,1)\), proving the ring inverse. Recover the cyclic objective by recombining before centering.
- **T4 · certificate and general lemma.** Suppose all three cyclic magnitudes are below \(m^2\). The second gives \(m\|j\|_D<m^2\), hence \(j\equiv s\pmod D\) with \(|s|<m\). The third equals \(\|m^2s\|_n\). For \(1\le|s|\le m-1\) both \(m^2|s|\ge m^2\) and \(n-m^2|s|\ge m^2+m\), impossible. Thus \(D\mid j\), contradicting \(0<\|j\|_n<m^2<D\). Equality is attained by \(j=1\). This proof needs no inner product. It proves the specified family, with no claim of optimality over all generators.

### H. Integral covolume and the leading coefficient

- **T1 · prototype.** For a positive height matrix \(G\) on a marked integral basis and a full-rank integral \(M\), \(\det(M^TGM)=\det(M)^2\det G\). The absolute determinant of \(M\) is the index. The regulator is the Gram determinant, the metric covolume its square root. See `scratch/lpi180_fable_bsd_cr/lean/GramCovolume.lean:63`, line 69 for conditional isogeny scaling, line 151 for rank three, lines 191 and 203 for coset witnesses.
- **T2 · basis.** Unimodular changes preserve the determinant. For \(G=((2,1),(1,3))\) and \(M=\mathrm{diag}(k,1)\), squared correlation stays \(1/6\) and determinant becomes \(5k^2\), as in `scratch/lpi180_fable_bsd_cr/lean/GramCovolume.lean:89`. An unmarked real span cannot distinguish these lattices. A marked basis with its original pairing can.
- **T3 · quotient.** For \(L=z^r(c_0+c_1z+c_2z^2+\cdots)\), \(c_0\ne0\), multiplying by a nonzero constant leaves \(L'/L\) unchanged. The jet ratios \(c_1/c_0,2c_2/c_0-(c_1/c_0)^2\) therefore cannot recover scale. See `scratch/lpi180_fable_bsd_cr/lean/ExplicitFormulaSeparation.lean:65`, lines 74 and 82. Fix a normalization value to lift that ambiguity. Lines 137 and 142 give separate power-sum identities.
- **T4 · certificate.** Exact loss holds in the indicated quotients. Arbitrary rescaling need not preserve the class of normalized arithmetic L-functions. No all-data impossibility theorem for prime sums follows. Integral index is independent of the inner product, while the numerical regulator still needs the height pairing. Torsion, local factors and the order of the Tate–Shafarevich group require separate evidence. No proof of strong BSD is implied.

### I. Three charges

- **T1 · prototype.** At `repos/point-charges`, local ref `origin/pr26`, see `studies/audit-s21g-n3-maxwell-exact-bound/POINT_CHARGES_N3_REPORT.md:29`–32. Assume noncollinear sites \(A_k\), positive charges and nonzero Euclidean distances \(r_k=\|x-A_k\|_2\). Write \(s_k=q_k/r_k^3\).
- **T2 · metric.** For sites \((3,0),(0,4),(-3,-4)\), \(x=0\), \(q=k(27,64,125)\), \(k>0\), distances \((3,4,5)\) give equal stiffnesses and zero force. Substituting taxicab distances \((3,4,7)\) breaks equilibrium.
- **T3 · inversion.** The vector equation \(\sum s_k(x-A_k)=0\) gives \(x=\sum\mu_k A_k\), \(\mu_k=s_k/\kappa\), \(\kappa=\sum s_k>0\). Affine independence gives uniqueness at fixed \(x\). Conversely \(q_k=\kappa\mu_k r_k^3\) restores equilibrium for every positive scale. The proportionality in the area argument must retain that scale.
- **T4 · certificate.** No unit directions are required for this reduction. The physical law still needs distances, and the Hessian contains direction dyads. The inverse is conditional on location and scale. It gives no global uniqueness or equilibrium count.

### J. Parallelogram and second cumulant

- **T1 · prototype.** On a real normed space let \(D=\|x+y\|^2+\|x-y\|^2-2\|x\|^2-2\|y\|^2\). Expanding any quadratic form gives zero.
- **T2 · metric.** The coordinate pair gives \(D=0,4,-2\) for Euclidean, taxicab and sup norms. In the converse direction set \(B(x,y)=(\|x+y\|^2-\|x-y\|^2)/4\). Applying the parallelogram law twice yields \(B(x+z,y)+B(x-z,y)=2B(x,y)\). Set \(z=x\) for doubling, then use half-sum and half-difference for additivity. Continuity extends rational homogeneity to the reals. Symmetry and \(B(x,x)=\|x\|^2\) finish polarization.
- **T3 · dual.** For finite weights summing to one, differentiating \(\log\sum w_i e^{t x_i}\) twice at zero yields \(\sum w_ix_i^2-(\sum w_ix_i)^2=\frac12\sum_{ij}w_iw_j(x_i-x_j)^2\). Covariance is the polarized form on observables modulo almost-sure constants. Distributional symmetry is unnecessary.
- **T4 · certificate.** The quadratic residues are forced when retaining the parallelogram law or the second cumulant. Neither requires normalizing the inputs. Switching to absolute deviation changes the statistic.

### K. Lorentzian polarization

- **T1 · prototype.** The matrix \(J-I\) with all-ones \(J\) in dimension three has eigenvalues \(2,-1,-1\). It models a signature only. See `scratch/RECEIPT_LPI188_HOLOSPHERIC_WALLS.md:11`.
- **T2 · basis.** Invertible real congruence preserves inertia. Positive, negative and null values \(6,-2,0\) occur at \((1,1,1),(1,-1,0),e_1\).
- **T3 · quotient.** For \(H=(1,1,0)\), its orthogonal plane consists of \((a,-a-2b,b)\). There \(-Q=2((a+b)^2+b^2)\). Retain the removed component \(B(x,H)/B(H,H)\) to reconstruct \(x\).
- **T4 · certificate.** Restricting and reversing sign gives positivity on the plane. No positive-definite basis change on the full space exists. A specific geometric intersection lattice requires an additional identification.

### L. Odd moments

- **T1 · prototype.** Compare equiprobable \(\pm1\) to \((-1,0,2)\) with masses \((1/3,1/2,1/6)\). Both lie in the prior support interval.
- **T2 · metric.** Both have mean zero and variance one. Their third central moments are zero and one. A quadratic summary cannot separate them.
- **T3 · dual.** Reflection negates the third moment, and averaging with the reflected law destroys it. Preserve the signed third derivative of the cumulant generator to distinguish them.
- **T4 · certificate.** The witness proves insufficiency of the first two moments. The specific arithmetic distribution behind a symmetric-square trace is a separate claim and is not inferred from these examples.

## G3 generative axes and Stage-1 kill gates

| Axis | Concrete theorem target | Falsifier or control |
|---|---|---|
| Minimal axiom stripping | Cayley graph theorem in a unital ring with 2 invertible. Two denominator-cleared equations characterize the chart. | Kill gate A rejects a graph solution without a two-sided inverse for the denominator. In characteristic two, identity maps to a zero denominator and the equations degenerate. |
| Constraint-drop inversion | Square-map image theorem for nonnegative rational vectors with common denominator. | Kill gate B rejects unrestricted rational surjectivity at the binary midpoint. Dropping signs gives a distinct collision. |
| Higher-order residuals | Third-moment separation lemma for laws on the stated support. | Kill gate C rejects the proposed pair if either mean or variance differs, or the third moments agree. |
| Bottleneck bypass | Cyclic minimum theorem for every integer \(m\ge2\) by reduction to the small residue \(s\) in G. | Any nonzero \(j\) with all three centered magnitudes below \(m^2\) kills it. Enumeration covers \(2\le m\le12\). |
| Cross-domain transfer or obstruction | Recovery theorem for ray observables. The same fiber criterion tests charges, Gram determinants and logarithmic jets. | Equal retained records with unequal requested outputs kill a decoder. Reattach radii, index or a scale and retest the exact inverse. |

A further self-peel asks whether the fiber test itself is bedrock. It characterizes set-theoretic recoverability only. A decoder may require irrational roots, be discontinuous, or be badly conditioned near the pole. For example \(dt/d\phi=(1+t^2)/2\) for \(t=\tan(\phi/2)\). A stable numerical reconstruction would require a quantitative distance from the pole. No stability claim is made.

## Law-3 trust boundary and proof handoff

- **SOURCE_READ.** The cited repository declarations have been inspected, without rerunning their dependency graphs. The label PURE_MATHLIB_STRONG is withheld for imported custom tensor definitions. In particular `rel_of_forall_lt` uses the actual tensor implication and hypotheses in E. Do not replace it with a definition of membership as the conjunction of all desired inequalities.
- **CUSTOM_DEF_FAITHFUL, limited scope.** The local Pure-Init graph requires both \(y(1+x)=1-x\) and \((1+x)y=1-x\). For invertible \(1+x\) it has exactly one solution by evaluation. Multiplying out gives both denominator products equal to 2. A left and a right inverse obtained using one half must coincide. This is a non-vacuous proof in arbitrary associative unital rings with the stated inverse of 2. Matrix specialization still needs the ambient ring instance and the unit/determinant equivalence.
- **KERNEL_CHECKED.** `work/inverse_init/Inverse.lean:142` flips the graph, `work/inverse_init/Inverse.lean:154` constructs it, `work/inverse_init/Inverse.lean:169` proves existence iff the denominator is a unit and `work/inverse_init/Inverse.lean:184` proves the round trip. Lines 7–33 give both homogeneous circle identities and pole. Lines 35–62 supply the spin norm, determinant, zero criterion and one cyclic row of the rotation equation. Lines 66–83 give scalar passivity and both port denominator norms. Lines 88–109 prove finite-list square mass, nonnegative injectivity and a scalar affine mass identity. Lines 111–131 prove the oblique cone equivalence, Boolean diagonal, divisibility threshold, coordinate parallelogram and two-weight variance. These last models are deliberately narrower than a reconstruction of the source libraries.
- **EXACT_FINITE.** `work/verify_inverse_cancellation_exact.py:62` compares independent elimination and determinant tests. Lines 105, 153 and 196 exercise rotations, passive matrices and probability coordinates. Lines 259, 284, 321 and 347 exercise order, arithmetic, moment/signature and charge witnesses. Examples are exact, not universal quantification. The cone and finite diagonal are hand-rolled models. The rational curvature check uses the differentiated connection formula in dimension two. No transcendental values are approximated.
- **DERIVED, not kernel checked.** The differential geometry, topology, general CRT proof, matrix adjoint and positivity arguments, arbitrary-dimensional polarization and interpretation of the external proofs are mathematical arguments in this report. Neither the complete tensor theorem nor analytic information geometry is claimed as a new Pure-Init formalization. The literal KG-MATH claim of curvature removal by reparametrization fails. The unrestricted rational simplex bijection and common scattering pole fail too. Preserve these counterexamples in any corrected formal target.

### Reproduction

From the directory beside this memo, the three commands below all returned 0, with 35,536 checks, zero stderr bytes and byte-identical stdout. An AST scan found zero bare assertions and zero floating or complex literals. The script uses only integers and rational arithmetic for numerical values.

```sh
python3 -I -B work/verify_inverse_cancellation_exact.py
python3 -I -O -B work/verify_inverse_cancellation_exact.py
python3 -I -B -W error work/verify_inverse_cancellation_exact.py
```

The three captures are in `work/inverse_r4/`. Stdout SHA-256 is `5768d83f786fe330d269214588563b4a2352b5e5cdef8a4b93c78bef24b90b73`. Script SHA-256 is `ebe99868a2dcfe270475f26b735fe50b57163dd87ad28764bcee66447fab2198`.

```sh
cd work/inverse_init
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker -v Inverse
lake env leanchecker -v --fresh Inverse
```

Lean 4.36.0, only Init imported, warnings fatal. All four commands returned 0. The audit covers 24 theorems and reports only standard axioms (propositional extensionality, choice and quotient soundness) or none. The audit text is in `work/inverse_r4/axioms.txt`.

### Gate status for this single report

Run from the expedition root with the default two-report threshold.

```sh
python3 -I -B tools/sop27_generative_gate.py --files scratch/lpi189_anti_holosphere/STAGE_S0_FORK_ASTRA_MATH.md --modules caelis_interpose epistemic_rag_graph epistemic_rag_spectral_rerank epistemic_web_indexer portal_ingest_interpose braid_matcher --derived rel_of_forall_lt Phi4SecondPeak GramCovolume ExplicitFormulaSeparation NoVertexReduction HoloSphereCellOpInvariants NedoCaelisPrecond UnifiedSchurCayley POINT_CHARGES_N3_REPORT
```

G1–G5 and G7–G8 pass. **G6 fails, overall FAIL** for one report. `tools/sop27_generative_gate.py:195` counts nonempty reports, line 207 checks sieve markers and line 219 checks Gestalt and self-peel markers. Counts alone cannot verify independence or mathematical correctness. The final fold must supply the independent second family and run the gate on the combined reports. No sibling report was consulted, no family count was simulated, and no tooling benchmark result is claimed here.
