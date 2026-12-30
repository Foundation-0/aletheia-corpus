# Door 27 appendix · Local operators, transport and the first failures

**Two exact identifications matter here.** The rank-two symmetric-square matrix in math0 is literally the challenge matrix at degree two. Its trace-zero conjugation interpretation has an integral defect at 2. Separately, every finite probability space with positive weights in the continuum model can be realized isometrically inside the challenge's flags, conditional on a heighted place system. That realization lands entirely at height zero. It explains both the precision of the overlap and why averaging by itself cannot pay an arithmetic height.

## How to audit these results

Let `E=[REDACTED_SECRET:unix_home_path]/Projects/expedition`, `P=[REDACTED_SECRET:unix_home_path]/Projects` and `G=E/scratch/sprint_dec24/portals_dec29_gln_pnp`. Use these labels below.

* **Ch** is `G/raw/mit_gln_challenge.lean`, SHA-256 `7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d`. I use its definitions and stated hypotheses only. For example Ch:10341,10355 contain proof placeholders.
* **GF** is the actual source at [constantterm/gln 9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations), locally `G/astra_round2_oracle/sources/GaussianModel/Foundations`. **AZ** is `GaussianModel/AbcAndZeta` at the same commit under `G/shtuka_legs_door/door7_cross_repo_convergence/sources/constantterm/gln`. In particular, GF has proofs of the rank metric and joint law. The occurrences of `symPowerMatrix`, `grDist` and `ShtukaOf` cited below are from Ch. No claim about identical identifiers in the full upstream source is needed.
* **M, F, C, V, Q, B** are the Foundation-0 repositories math0, definition, continuum, cave-expedition, quotient-lp-bounds and bayt-al-hikma. A number is a pull request. Use [LOCAL.tsv.gz](LOCAL.tsv.gz) to retrieve exact head, Git blob, SHA-256, paths, line numbers and declaration spellings. For example, decompress and filter the tab-separated rows on fields 1–2 equal to `continuum` and `103`. In field 7, `door7` means the blob can be read with `gzip -dc G/shtuka_legs_door/door7_cross_repo_convergence/sources/objects/<blob>.gz`. `git` means local object data. The Git blob hash was recomputed in both cases.
* The proofs below are mathematical arguments for this audit. They are independent of re-elaborating Lean. The function `check_local` tests the exact algebra and finite witnesses. Gaussian quantiles enter only through the proof of existence, with their prescribed masses used symbolically. No decimal approximations to those quantiles are used.

## 1. Matrix identity and what reaches the Frobenius leg

[M #285](https://github.com/Foundation-0/math0/pull/285) was opened on December 20 and merged on December 21, 2026. The head is `85caef980cde565f17af7d6e43da0212d4152310`, merge `1a4afd31bc50bfdbb32821be6cdd1cb0fd26ab7a`. The main file `sym2_spectral_defect_tate_dim3/Sym2Frobenius.lean`, blob `bd77b12b604a37f396cd8009e8eceab01edf7ce8`, gives `sym2`, `sym2_mul`, `sym2_trace`, `sym2_det` at 60–77 and `frob`, `sym2_frob_trace`, `sym2_local_factor` at 79–94.

**A · Exact action.** Strip off the word “Frobenius”. For \(g=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\) the three columns in Ch:2622–2623, `TotallyRealAndCMFunctoriality.symPowerMatrix 2`, consist of coefficients of \((a+cX)^{2-j}(b+dX)^j\), in increasing degree. Expansion gives exactly
\[
S(g)=\begin{pmatrix}a^2&ab&b^2\\2ac&ad+bc&2bd\\c^2&cd&d^2\end{pmatrix}.
\]
The identification is the identity in the displayed bases after extending scalars from integers to complex numbers. It commutes with multiplication because substitution of the two linear forms composes. For \(F=\left(\begin{smallmatrix}0&-p\\1&a\end{smallmatrix}\right)\), expansion gives \(b_p=a^2-p\) and \(\det(I-yS(F))=1-b_py+pb_py^2-p^3y^3\). Ch:9915 uses the trace in a sum on SU(2), with a separate character factor. Equality of the polynomial action does not equate a good-prime companion matrix with an SU(2) parameter. Even \(I,-I\) have equal symmetric square and distinct traces in dimension two.

**B · Exact restriction to conjugation.** Ch:28643–28648 defines `Spanned ρ` by adjoining the image over the integral coefficients. Ch:28671–28675 uses conjugation by a power of the Frobenius matrix. Suppose the representation has dimension two. In the ambient trace-zero endomorphisms use \(E_{12},H=\mathrm{diag}(1,-1),E_{21}\). Put \(T=\mathrm{diag}(2,-1,-2)\). Then
\[
 \mathrm{Ad}(g)T=T S(g)/\det g.
\]
Indeed on products of column vectors the map is \(vw^tJ+wv^tJ\) with \(J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\). Substitution and \(g^tJg=\det(g)J\) give the identity, including the determinant twist. It holds for powers and inverses. It identifies representations over characteristic zero and over the integral full matrix ring for odd residue characteristic. The test clears the determinant and compares polynomials on a tensor grid. Degrees in each variable are at most three for the determinant and companion formulas, at most two in the multiplication formula. Four and three distinct grid values, respectively, suffice by repeated univariate interpolation.

**Sharp integral obstruction and correction.** Over the full \(\mathrm{GL}_2(\mathbb Z_2)\), any integral intertwiner from the ordinary symmetric square twisted by the inverse determinant becomes diagonal over \(\mathbb Q_2\). Testing \(\mathrm{diag}(3,1)\) produces distinct weights \(3,1,1/3\) on both sides. For \(U=I+E_{12}\), equating the columns for \(xy,y^2\) forces a diagonal intertwiner \((u,v,w)\) to satisfy \(u=-2v,\ w=2v\). Its determinant is \(-4v^3\). Thus an integral isomorphism cannot exist and the minimum valuation two is attained. A smaller image group may remove this obstruction.

For the correct integral lattice identify the divided square with the image spanned by \(x^2,2xy,y^2\) in the rational symmetric square. The outer columns of the middle row of \(S(g)\) are even, and \(T/2\) on this lattice is unimodular. To keep the scalar as well, the following is an equivariant isomorphism of modules for conjugation over \(\mathbb Z_2\)
\[
M\longmapsto(t,B)=(\operatorname{tr}M,2M-tI),\qquad
M_2(\mathbb Z_2)\simeq\{(t,B)\in\mathbb Z_2\oplus\mathfrak{sl}_2(\mathbb Z_2):B\equiv tI\pmod2\}.
\]
The inverse is \((B+tI)/2\). Reducing the two ambient components modulo \(2^{n+1}\) suffices to reconstruct \(M\bmod 2^n\). The loss of a bit is sharp for separate ambient reductions, since \(0\) and \(2^{n-1}E_{12}\) have the same pair modulo \(2^n\). This distinction matters for Ch:27796–27810 (`Res`, `Res.down`, `Res.map`). Taking the intrinsic quotient of the glued lattice is a different operation from reducing its two ambient components separately.

The scope ends at the action. A scalar representation generates only the scalar algebra. Even when the order is full, the trace-zero part is not an algebra with unit. For instance \(E_{12}E_{21}=E_{11}\). Nothing here identifies the boxes, proves either bound in Ch:28674–75 or supplies the trace pairing law Ch:28680–82. The extra bit and the scalar must be accounted for in any such extension.

## 2. From the local rank calculus to the graded distance

**A · A shared reduct.** In F use `lean/Definition/Premodule.lean:30–48,55–68,118–121,162–193,202–215,243–249` and `lean/Definition/ResidualEqualizer.lean:108–128`. The latter track starts at `524121ce3ac31b28b7740f9867b757d098081941` on December 21. The files are on F main `f728fe894dcc91e6f1e0231e0e358f175f5931fd` and in `P/definition` at F #18. Compare AZ `Foundations/RankModule/Premodule.lean:6–26,106–116`, GF `LinearAlgebra/Lattice.lean:6–10,23–25,63–84` and Ch:10329–10358.

Fix arity. Take matrix action at the identity, identify rational ranks with their real images, and retain the lattice and rank. The two universal mapping laws restricted to identity maps give join and meet. Monotonicity, antisymmetry and strictness give the ranked order, and bottom has zero rank. Thus this is an exact transfer at the rank-lattice signature. Rank-preserving lattice homomorphisms pass through unchanged and compose unchanged. Conversely that signature supplies no matrix actions on other arities. GLN's real valuations need not be rational.

With \(r\) the valuation, put \(e(X,Y)=r(X\vee Y)-r(Y)\). This is GF `exc` and F `residualPlus` at the identity. F `residualMinus` then equals \(e(Y,X)\). The modular equality gives
\[
d(X,Y)=e(X,Y)+e(Y,X)=r(X\vee Y)-r(X\wedge Y).
\]
F and AZ both name `dist_mapSup_add_dist_infComap_le`. Its statement transports with the same maps and modular rank law. The proof bounds the two joins of outputs by the outputs on the joined inputs, then cancels the two modular sums. This is direct evidence of a common arithmetic source. F `ROOT_ISOLATION.md:7–14` explicitly traces the earlier ABC tree. It distinguishes five declaration traces from import-only evidence.

**B · Exact lost distance.** Ch:27932–27935 defines `grDist` and its flag integral. Ch:28036–28042 uses the latter inside `size_harderNarasimhan` with extra boundedness and splitting hypotheses. Take a chain \(\bot=A_0\le\cdots\le A_n=\top\) and put \(F_kX=(X\wedge A_{k+1})\vee A_k\). Then
\[
d(X,Y)-\mathrm{grDist}(X,Y)
=2\sum_{k<n}\big[r(F_kX\wedge F_kY)-r(F_k(X\wedge Y))\big].
\]
Indeed \(r(F_kX)-r(A_k)=r(X\wedge A_{k+1})-r(X\wedge A_k)\). Sum for \(X,Y,X\wedge Y\) and subtract. Each bracket is nonnegative by monotonicity. By strictness, equality of the distances holds exactly when every piece preserves the meet of this pair. Integration gives the corresponding identity for integrable step flags. The endpoint assumptions on the chain are essential.

In a Boolean sublattice containing the chain the condition is automatic by distributivity. For a minimal failure take the rational plane with normalized dimension and the chain through \(\mathbb Qe_1\). The distinct lines \(\mathbb Qe_2,\mathbb Q(e_1+e_2)\) have distance one and identical pieces, so the graded distance is zero. A one-dimensional subspace lattice or a one-step exhaustive chain cannot lose distance. This refutes inversion of that observable on arbitrary subspaces. It does not contradict the one-sided Harder–Narasimhan estimate.

## 3. A finite probability space inside the challenge

**A · Exact isometric embedding under the challenge hypotheses.** Let \(W\) be a Ch `HeightedPlaceSystem` and \((I,p)\) any finite nonempty probability space with positive weights. Choose \(\Omega\) with two elements. The one-coordinate chart with the equality partition satisfies `IsChart` because the map to its sole quotient is bijective. Ch:27835–43 assigns it centered Gaussian variance \(\log 2>0\). By Ch:27879–93 its event map preserves binary unions and intersections of measurable sets and sends their probabilities to ranks. Comparable events of equal probability have equal image by strict rank. Thus changes on null sets have no effect, using the intersection to compare both events. The full and empty events map to top and bottom.

The Gaussian has continuous strictly increasing distribution function with limits zero and one, by its positive continuous probability density and finite mass. Choose successive quantile intervals of masses \(p_i\). Each interval modulo null endpoints is an intersection of at most two chart half-rays, using coefficients \(1,-1\). By Ch:27988–97 half-rays have height zero. Nonnegativity and submodularity imply closure of the zero-height locus under meet and join. Consequently the images \(B_S\) of all unions indexed by \(S\subset I\) have height zero. They form a Boolean sublattice with \(r(B_S)=\sum_{i\in S}p_i\). Positivity gives injectivity.

Send any real-valued function \(f\) to the flag \(Y_f(t)=B_{\{i:f_i\ge t\}}\). Its law is \(\sum p_i\delta_{f_i}\), so it is an antitone flag of finite second moment. In GF `Flag/Defs.lean:8–18,37–59` and `Flag/JointLaw.lean:45,57–83,146`, the joint law is uniquely specified by the ranks of the quadrant intersections. These are \(\sum_{i:f_i\ge s,\ g_i\ge t}p_i\). Therefore
\[
 \operatorname{pair}(Y_f,Y_g)=\sum_i p_i f_i g_i,\qquad
 d_2(Y_f,Y_g)^2=\sum_i p_i(f_i-g_i)^2,\qquad
 \operatorname{height}(Y_f)=0.
\]
The last equality uses Ch:27980. Replacing each step by its reduction preserves the two-variable law by Ch:27906–14,27982,28005–06 and GF `Flag/Map.lean:56,145–49`. For example rank preservation follows already by taking both inputs equal in `meet_neutral`. Every quadrant rank is then preserved. This gives a concrete subsystem in each reduction, with no claim of a functorial choice of quantile order across all finite spaces.

**Exact obstruction to every height depending only on rank.** For any finite \(\Omega\) of size at least two the same equality chart has variance \(\log |\Omega|>0\). Half-rays realize every rank strictly between zero and one, all at height zero. The endpoints also have height zero. Hence even allowing a different function \(h_\Omega(r)\) on each finite nonempty carrier forces every such height to vanish identically, including the singleton by `ht_inl` into its product with a two-element set. In particular F's residual identity suggests the candidate \(h=r(1-r)\). It satisfies the endpoint constraints and has submodular gap \(2e(X,Y)e(Y,X)\), from Section 2 by expansion. The centered half-ray has rank \(1/2\) and candidate height \(1/4\), which violates `ht_chart`. A positive height must distinguish some equal-rank elements. This conditional theorem neither assumes that positive height occurs nor constructs a place system.

**A · Averaging and refinement on this image.** In [C #103](https://github.com/Foundation-0/continuum/pull/103) at `95795cd652245820099ff79223e6efce914b40f6` put `C103=studies/entropic-madelung-equilibrium/analysis/lean4/EntropicMadelung`. The file `C103/FiniteResolutionEquilibrium.lean:151–59,170–89,215–34` gives `mass`, `avg`, `avg_idem`, `avg_symm`, `inner_avg_left`, `avg_fine_coarse`, `avg_coarse_fine`. Work with positive weights normalized to sum one. For a partition \(b\), write \(P_b f\) for its weighted block means. Every block has zero residual weighted sum. Thus for a block-constant \(u\),
\[
 d_2^2(Y_f,Y_u)=d_2^2(Y_f,Y_{P_bf})+d_2^2(Y_{P_bf},Y_u).
\]
Positive mass gives uniqueness of this minimizer within the encoded block-constant flags. For a refinement \(c\) and \(c\)-constant \(g\),
\[
 \langle f-P_bf,g\rangle=\langle P_cf-P_bf,g\rangle.
\]
Apply the same zero-residual argument on each refined cell. Taking \(c(i)=(b(i),b(\sigma i))\) resolves each next-block indicator. This transports the precise identity of [C #104](https://github.com/Foundation-0/continuum/pull/104) `c0f35dab73a16d5ab192cf0e0631540afb578397`, `studies/entropic-madelung-equilibrium/connections/lean/RefinedDefect.lean:40–65`. Its port at `C103/RefinedDefect.lean:41–66` is one line later. The new head has blob `23206947cfa66447336dba7ce47a257c5c94ea94` there, and `a1b6de2efa100e114bb880ae679626d125b86df2` for the unchanged finite-resolution file. See `E/scratch/sprint_dec24/continuum_pr101_equilibrium/PR103_REFINED_DEFECT_PORT_RECEIPT.md:5–20`. With \(b=(0,0,0,1),\ \sigma=(1,2,3,3)\), starts zero and one have the same refined label and different second future labels. One-step resolution is insufficient for all times.

**B · Scope of projection.** AZ `Model/Gaussian/Model/ConditionalProjection.lean:11,52–61,75–89,99–102,168,207–219` defines `ModP.condProj` by nearest projection to a stabilizer-fixed subcone. Equating it to the finite average requires precisely the projected target on the inputs considered. For an invariant finite Hilbert representation, if its fixed subspace equals the block-constant space, uniqueness above suffices. Necessity for equality on every vector follows by comparing the ranges. The event embedding alone specifies no such LocalPerm action. At a more basic level C #87 `studies/brownian-tap-schur-tripod/TapTripod.lean:218–235` gives the tripod Gram matrix with diagonal one and all off-diagonals minus one. It takes value \(-3\) on the all-ones vector. A blanket Hilbert identification of CAT(0) cones fails. C #88 `studies/schur-green-information-bessel/SchurGreenMaster.lean:244–256` proves `nested_loss` under a positive definite Gram hypothesis and positive semidefinite border.

## 4. Which coarse operations survive

**A for an algebraic identity, B for the geometric conclusion.** In the LF text `E/scratch/sprint_dec24/portals_dec29_dissection_jihaoliu/raw/2612.0205_fulltext.txt:10104–15`, Liu, Lemma 10.12(1), gives commuting idempotent pullbacks on derived sections. In any endomorphism algebra with commuting idempotents \(P_i\), the product \(H=\prod_i(1-P_i)\) is idempotent, since factors commute and square to themselves. On a vector space its image is \(\cap_i\ker P_i\) since \(P_iH=0\) and \(H\) fixes that intersection. These formulas pass to a finite weighted space whenever its averages commute. For uniform weights on a square and coordinate labels \(0011,0101\), the product is \(vv^t/4\) for \(v=(1,-1,-1,1)^t\).

Already for three uniform atoms and labels \(001,011\), in that order, \(H_{01}=-1/4\) but \((H^2)_{01}=-1/16\) in zero-based indexing. Two atoms give only the constant or identity projection. Thus even simultaneous idempotence of the individual averages does not give this transfer without a commutation check. Liu's identification of the summand with cohomology supported on the diagonal additionally uses the actual folds and extension by zero. The finite matrices carry no such support map. Likewise an ordinary degree-zero finite dual cannot implement the real Cartier shift in Scholze, `G/shtuka_legs_door/scholze_jugendtraum/Jugendtraum_fulltext.txt:2499–2506` (Expectation 9.1 and the discussion following it). For a nonzero line the former has nonzero degree-zero cohomology and the latter has zero there. A derived object and its degree are essential.

**B · Equilibrium versus exact dynamics.** M #85, merge `d60fd6d7fa5e93d7560fe594a45d0a0f4d4551c2`, `studies/physics-positivity-lumpability/PhysicsPositivityLumpability.lean:573–634`, gives `p11_lumpability_commutation_telescope` and `p11_exact_lumpability_zero_error`. The induction needs nonexpansion of the macro map and a uniform one-step bound. In C103 `FiniteResolutionEquilibrium.lean:27–48`, the corresponding exact linear condition \(P+Q=1,\ PUQ=0\) yields \(PU^t=(PU)^tP\) since \(PU=PUP\). It permits \(QUP\ne0\), as seen with \(P=\mathrm{diag}(1,0)\) and \(U=I+E_{21}\).

For row-stochastic kernels, [Q #26](https://github.com/Foundation-0/quotient-lp-bounds/pull/26) `76a5a12622eb688f7b3290b00c454b492cdc65de`, `certificates/hodge_lumpability_coarse_graining/DeepCoarseGraining/HodgeLumpability.lean:39–61,143–148,252–272`, supplies `defect_two`, `leaks_zero_iff_defects`, `commute_iff_leaks_zero`. Let \(V\) lift block values, \(A\) average, \(AV=I\) and \(Q=I-VA\). Inserting \(VA+Q\) between the two copies of \(K\) gives
\[
 AK^2V-(AKV)^2=(AKQ)(QKV).
\]
The earlier `E/track-s248-boltzmann-lumpability-metashield/BoltzmannLumpability.lean:97–121,266–280,599–667` has a decisive control (`witness3_detailed_balance`, `witness3_not_lumpable`, `witness3_p2_obstruction`). Its file SHA-256 is `8aa279f386cf1b2a0fc3224cae830ea59e419337f484b7f91151975f3bcfd17f`. For
\[
 K=\tfrac13\begin{pmatrix}2&1&0\\1&1&1\\0&1&2\end{pmatrix},\qquad b=(0,0,1),
\]
uniform weights satisfy detailed balance by symmetry. Rows zero and one assign different probabilities \(0,1/3\) to the singleton. The two-step difference above is \(\left(\begin{smallmatrix}1&-1\\-2&2\end{smallmatrix}\right)/36\). This is a minimal failure since partitions of two states always lump. The equilibrium hypothesis cannot replace the operator comparison.

## 5. Arithmetic information that a metric erases

**A · The same integer gauge, with two different outputs.** [V #36](https://github.com/Foundation-0/cave-expedition/pull/36), head `cccaf6af54c84c7421e327baa2f41a836aa4dcf2`, merge `d3a539234f5d245c1f3ec18d4faca2ecb80066b6`, predates the December proof material. The exact local file `E/publish/rescue/cave-expedition/studies/cave-shadow-gauge-obstruction/GaugeShadow.lean` is blob `51b9020d236fe85f9967eee5e10420d278174696` at checkout `4ae533e541440c2a7551d7a9cb44c7a08dc2c44b`. Lines 15–27,41–56,136–58 give `rotU`, `rotV`, `theoremB_shadow_invariant`, `theoremB_axis_unidentifiable`, `witness_345_shadow`, `witness_345_axis_moves`. Set
\[
 A=5I_2,\qquad B=\begin{pmatrix}3&-4\\4&3\end{pmatrix}.
\]
Adding a zero row realizes the V columns in three dimensions. V observes the sum of column outer products, \(MM^t\). F observes \(M^tM\) before padding. For these square matrices both equal \(25I\) before padding. They also have determinant 25. This step uses the scaled orthogonality of the chosen square matrices. The two Gram operations differ in general.

F main `explorations/lean/Explorations/ResidualExamples.lean:431–447` gives `p5_gram_index_null`. The mod-5 kernel sizes are 25 and 5. The entry gcds 5 and 1 determine the first Smith factors and the determinant determines the second. Hence the valuation pairs are \((1,1),(0,2)\). In `CoreBridge.lean:505–520,535–558` in the same directory, `mat5I` and `matRot34` encode the **assigned** exponents. The gcd argument supplies the link to the integer matrices outside those definitions. `p5Rank2_truncatedIndex_formula` is \(I_n=\sum_i\min(n,d_i)\). The two indices are 2 and 1 at depth one, both 2 from depth two onwards. Thus the next increment \((-1,-1)\) closes only the first state. See also `E/scratch/sprint_dec24/definition_convergence/DEFINITION_CONVERGENCE_SYNTHESIS.md:86–133` and F #19 `explorations/lean/Explorations/PhiQuotientConvergence.lean:1199–1240` for the doubled-index and ramified filtration calculations.

**A on finite profiles, B beyond.** F #16, merge `b866648b5f6684aa16a229ee9c471fa9e2b05458`, introduced the place layer. F main `lean/Definition/PlaceLattices.lean:302–306,579–604,711–737` and AZ `Model/Adelic/Lattices/SubspaceHeightInequalities.lean:12–19` share `truncatedIndex_map_le` on integral inputs. The composite of the first lattice image and the second map lies in the second image computed from the intermediate lattice. Subtracting valuations reverses that inclusion. In one nonzero diagonal direction with input valuations \(a,b\ge0\) the inequalities reduce exactly to \(\min(n,a)\le\min(n,a+b)\le\min(n,a)+\min(n,b)\), taking \(a\) for the outer map. F `AdelicSlope.lean:298–313` assumes `total_le` before eliminating the height budget.

[F #38](https://github.com/[REDACTED_SECRET:private_org_ref]/pull/38) `098bc7ec1790eceb4814c4f62213e3da1fe4c012`, `studies/definition-depth-spectrum/lean/DepthSpectrum/Realization.lean:730–746`, gives `depth_spectrum_classification` in an existential bare model allowing image rank at most one. For fixed positive integer rank \(r\) and sorted nonnegative integral depths, \(\Delta_k=(I_{k+1}-I_k)/r=\#\{d_i>k\}/r\). In addition to that theorem's nonnegative decreasing profile with initial value at most one, one needs eventual zero and the grid \(r\Delta_k\in\mathbb Z\). These conditions suffice because the multiplicity of depth \(k\) is \(r(\Delta_{k-1}-\Delta_k)\), setting \(\Delta_{-1}=1\). Summation gives \(\sum_i d_i=r\sum_k\Delta_k\). The constant half profile and a single third at rank two isolate the two failures. This bijection encodes states. Compatibility of successive lattice maps requires extra information.

**B · Potential descent and the cap direction.** Q #22 `e72a6d697c65851fdf22eec8794f99249095ed05`, `certificates/trio_quotient_dichotomy/QuotientDichotomy/Descent.lean:91–99`, gives `finite_fiber_descent` with both project and lift inequalities. For an integer walk allowing all permutations of increments with permutation-invariant cost, the profile determines a sorted representative. Relabeling each coordinate and the corresponding increment together lifts each edge to every representative with unchanged cost. The reverse projection is immediate, so the gauge can be zero. A terminal cost separating the two Gram examples cannot descend through their common Gram and determinant. Q #30 `2be009c885a06519f8c8b2d587166e94eb318c7b`, `studies/quotient-fiber-diameter/lean/QuotientFiberDiameter.lean:25–42`, gives `diameterOfSoundBound` and `attainedFiberShortfall`. Any common lower bound is at most the smaller value.

Q #31 `76243ac26a09ca48a62c75fc2b93074dfbed1298`, `studies/complementary-cap-tariff/README.md:9–19`, is in the current snapshot. Its precise transferable inference is \(B\le z\le\sum x_i\le\sum b_i=B\), together with \(x_i\le b_i\), forcing every slack to vanish. With reversed marginal inequalities and \(z\le B\), the triple \((3/2,1,2)\) with both caps one defeats this inference under subadditivity. This supplies a check on a saturated-sum argument, with no deduction of an arithmetic constant from an LP.

**C · Another occurrence of the rotation, a different map.** At B main `b6e008cddf75fcbd802c14f9efe248894749c5d3`, `heritage-exact-operators/HeritageExactOperators.lean:89–97` has `tusi_matrix_curl_annihilation`, introduced by `67ae0e656845c7032a23675e64e633cea0fd5250` on November 26. The same file at `P/bayt-al-hikma` head `8011484651e417a2529742ae0296744cb5cbdcda` has blob `f111fb2100c6740b3585c212aa69ea6a31e4cd12`. Averaging \(B/5\) and its transpose gives \((3/5)I\), which fails idempotence. Cancellation of the skew part alone therefore cannot realize the conditional projector or a Liu fold.

## 6. Remaining leads and coverage

Dates, titles, authors and alternate heads in [the historical PR ledger](d7_all_prs.tsv.gz) and [the current PR ledger](open.tsv) distinguish merges, drafts and follow-ups. These rows locate the additional source families without assigning them stronger conclusions.

| Lead | Where the reading changes |
|---|---|
| F #12, #13, #15 | `archive/abc-improved-2026-12-21/lean/PlainCount.lean` is a separate copy. `studies/lifted-cone-defect-and-pr12-lifting/REPORT.md:1–12` limits its claims. `THE_DEFINITION_PLAIN.md:11–13` is a dependency guide. See the ABC appendix for the arithmetic lineage. |
| F #17–20 | `lean/Definition/NoSeed.lean:190–241` separates a four-point tie from an ordered comparison. #18 `explorations/lean/Explorations/CyclotomicGluing.lean:40–99` treats central-pair congruence. #19 refines the prime-five test above. #20 `explorations/rigidity_and_congruence/DefinitionMasterTheorem.lean:1431–1455,1660–1696,1738` supplies a positive semidefinite criterion and cone constructions. These do not establish a common global height. |
| F #21, #22 | `studies/eim1-continuum-wick-duality/README.md:5–17` and `studies/wick-bernoulli-phi-continuum/README.md:5–13` treat dispersion, recurrences and related tests. No identification of these operations with adic Frobenius or Witt addition is evidenced. |
| F #49 | `studies/witt-pole-spectrum/lean/WittPoleSpectrum/Superadditive.lean:166,203–217` gives `witt_level_stable_iff_superadditive` and `upper_half_low_coord_pole_failure`. The source itself separates stability under substitution from the missing pole estimate. |
| C #94 | `d88bfc1c74602895072cedc4b46686a6e8453b83`, `studies/after-the-proofs-derivative-and-non-tree-distance/README.md:3–13,33,51–54`, dated December 19, expressly reads the earlier ABC rewrite and distinguishes a derivative substitute from a global Frobenius map. |
| C #101–104 | The research intake and physics follow-up are distinct from the projection identities used above. The pre-existing local dossier is `E/scratch/sprint_dec24/continuum_pr101_equilibrium/`, including `pr102_wave7_audit/PR102_WAVE7_THEOREMS10_11_AUDIT_REPORT.md`. The exact port from #104 to #103 is separately traceable. |

**Index boundary.** [LOCAL_index.py](LOCAL_index.py) joins the five full default trees and 108 open PR changed-path lists to cached trees or local Git objects. The two selected M directories complement the full historical M declaration index. Each path is counted once per head and scope. A repeated blob is counted on each path. The text search and single-line declaration recognizer are aids to navigation, with possible comment and multiline errors. No theorem count is inferred from them.

| Repository | Main paths | Open delta paths | Contents matched to Git blob | Lean path rows matched |
|---|---:|---:|---:|---:|
| B | 234 | 112 | 346 | 36 |
| V | 1610 | 207 | 1817 | 8 |
| C | 956 | 277 | 1073 | 294 |
| F | 95 | 1112 | 905 | 418 |
| Q | 65 | 232 | 297 | 153 |
| M selected | 26 | 0 | 26 | 9 |
| Total | 2986 | 1940 | 4464 | 918 |

The 4,464 matches represent 3,464 distinct blobs. All 918 Lean path rows in this index have matching source bytes. The 462 gaps are explicit. Local objects lacked 302 F and 122 C blobs, predominantly data and site assets. The current C #102 tree at `d4400746ee13ca42502dafcd284fb93db056e16d` was absent from the local sources used here, covering 38 changed paths, none ending in `.lean`. The index retains those paths and the PR SHA. The older Door 7 snapshot at `23435a7eb8f4180cf91e5dd20da456f1e8ab65ab` cannot authenticate the new contents. This is an independent local coverage statement. The later [remote supplement](supplement.tsv) verified each of those 462 missing paths against the pinned PR or default Git blob, including 461 text files and one binary asset. Join on repo, ref, commit/head and path. This brings the combined coverage to 4,926 path rows, including the 38 at the newer #102 head. The table above isolates what was available locally.
