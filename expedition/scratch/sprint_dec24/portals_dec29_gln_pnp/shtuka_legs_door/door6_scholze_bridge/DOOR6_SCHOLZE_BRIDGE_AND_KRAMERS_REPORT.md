# Door 6 — Scholze’s real isocrystals, Alpöge’s operators, and the limits of the comparison

**The exact bridge is the odd-weight quaternionic vector space.** At a real spectral parameter the finite eigenspace in the combined points statement carries precisely the antilinear operator needed for one odd grade of Scholze’s real isocrystals. Choosing the grade is extra data. Neither the determinant shift nor the trace test supplies that choice. Two independent obstructions to a larger identification are divisibility of the scale group and loss of the collision diagonal.

| Question | Result | Evidence |
|---|---|---|
| Does the Kramers argument have a missing intertwiner? | No. Both witnesses represent the same cup. Their underlying functions coincide. The full conjunction implies even central order. | Source deduction and a standalone Lean proof of the abstract implication |
| Does a CM turn reconstruct the form? | Yes for an additive turn. The two pointwise identities alone fail, even for a positive definite rational form. | Lean proof and Lean counterexample |
| Can two ordered jumps fuse? | No legal finite sequence of moves can merge them. Coincident labels violate strict monotonicity. | Source definitions, Lean transport and order proofs, exact finite tests |
| Can two embedding values agree? | Yes on constants. Acting on leg 2 cannot create a new equality of full values with leg 1. Evaluation at one coordinate is weaker. | Source identities and Lean inverse-action lemma |
| Is the Lang premise inhabited? | Yes for the repository interface with the lattice input in section 6. The identity quotient has zero kernel, yet the conclusion still tests stability. | Explicit source-level witness, conditional on the supplied repository infrastructure |

## 1. Scope and evidence

I read the supplied [page-marked notes](../scholze_jugendtraum/Jugendtraum_fulltext.txt) through Lectures I (pp. 6–15), V (43–50), VI (51–55), VII (56–59), VIII (60–65), and the definition and variants on pp. 19–20. The numbering in the contents has two lectures called IV. The relevant local Langlands lecture is §6. The [PDF](../scholze_jugendtraum/Jugendtraum.pdf) has SHA-256 `6d7e95abfee8d1224ce0c8243555dfe02827fadfaea371e49f58841913e226a0`. The preface describes ongoing work. The disclaimer on p. 14 and footnote 6 on p. 15 leave the global construction and the comparison open.

Below, **C** denotes [Challenge.lean](../scholze_jugendtraum/Challenge.lean), with line numbers. **G** denotes the [local Lean extracts](../fetched_gln/). I cross-checked the [previous audit](../OPUS56_ABSOLUTE_SHTUKA_LEGS_AUDIT.md), [summary](../scholze_jugendtraum/SCHOLZE_JUGENDTRAUM_T0_SUMMARY.md) and [component extracts](../scholze_jugendtraum/alpoge_shtukas_components.lean.txt) against definitions. Supplementary single-file reads used `gh api` pinned to `9924a353b78b2920c20fdf585ae0e302d6206451`. No clone or proof export was used.

The local challenge concatenation gives **statements**, including proof placeholders at C37753 and C37755. The supplied status snapshot at 06:34 UTC still listed comparator and Lean paranoid as running. Presence among targets, an import, and completed verification are three different facts. This audit makes no live verdict about those external checks. Only the independent [Lean file](ScholzeBridgeKramers.lean) was compiled here.

### Three source interfaces

* **S1**. C28665–28689 gives `ShtukaOf` for a representation, an integral trace on its spanned algebra, boxes indexed by real scale, and an ultrafilter index. Its fields are `low`, `scale`, `value`, `frobenius`, `short`, `unique` and `algebra`. There is no tuple of marked points. C37222–37223 includes `RepresentationHasShtuka` and the separate Lang clause in `AbelianMotives.Shtukas`. C37755 names that package. The points package at C37753 is separate again.
* **S2**. [G, AR_Defs_Shtukas.lean, 16–35](../fetched_gln/AR_Defs_Shtukas.lean) gives `Numbers (Exponent n) (2 * frank n)`, sign control, tests against fixed chains, an exceptional chain and a transformation equation on products of polytope tests. For \(r=\mathrm{frank}\,n\), precomposing the tests by the action of \(h\in\mathrm{linearGL}\,n\) multiplies the number by \(\mathrm{absDet}(h)^r\). [Toric/Defs.lean, 37–47](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/Toric/Defs.lean#L37-L47) gives a real-linear functional on `Chow E`, concentrated in degree \(2r\), with a positivity condition. `Signed` bounds \((-1)^rY.\mathrm{num}(\xi^2)\) below by a negative controlled square under specified domination and decomposition hypotheses. Calling this a countably additive signed measure would add structure. [G, NumberFieldShtukas, 85–103](../fetched_gln/AR_ModeratePlaces_NumberFieldShtukas.lean) assembles an example for \(2\le r\).
* **S3**. **A** consists of two partial field embeddings into a chosen `Lin` built from a generic model. **B** consists of filtration jumps in a totally ordered scale and a separate predicate on specified jump data. Their types differ. [G, OverIntegers, 24–54](../fetched_gln/Results_Clauses_Shtukas_OverIntegers.lean) connects frames to field-stability tests and simple bars to a far model via `PhiSimple` with \(b<a\). It does not assert that the two embeddings are two jump positions. The layer names in this report follow the brief and do not classify every declaration named shtuka.

## 2. Six operator comparisons

| Axis | Scholze | Alpöge | Transfer test |
|---|---|---|---|
| 1. Base and self-product | Sections 1.2–1.3 seek families \(S\times\operatorname{Spec}\mathbb Z\). §7.1 transmutes a topos with six operations by \(S\mapsto[S]_D\) over \([*]_D\), preserving finite limits and countable colimits. \(\mathcal O_1=D(S)\), \(\mathcal O_2\) records kernels. The global internal 1-affine object remains proposed. | `World` gives additivity of rank and multiplicativity on disjoint supports. `Spaces.Exact` separately tests the meet of the left and right lifts. `System.events` realizes Gaussian chart events. | A numerical product law survives. It supplies neither maps from all test bases nor a universal fiber product. Cartier duality enters later as a constraint on sections. |
| 2. Real place | Def. 9.2 chooses the nonsplit real conic. Thm. 9.5 and the following description give half-integral slopes and \(\alpha^2=(-1)^n\) in grade \(n\). | `Flow.pos` is additive with a central real section. `H1.U` is a continuous unitary right action. The two points clauses together give an antilinear \(J\) with square \(-1\). | The odd-grade linear algebra matches exactly on finite stable spaces. Scale provides no grade. |
| 3. Duality | Expectation 8.1 identifies a derived Cartier dual of compactly supported sections with sections of a twisted coherent dual shifted by one. | S1 tests membership by boundedness of right multiplication followed by trace, at the same real bound. | Both use evaluation. A filtration test alone has no derived shift, dualizing line, adjoint or base-change statement. |
| 4. Legs | Def. 2.5 removes a union of graphs. Remark 2.6 optionally retains an ordered chain of modifications. Repeated graphs are allowed. | S3-A has an invertible group action on embedding values. S3-B applies two half-open interval updates subject to strict order. | Fixed-value equality is invariant under the first action. The second excludes the labelled diagonal. Neither operation implements geometric fusion. |
| 5. Category and effectivity | Sections 6–7 retain automorphism groups, sheaves on strata, spectral actions and coefficient dependence. | S1 uses eventual estimates, near-full sets of places, normalized limits and equivalence of boxes. | Asymptotic equivalence can discard all finite exceptions. A categorical correspondence also need not produce computable bounds. |
| 6. Constructive overlap | Forget a pure odd grade to its vector space and antilinear operator. | Restrict the combined points representation to a finite, \(J\)-stable spectral space and forget the action. | The common category is finite-dimensional quaternionic linear algebra. A separate two-embedding translation model retains S3-A’s operator equations. No compatibility between those two outputs is supplied. |

### Rank, degree and the first obstruction

In ordinary schemes terminality gives \(\mathbb Z\otimes_{\mathbb Z}\mathbb Z\simeq\mathbb Z\). Scholze explicitly sidesteps a choice of \(\mathbb F_1\) (p. 11). On pp. 52–55 the expected norm map has an \(\mathbb R_{\ge1}\)-action. Away from the coefficient prime the prime-\(p\) piece uses a torsor for \(\mathbb R_{>0}/p^{\mathbb Z}\), an internal characteristic-\(p\) Banach field and a quotient by Frobenius paired with multiplication by \(p\). Its Witt-vector neighborhood and the product of the \(T_p\) for \(p\ne\ell\) still leave local pieces to construct. In particular, identifying an absolute self-product with a Cartier dual is unsupported.

C10215, 10387–10409, 10565–10588, 10644–10664 and 11305 give the ambient subobjects, ranked lattice, countable permutation supports on `Site = ℝ`, and disjointness. For bounded, independently supported inputs the identities are
\[
 r(X\otimes Y)=r(X)r(Y),\qquad
 d(X\otimes Y)=r(Y)d(X)+r(X)d(Y).
\]
For nonzero ranks the normalized degree adds. `slopes_tens` also adds upper bounds on specified subquotients. C16152ff has a separate `Square` with translations. C27874–27893 and C28009–28016 give the exact product and limiting versions for systems. These are distinct interfaces. The real-valued ultralimits and inequalities need their stated hypotheses, beyond ordinary first-order Łoś transfer.

Two direct obstructions follow.

1. `IsPacking` realizes an isomorphism by the two projections of a graph between \(Q^m\) and the unit object for every finite \(m>0\). Rank exactness and additivity give \(m\,r(Q)=1\). Already \(m=2\) excludes a realization of all these objects by ordinary vector bundles preserving unit and numerical rank. No fixed positive finite rescaling handles every \(m\).
2. Any additive assignment of a half-integral **slope increment** to every additive rational scale shift vanishes. Double the assignment to land in \(\mathbb Z\), then halve the argument repeatedly. Every value is divisible by every power of two. `Grading.no_scale_to_weight` proves this by integer descent in Lean. The same proof works for real shifts. It leaves a single cyclic subgroup free to have a nonzero integer character.

Conversely, ranks and slopes alone forget automorphisms. For example, the identity and its negative on the same real line bundle induce the same numerical data. A functor factoring through a discrete numerical record therefore fails faithfulness on that category. These arguments constrain particular proposed functors. They do not exclude an enriched construction. C28017–28045 gives a Harder–Narasimhan averaging operator with monotonicity, mean, shift, direct sum and chart laws. No map to a deformation problem with a divided-power thickening and lifted Hodge filtration is given. A Grothendieck–Messing comparison would require those additional inputs.

## 3. The real place and Kramers parity

### Which sign is geometric?

Def. 9.2 (p. 60) takes \(FF_{\mathbb R}=\operatorname{SB}(\mathbb H)\). Over \(\mathbb C\) it is \(\mathbb P^1\), with the fixed-point-free antiholomorphic descent map \([z:w]\mapsto[-\bar w:\bar z]\). The split \(\mathbb P^1_{\mathbb R}\) has real points. The quotient of the complex sphere by this involution gives the \(\mathbb{RP}^2\) of pp. 62–63. The theorem on p. 61 classifies ordinary bundles. It imposes no \(\mathbb C^\times/\mathbb R^\times\)-equivariant structure. The circle in §7.2 comes from the finite prime.

The ample generator \(\mathcal O(1)\) pulls back to \(\mathcal O_{\mathbb P^1_{\mathbb C}}(2)\). With \(n=2\lambda\), Thm. 9.5 and the following paragraphs give

| Grade | Slope | Endomorphisms of the stable factor | Antilinear operator on the multiplicity description |
|---|---|---|---|
| even | integer | \(\mathbb R\) | \(\alpha^2=+1\) |
| odd | strictly half-integral | \(\mathbb H\) | \(\alpha^2=-1\) |

The sign concerns the graded linear description of \(\mathrm{Isoc}_{\mathbb R}\). Ordinary descent on the total descended bundle still satisfies the cocycle condition. On the complex line of degree \(n\) the antipodal lift has square \((-1)^n\), as follows by taking powers of the displayed lift on \(\mathbb C^2\) or its dual. The matching sign on the multiplicity space cancels it. A slope-zero real line is an immediate counterexample to a universal quaternionic assertion.

### What the points statement actually implies

C18961–18967 defines `eigen` as the **cardinal rank of the complex span** of simultaneous solutions of
\[
 \sqrt{\mathrm{exp}_Z(z)}\,U_z v
       =\exp(s\,\mathrm{pos}(z))v\qquad(\text{every }z).
\]
The set of solutions is already a linear subspace, being an intersection of kernels. C10684–10719 gives \(\mathrm{exp}_Z(z)=e^{\mathrm{pos}(z)}\). Thus the ordinary eigencharacter is \(\chi_s(z)=\exp((s-1/2)\mathrm{pos}(z))\). At \(s=1/2\) it is identically one.

1. Assume the **statement** `Results.points_are_zeros_definition`, C37753. C19039–19042 gives a hard example with the field of characteristic zero, all required instances, \(\Theta,Z,N\), and `Z.Lie`. C19018–19021 then supplies `RationalPointsTheorem.exists_H1` (C18901). Fix that one space and that one `h`. Obtain `h.RationalPointsDuality` from the same forward statement and `h.ZerosArePoints₂` from C19023–19026 using hardness. There is no change of space between these steps.
2. C18979–18986 defines `IsCup` including alternation and a volume condition. C19001 supplies **one** \((\omega,\varepsilon)\). Instantiate both C19004–19006 `star` and C19011 `quaternions` on this very proof. The former gives a conjugate-linear contraction \(A\) commuting with each \(U_z\), with additional conclusions on certain parts. The latter gives an antilinear isometric equivalence \(J\) with \(J^2=-1\). Both give
   \[
    \omega(u,v)=\langle Au,v\rangle=\langle Ju,v\rangle
       \quad\text{for every }u,v .
   \]
   Taking \(v=Au-Ju\) kills the norm square of the difference. Therefore \(A=J\) pointwise and \(JU_z=U_zJ\) globally. Neither the uniqueness-up-to-phase clause nor the conditional norm assertion in `star` is needed. Applying the two clauses to unrelated cups would leave extra work.
3. Antilinearity sends \(E_s\) to \(E_{\bar s}\), and \(J^{-1}=-J\) gives surjectivity. At the center \(E_{1/2}\) is \(J\)-stable. C19010 equates its cardinal rank to the natural number `analyticOrderNatAt completedRiemannZeta (1/2)` coerced to a cardinal. This gives finite dimension with that value. The upper bound at C18996 alone would not suffice.
4. Apply the parity theorem below. The result is **`Even (analyticOrderNatAt completedRiemannZeta (1/2))`**. This is a mathematical implication from the conjunction. `ZerosArePoints₂` in isolation supplies neither a cup nor commutation. The result says nothing about simplicity at a nonreal zero, and includes dimension zero.

The exact shared category has objects finite complex spaces \(E\) with an antilinear \(J\) squaring to \(-1\), and complex-linear maps commuting with \(J\). Put \(E\) in grade **one**, zero elsewhere, with \(\alpha=J\). This gives a fully faithful functor to the pure grade-one subcategory of the linear description on p. 61, with inverse evaluation at grade one. Every fixed odd grade works. Grade one is a convention, independent of the numerical value \(s=1/2\). There is no tensor closure of just this grade. Tensoring two odd grades gives even grade. The full `H1` can be infinite dimensional, and an isocrystal need not carry the chosen Hilbert norm, cup, flow or zeta identity. Expectation 9.6 on p. 62 remains a further global assertion.

### Lean theorem and field boundary

`Kramers.Flat.Steps S E n` records successive independent one-vector extensions ending at \(E\). Starting at zero gives the usual basis-length definition of dimension. `Flat.exchange`, `Steps.cut` and `dimension_unique` prove the exchange step and uniqueness of length. The proof constructs the basis exchanges directly, without assuming an invariant complement or a dimension-drop lemma.

For stable \(S\) and \(x\notin S\), suppose \(Jx=ax+u\), \(u\in S\). Applying \(J\) gives
\[
 (1+\bar a a)x=-\bar a u-Ju\in S.
\]
The nonzero scalar is invertible, a contradiction. `pair_mod` therefore supplies two successive independent extensions and `stable_pair` proves their span modulo \(S\) stable. `even_steps` uses strong induction and basis exchange. `independent` handles the zero-relation formulation. `LinearFamily.kramers_plane` proves dimension two, inclusion in the common eigenspace and invariance under \(J\) and every operator. `kramers_parity` proves \(n=k+k\). `same_cup` and `parity_of_cup` formalize the witness identification and the abstract finite spectral implication.

The field condition is \(1+\bar a a\ne0\) for every scalar. A completely unrestricted field claim is false. With identity involution on \(\mathbb F_5\), multiplication by \(2\) squares to \(-1\) on a one-dimensional space and commutes with the identity. Even a nontrivial involution can fail the condition, for example swapping the sign of \(\sqrt2\) in \(\mathbb Q(\sqrt2)\) gives norm \(-1\) for \(1+\sqrt2\), so \(Jz=(1+\sqrt2)\bar z\) works in dimension one.

`Gauss` is exactly \(\mathbb Q(i)\) on two rationals. Its conjugation, inverse witness and norm obstruction are proved explicitly. `Turn.complex_action` builds \((a+ib)x=ax+bIx\) on a rational space, `Turn.quaternionic` derives semilinearity from \(JI=-IJ\), and `Turn.rational_kramers` specializes the result. The abstract proof applies over \(\mathbb C\) by its usual scalar laws. There is no identification of \(\mathbb C\) with \(\mathbb Q^2\), and no formal import of Mathlib’s cardinal rank, analytic functions or the external challenge.

## 4. Hermitian reconstruction and the height audit

On any additive abelian group \(M\) with rational-valued \(h\) satisfying the parallelogram law, put
\[
 B(x,y)=\frac{h(x+y)-h(x-y)}4.
\]
`Polar.zero` and `even` give \(h(0)=0\), \(h(-x)=h(x)\). Hence \(B\) is symmetric and odd in each slot. Subtract the parallelogram identities centered at \(x+y\) and \(x-y\) with increment \(z\) to obtain
\[
 B(x+z,y)+B(x-z,y)=2B(x,y).
\]
Exchange \(x,z\) and use oddness to obtain additivity. This works without dividing a group element by two. `diag` gives \(B(x,x)=h(x)\). The group conclusion is biadditivity. On rational spaces `Rational.map_rat` clears the actual numerator and denominator of a Lean `Rat`, giving both scalar laws in `scale_left` and `scale_right`.

For **additive** \(T\), \(T^2=-1\), \(hT=h\), direct substitution and then replacement of \(y\) by \(Ty\) yield
\[
 B(Tx,Ty)=B(x,y),\qquad B(Tx,y)=-B(x,Ty).
\]
The second identity makes \(T\) skew-adjoint for the symmetric form. The alternating form is \((x,y)\mapsto B(x,Ty)\). Set \(H(x,y)=B(x,y)+iB(x,Ty)\). Theorems `height`, `turn`, `hermitian`, `H_add_left/right`, `H_linear` and `H_antilinear` prove the diagonal, multiplication by \(i\) in the first slot, conjugate symmetry, both sums and both Gaussian scalar laws. No sign or nondegeneracy hypothesis was used, so positivity does not follow.

**Literal counterexample without additivity.** On \(\mathbb Q(i)\) let \(h(z)=z\bar z\). Take \(Tz=iz\) on \(h=1\) and \(Tz=-iz\) elsewhere. It preserves \(h\), hence stays on the same branch twice, and squares to \(-1\). But \(B(1,2)=2\) and \(B(T1,T2)=-2\). `Counterexample.par`, `iso`, `sq`, `dot`, `fails` and `not_additive` verify all of this. An endomorphism in the usual CM sense supplies the missing hypothesis.

**What is actually in C.** C18719–18736 fixes a square root of \(-1\) and the curve \(y^2=x^3-x\). C18788 acts on the line coordinates by \((v_0,-v_1,v_2,iv_3)\). C18790–18793 `IsSum` requires independent lines and a presentation condition. C18803–18805 defines `canonical` via `limUnder` of a height of the doubled-point line divided by \(2\cdot4^r\). Convergence for rational points is the separate C18900 `tate` conclusion.

C18879–18890 **starts with** a complete complex inner product space and a dense span of rational classes. For rational inputs with a valid sum \(R\) it gives
\[
 \mathrm{cls}(R)=\mathrm{cls}(P)+\mathrm{cls}(Q),\qquad
 c(R)=c(P)+c(Q)+2\operatorname{Re}\langle\mathrm{cls}(P),\mathrm{cls}(Q)\rangle .
\]
The turn clause maps a related point to \(i\,\mathrm{cls}(P)\). C18896–18899 supplies sums for independent pairs and existence of turns, copies and translates. The stated interface lacks an everywhere-defined group law on these rational points, an explicit identity \(c(P)=\|\mathrm{cls}(P)\|^2\), and an explicit global turn-isometry law for \(c\). The displayed sum law makes the defect \(c-\|\mathrm{cls}\|^2\) additive on allowed sums. Establishing its vanishing requires an additional argument. On the image in the Hilbert space the squared norm itself satisfies the required identities. With Mathlib’s second-slot-linear convention the reconstructed first-slot-linear \(H(x,y)\) is \(\langle y,x\rangle\). These distinctions preclude inferring a discrete Mordell–Weil lattice or a BSD specialization from the fields alone.

## 5. Legs, modifications and fusion

### Geometric diagonal

On pp. 19–20 (lines 572–621) each \(x_i:S\to X\) gives \(\Gamma_i\subset X_S\) and the Frobenius isomorphism is over \(U=X_S\setminus\bigcup_i\Gamma_i\). There is no pairwise-distinct hypothesis. When two maps agree, the union has just one support there and the ordered tuple still has two entries. For instance, a trivial bundle with its trivial Frobenius isomorphism admits \(x_1=x_2\). For a chain of modifications, disjoint graphs let one reconstruct the intermediate bundles from the composite. At coincidence even a composite identity can factor through a line modified at \(x\) and then modified back. The intermediate lattice is extra information. This is the geometric setting for collision and convolution. Remark 8.6 discusses Beilinson–Drinfeld Grassmannians with arbitrary numbers of legs. Def. 2.5 by itself proves no sheaf-theoretic fusion theorem, and concerns function fields.

### S3-B has a strict order obstruction

[G, Results_Clauses_Shtukas_Defs.lean](../fetched_gln/Results_Clauses_Shtukas_Defs.lean) defines decreasing jet filtrations (12–21). The relative position (60–73) uses mixed second differences of intersection dimensions, with multiplicity at \(j-i\). A band is constant given the subset of finite cuts strictly below the argument (104–111). Its jumps are \(P=\{c:T(c)\ne T(c+)\}\) (120–144). A redundant cut is removable because the neighboring constant values agree. Thus labels may be indexed by the subset of actual jumps already passed.

At 180–184 the guard for \(c\to d\) requires \(c\in P\) and, for every \(x\in P\),
\[
 (x<c\Longrightarrow x<d)\quad\land\quad(c<x\Longrightarrow d<x).
\]
If \(x=d\ne c\), one of these implications says \(d<d\). Crossing another jump is excluded for the same reason. The identity move is allowed. The two updates replace \(T\) by \(T(c)\) on \((c,d]\) for a right move and by \(T(c+)\) on \((d,c]\) for a left move. The other interval is empty. The resulting jumps are exactly \((P\setminus\{c\})\cup\{d\}\) because the transported consecutive band values remain unequal. In logarithmic coordinates the order and half-open endpoints are unchanged.

`Bands.transport` proves the update formula for an arbitrary label function on passed cuts. `ordered`, `no_collision` and `ordered_path` prove strict order preservation, including finite compositions using the updated support. This is an exact rational model of the guard and updates. The argument about removing redundant cuts in a finite real-valued band is the preceding source-level deduction.

At 221–230 `ShtukaCondition` separately requires a dense subgroup, compact support, local constancy from the left, `StrictMono a` and nonzero types. For all sufficiently small \(t>1\) in the subgroup, \(T(\mu/t)=T(\mu)\) outside the windows \((a_i,ta_i]\), and the indicated relative position across each window is \(l_i\). Strict monotonicity gives injectivity even before testing modifications. For a finite ordered tuple the windows can be made disjoint using adjacent ratios. An empty or singleton tuple raises no collision question. `IsBars` at 205–213 does allow different bar indices to share an endpoint. This is one jump of a filtration and does not give two coincident labels in `ShtukaCondition`.

**Formal obstruction.** No total assignment of all two-leg families to these strictly ordered pairs can preserve labelled coincidence and restriction to the diagonal. Apply it to the trivial diagonal family just given. The image would have \(a_0=a_1\) and \(a_0<a_1\). A limit losing a jump, a new label set, or an added convolution object would change the operation. This argument works independently of any repository-wide search.

### S3-A has a different invariant

[G, ShtukaField_Defs, 33–36, 95–118, 225–264](../fetched_gln/GaussianModel_AllRanks_ShtukaField_Defs.lean) gives generic points along ultrafilters, `Sht W n : Lin`, and the action. [G, Legs, 13–58](../fetched_gln/GaussianModel_AllRanks_ShtukaField_Legs.lean) gives two `PartialFieldEmb` maps on `legField L n`. For an admissible \(Z\), their values after a generic embedding are the ultrapower diagonal of \(Z\) and the ultralimit of \(\mathrm{frob}_{\log\mathrm{density}((x.\mathrm{pt}\ i).g)}Z\). With \(F_t=\mathrm{frob}_t\), \(D_t=\mathrm{flow}_t\), \(A_g=\mathrm{act}_g\), the exact equations are
\[
 D_t e_i(Z)=e_i(F_tZ),\quad
 A_g e_1(Z)=e_1(Z),\quad
 A_g e_2(Z)=e_2(F_{v(g)}Z),\qquad v(g)=\log\mathrm{absDet}(g).
\]
The second-leg action rule and the group multiplication rule require membership in `linearGL n`. Outside it `act` is defined to be the identity. The positive sign of the shift comes from inverse relabelling and the inverse determinant density. \(A_gD_t=D_tA_g\). Commutativity of the shifts on the two images does not imply all ambient Hecke operators commute.

**Equality of full values.** The inverse-action lemma gives the exact equivalence
\[
 A_g e_2(Y)=e_1(X)\quad\Longleftrightarrow\quad e_2(Y)=e_1(X).
\]
Apply \(A_{g^{-1}}\) and use `act_leg₁`, or act forward for the converse. Lean `Hecke.fixed_meeting` proves this for any left inverse and fixed point. Both embeddings agree on included constants by `leg₁_const` and `leg₂_const`. Conversely, any such common value forces \(F_{v(h)}Y=Y\) for **every** admissible \(h\), by acting and using injectivity on the domain. Thus an input moved by even one such shift separates the embeddings.

One can sharpen the distinction at the source level. The proof of [G, Cone/ShtukaLeg, 14–22](../fetched_gln/GaussianModel_AllRanks_ShtukaField_Cone_ShtukaLeg.lean) starts with a `Sht` subobject moved by flow at time one. If every admissible unit-arity value were fixed by \(F_1\), use exactly its `exists_values` and integral generic point. At every index `legField_invariant` puts the representative in the leg field. The formulas `emb_flow` and `emb_eq` would give identical embeddings of that subobject and its translate, a contradiction. This strengthens the proof by replacing its final use of neutrality with the hypothesized fixedness. See also [FarValues, 82–115](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/ShtukaField/FarValues.lean#L82-L115). Scalar adelic matrices belong to the subgroup by [RestrictionOfScalars/Defs, 181](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/RestrictionOfScalars/Defs.lean#L181). For \(n>0\) take the scalar with real component \(\exp(1/n)\) and finite components one. Its log absolute determinant is one. Hence the maps as a whole are distinct under the source assumptions although they share values. This deduction uses the source proof and the usual adelic absolute determinant, outside the standalone kernel check.

**What was searched.** In all 26 local G Lean files the only hits for `CanMove`, `moveLeg` or `ShtukaCondition` were the definitions in the band file. [Cone/DiagonalsFiltrations](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/ShtukaField/Cone/DiagonalsFiltrations.lean#L87-L100) uses disjoint sites and a rank computation. Its name alone supplies no coincident-jump operation. I found no fusion declaration in the inspected files. I make no claim about every uninspected module, the full dependency closure, or the existence of a different compactification.

### Minimal translation model

Given an additive parameter group, an action \(F\) on a set \(X\), and an additive character \(v\) of a Hecke group, take sections \(s(r)\) with values in \(X\). Define
\[
 e_1(x)(r)=x,\quad e_2(x)(r)=F_r x,\quad
 D_t s(r)=F_t(s(r)),\quad A_gs(r)=s(r+v(g)).
\]
Evaluation at zero is a left inverse to both embeddings. Composition follows from \(v(gh)=v(g)+v(h)\). The Lean instance uses one free rational orbit plus a fixed symbol, `Option Rat`. The fixed symbol models a constant. On the free orbit the **evaluated** equality is \(x=r+y\). In particular, taking \(v(g)=x-y\) gives equality at the test coordinate zero after translating. This is compatible with `sections_distinct` and `section_meeting` for full sections. There is no assumption that zero is a generic point of the repository filter. These are injections of sets and operator identities. They carry no partial-field, bundle, descent or fusion construction.

## 6. Non-vacuity of the Lang premise

The proposition at C28702–28710 is universal in \(I,R,O,Q,V,\mathrm{tr},g,\omega\) for a fixed \(W\) with `NoisesExist`. The following witness works for **every such system with the repository’s `W.HasShtukas` interface**. This additional source input is explained in step 4.

1. **Index and place.** Set \(I=\mathbb N\) with an ultrafilter extending the cofinite filter and \(U_i=i+1\). This meets C27732–27737. A principal ultrafilter cannot satisfy divergence. By C27618–27620 and C27998 the pushforward of volume by \((\mathrm{char},\mathrm{anchor})\) is `countPrimes.prod haar`. The set \(\{5\}\times\mathrm{GalQ}\) has positive measure. Choose one place above 5 and use it constantly. C27747–27759 makes 5 moderate, even of size exponent zero. No divergence of the primes is required.
2. **Rank one.** Use \(R=O=Q=\mathbb Z_\ell\), for example \(\ell=7\), with the `Adic` instance C27784–27791. Let \(G=\mathrm{GalQ}\), \(\rho(\sigma)=1\) for every \(\sigma\), \(S=\{2,3\}\), \(\mathrm{tr}=\mathrm{id}\), \(g_i=\mathrm{id}\). The trivial representation here has rank one. The zero module would violate the nontriviality requirement. In C28240–28249 the congruence error is zero and all inertia conditions hold. The trace pairing is nondegenerate by testing against 1. The underlying module is free finite and nontrivial. The subgroup has index one, and a single identity group element gives an `IsFrame` at \(e=0\) since its image spans \(R\). The ramified log sum is constant, hence polynomially bounded eventually. Take \(C=1,m=u=1\) in `Small.traces`. Thus C28292–28300 holds.
3. **Good place and quotient.** Five is prime and avoids \(S\). Every Frobenius belongs to the whole group, giving `GoodPlace` at C28304–28312. Surjectivity is immediate and the kernel is zero, so the commutation requirement holds.
4. **The essential lattice input.** C28272–28283 and C28302 use a particular \(Y=Z(W,V,1)\) built by spreading marks, averaging and tensor transport. Replacing it by \(\beta\) without proof would leave a gap. [Local Shtuka/Defs, 109–118 and 173–178](../raw_shtuka_src/Motives_Shtuka_Defs.lean) gives `HasShtukas.zFacts` from `Small`, then `ZFacts.toIsShtuka.lattice` at \(s=1,\Delta=0\) and the chosen good place. This yields \(\phi.\mathrm{IsLattice}(Y)\) for \(\phi=W.\mathrm{fibre}(I,\omega,0)\). The [pinned Shtuka/Main, 12–22](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Shtuka/Main.lean#L12-L22) builds `hasShtukas` under its scaling and background instances. [LangTheorem/Main, 149–184](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/LangTheorem/Main.lean#L149-L184) uses exactly this lattice specialization in `theoremE`. The [assembly, 10–14](../fetched_gln/Motives_AbelianVarieties_ClassicalResults_Assembly_MainTheorems_Shtukas.lean) invokes `theoremD` and `theoremE` on its chosen \(W\). The argument uses the independent lattice input, never the conclusion of Lang to establish its premises.
5. **Closed.** For C28396–28400 choose \(P=O,\ Y'=Y,\ f=\mathrm{id},\ a=0\), both factor maps the identity, \(m_i=1,\ b=0\). `IsLattice.smul` at the integer 1 and `SizeLE 1 0` give the required `Bdd` (C28144–28157). Both differences in `Null` are identically zero, so belong to every `mults`. `IntSize 1 0` follows from positivity and \(\log 1=0\).
6. **Stability of partMod.** C28519–28520 intersects a noise subgroup with the kernel of the induced residue map. `Res.map id` is identity and C28350 `hom_id` makes the induced map identity on noise. The intersection is bottom for every \(n,t,s\). Choose \(\nu_0=0\) for every \(T>0\). The quantifiers are substantive even before this simplification. For example, take \(t_i=\lceil T U_i/\log\ell\rceil,\ n_i=t_i,\ \nu=T,\ s_i=1\).

**Remaining content of the conclusion.** C28426–28456 defines the inverse limit, projections, action and balls. For identity \(g\) its action on that limit is identity. C28512–28513 and C28522–28530 force \(k=0\) if `Spans` holds. Each supposed generator is eventually zero by `mem`, contradicting independence via the corresponding unit coefficient vector. For the empty family the span and directness requirements hold. The last field `stable` still requires, for each \(T\), a **single** modulus \(n\) whose projection detects zero throughout the ball at \(T\). Joint separation by all projections does not establish that. This witness rules out vacuity of the hypotheses in the stated infrastructure. It does not independently prove Lang, produce a positive-kernel example or deduce `HasShtukas` from the bare existential `RepresentationHasShtuka`. This section is a paper verification against Lean definitions.

## 7. Duality, categorical structure and effectivity

**Keep the types of the duals visible.** Expectation 8.1 (pp. 56–58) removes both the archimedean boundary and the tautological leg. On that open \(U\), compatibly with base change in \(T\), the proposed identity is
\[
 R\underline{\mathrm{Hom}}(R\Gamma_c E,\mathbb G_m)
 \simeq R\Gamma(E^\vee\otimes L)[1].
\]
Equivalently the right adjoint of compactly supported sections takes \(\mathbb G_m\) to \(L[1]\). Theorem 8.2 is a specific fully faithful \(R\Gamma\) for coherent objects on the \(p\)-adic Fargues–Fontaine curve **as sheaves on the perfectoid site**, with dual into \(\mathbb Q_p\). Theorem 8.3 gives a Fourier equivalence with the specified coefficients and kernel. The local Weil calculation identifies a Tate twist in the coefficient direction. Corollary 8.4 also contains a Breuil–Kisin twist and a shift. Expectation 9.1 at the real fiber has **no displayed extra** \([1]\). Here the local Cartier dual of \(\mathbb R\) is \(\mathbb R[-1]\), consistent with \(L=\mathcal O(-1)\) pulling back to \(\mathcal O(-2)\). The motivation for the conic on p. 60 is explicitly heuristic.

C28680–28682, under `AtPrimes`, sets \(\phi=W.\mathrm{fibre}(I,\omega,s)\), \(Y=Z\circ s\). In addition to a unit at zero cost and multiplication adding costs it requires
\[
 \phi.\mathrm{Vec}(Y,x,a)
 \ \Longleftrightarrow\
 \phi.\mathrm{Bdd}(Y,\beta,\,i\mapsto[z\mapsto\mathrm{tr}(z x_i)],a).
\]
C28144–28150 defines the left side by boundedness in the opposite direction out of \(\beta\). The right side quantifies over residue depths \(t,t'\le n\) constrained by a size bound of \(-a\) on \(L^t/L^{t'}\), with \(L=\mathrm{Adic.L}\,R\). This is an equality of filtration tests under the trace map. It does not quantify over all dual functionals, prove trace-surjectivity onto them, or define a category of complexes. For example, retaining only a degree-zero evaluation would make \(\mathbb R[-1]\) indistinguishable in degree zero from the zero complex. No comparison preserving the displayed duality can discard that shift and still recover the dual of the real unit.

**What categories retain.** Lecture V, pp. 43–49, embeds representations from the trivial stratum by \(j_!\), uses the strata indexed by \(B(G)\) with inner forms of Levi subgroups, and compares the spectral side with local Weil parameters modulo conjugation. Even for \(GL_1\) there are degree-indexed copies of the representation category. For \(GL_2\) the generic irreducible and reducible examples have different centralizers and yield different indexing sets. The notes describe local results for these examples. The general design \(D(\mathrm{Bun}_G)\simeq\mathrm{IndCoh}_{\mathrm{Nilp}}(\mathrm{LocSys}_{\check G})\) depends on site and coefficients. At the real place pp. 62–64 discuss Betti sheaves, derived local systems on \(\mathbb{RP}^2\), the spectral action, conjectural extension to an equivalence and Whittaker normalization. Page 50 proposes extra Hodge data near the tautological leg for rational coefficients. None of this follows from knowing the dimensions of joint eigenspaces or a multiplicative rank law. S1 gives no such sheaf category, spectral action, kernels or gluing data in its stated fields.

**What S1 can express immediately.** C27745–27771 defines growth relative to a diverging \(U_i\), a modulus of order \(O(U_i)\), and a filter excluding sets of places of asymptotically zero measure. C28656–28682 uses those to test good Frobenius lifts, compare scales after subexponential changes, bound conjugation in both directions between scales \(s_i\) and \(p_i^{j_i}s_i\), and impose a short-vector test and uniqueness up to `Same`. In additive coordinates that displacement is \(j_i\log p_i\). This gives a common numerical translation pattern with the period \(\log p\) of Lecture I and the norm rescaling of Lecture VI. The local circle even has a period, whereas a free additive orbit does not. The numerical pattern identifies no Frobenius objects.

These statements allow asymptotic comparison before constructing a global analytic stack. They do not by themselves give rates or bounds on the first exceptional index. For any proposed finite cutoff one can change a sequence at a still later single index without changing its nonprincipal ultrafilter class. A function of that class alone cannot give a uniform pointwise cutoff over all representatives. This is an information-loss argument with a specified input. It says nothing against obtaining effective bounds from additional estimates. C28007–28008, for example, really is an integral inequality. It should not be discarded merely because another step is asymptotic.

## 8. Reproduction and verdict boundary

Run `./check_door6.sh` from this directory. The [driver](check_door6.sh) compiles [ScholzeBridgeKramers.lean](ScholzeBridgeKramers.lean) directly with the two installed toolchain binaries, treats warnings as errors, checks dependencies of the central declarations, and compares the three stdout streams from the [Python oracle](verify_door6_scholze_bridge.py). [VERIFICATION.txt](VERIFICATION.txt) records the compiler commits, dependencies, counts and fingerprints.

| Check | Observed result |
|---|---|
| Lean 4.36.0 and 4.37.1 | Both passed. The only import is `Init`. No new axioms, admissions, native decision shortcuts or warnings. The dependency audit shows at most `propext`, `Classical.choice` and `Quot.sound` from Lean. |
| Python `-I -B`, `-I -O -B`, `-I -B -W error` | 3/3 byte-identical. SHA-256 `c8cab54ff045be362afc89f7dd205ce66ed638dc632377dd32df5b74cc8c0d5e` |
| Hecke | 10,584 flow cases including a fixed value. The noncommutative test family contains 450 ordered noncommuting pairs. The formal character is the sum of the two adjacent upper-triangular entries of a unipotent matrix. It tests additivity, without evaluating real logarithms. |
| Bands | 805 legal moves, 672 rejected landings, 532 rejected crossings, 7,259 two-step paths. Tests compare old and transported labels at endpoints, between endpoints and outside the support. |
| Rational linear algebra | 81 vectors in \(\mathbb Q(i)^2\) with \(J(z,w)=(-\bar w,\bar z)\), and 6,561 ordered polarizations. The determinant of the pair is \(z\bar z+w\bar w\). |

The certificate covers the standalone operator theorems, the falsification of the nonadditive reading, exact finite tests, and the scoped source audit. The implication for completed zeta and the conditional Lang witness are mathematical source deductions. They were not compiled against the external project. No global equivalence, repository-wide negative search result or independent proof of the external targets is claimed.

# VERDICT: DOOR6_SCHOLZE_BRIDGE_AND_KRAMERS_CERTIFIED
