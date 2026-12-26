# Uniform Mordell count and the role of the field discriminant

A height bound involving the discriminant of a number field does not immediately give a count uniform in the field degree. Fields of a fixed degree can have arbitrarily large discriminant. The key step here is to **group points by the fields generated as their heights increase**. Each group then supplies its own bound on the discriminant of the field needed to count it.

This guide follows project 08 of the Alpöge–Anonymous–Claude source. It describes the proof structure and the inputs it uses, without a new Lean build or independent verification. Citations of the form `P.M20793 74–105` give inclusive **archive** line numbers (recoverable offline via `python3 scripts/edition.py --restore project-08 P.M20793`), while clickable `Edition/` links point to the corresponding **reading-edition** lines, which are offset by header comments and occasional line wraps.

## The bound as stated

Let $F$ be a number field of degree $d$ and $C/F$ a smooth proper geometrically integral curve of genus $g\ge2$. The genus is the dimension of the space of everywhere regular differentials. A rational point is a section of the structure map to $\operatorname{Spec}F$ ([`SmoothCurve`](../Edition/Statements/UniformMordellCount.lean#L27-L42) at `Statements.UniformMordellCount 27–42` and [`forms`, `genus`, `Point`](../Edition/Statements/UniformMordellCount.lean#L54-L58) at `Statements.UniformMordellCount 54–58`).

Write $A(m,n)$ for Lean's `ack m n` and $f^{[r]}$ for $r$-fold iteration. Define

$$
G_0(b)=A(4b+21,b+5),\qquad
J(f)(b)=f^{[f^{[99]}(b)]}(b),\qquad
G_i=J^{[i]}(G_0).
$$

Then the theorem asserts

$$
\# C(F)\le G_{16}(g+d).
$$

The inner 99 iterations determine **how many times** to iterate $f$ starting again at $b$. The outer 16 iterations act on functions. For genus two over $\mathbb Q$, the input is $3$ and the starting value is $G_0(3)=A(33,8)$. The final bound uses $G_{16}(3)$. These are upper bounds, with no claim of asymptotic optimality. Finiteness is part of the conclusion because `ENat.card` allows infinity ([`jump` and `degreeBound`](../Edition/Statements/UniformMordellCount.lean#L12-L19) at `Statements.UniformMordellCount 12–19`, [`UniformPoints`](../Edition/Statements/UniformMordellCount.lean#L62-L63) at `Statements.UniformMordellCount 62–63`, and [`Statement`](../Edition/Statements/UniformMordellCount.lean#L70-L71) at `Statements.UniformMordellCount 70–71`).

The [reading edition](../EntryPoints/project-08/UniformMordellCount.lean#L31-L43) uses the [definition comparison](../Edition/Statements/UniformMordellCountDefinitions.lean#L25-L38) (`Statements.UniformMordellCountDefinitions 20–33`) to transport the point count. In [`importedUniformMordellCount` and `importedUniformModelTheorem`](../Edition/P/Curves/I/ImportedPointAndModelBounds.lean#L30-L32) (`P.M25770 7–9`) the count and a separate many-points model theorem (triggered when strictly more than $A(18,g+5)$ rational points exist; [`manyPointsModelConstant`](../Edition/P/Arithmetic/E/ExplicitUniformCurveAndPointBounds.lean#L47), `w451595`, `P.M33361 8`) are adjacent. The model theorem belongs to [Uniform Mordell Count Sharp](UniformMordellCountSharp.md).

## Pass to a function field

Put $K=F(C)$. The function-field formulation counts valuation rings $O\subset K$ containing $F$ for which every residue is represented by an element of $F$. It computes the genus using differentials regular in all valuation rings containing $F$ ([`IsCurveFunctionField`, `regularDifferentials`, `genus2`, `points2`](../Edition/P/Consequences/C/CurvePointCountingCorollaries.lean#L19-L29), `P.M52362 13–23`). The equivalence with points and agreement of the two spaces of forms are packaged in [`CurveFunctionFieldComparison`](../Edition/P/Curves/C/CurveFunctionFieldDictionary.lean#L32-L34) (`w731238`, `P.M78056 26–28`). They give equality of genera and cardinalities in [`genus_and_point_count_of_field_comparison`](../Edition/P/Curves/C/CurveBoundsViaFunctionFields.lean#L35-L38) (`P.M46015 11–14`), which [`imported_uniform_points_of_count`](../Edition/P/Curves/C/CurveBoundsViaFunctionFields.lean#L40-L43) (`P.M46015 16–19`) uses to transport the point bound.

The proof uses a model $P(T,Y)$ with $K=F(t,y)$, $t$ transcendental, $P(t,y)=0$ and $0<\deg_Y P=[K:F(t)]$. Both the $Y$-degree and every coefficient's $T$-degree are at most $n=12g^3$. Write $h_1(z)=\mathrm{logHeight}_1(z)$ for the unnormalized logarithmic height, $h(z)=h_1(z)/d$ over $F$ (`ht`, with the corresponding degree normalization over subfields), and $h_P$ for the **sum** of the normalized logarithmic heights of the nonzero scalar coefficients of $P$ ([`importedIsModel`, `DegreeLe2`, `height2`](../Edition/P/Consequences/C/CurvePointCountingCorollaries.lean#L33-L44) at `P.M52362 27–38`, and [`modelDegreeBound`](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L74) at `P.M25834 65`).

Why does genus at least two help? Two independent regular differentials written as $s_1\,dt_0,s_2\,dt_0$ yield the parameter $s_2/s_1$. If it were algebraic over $F$ it would belong to $F$ by the constant-field condition, contradicting independence. See [`transcendental_div_of_linear_independent` and `exists_transcendental_regular_pair`](../Edition/P/Consequences/D/DifferentialModelBoundedness.lean#L20-L55) (`P.M52603 14–49`, reaching transcendence of $s_2/s_1$ by line 37) and the model construction [`bounded_model_of_differential_model`](../Edition/P/Consequences/D/DifferentialModelBoundedness.lean#L60-L68) (`P.M52603 54–62`), used inside `quantitative_bounds_of_pipeline` at [`P.M84528 247`](../Edition/P/Consequences/Q/QuantitativeBoundsAssemblyPart2.lean#L253). Among models of these degrees, [`exists_near_minimal_height_model`](../Edition/P/Consequences/F/FixedDegreePointBoundReduction.lean#L70-L82) (`w404403`, `P.M94224 65–77`) chooses one with height within one of the infimum. This will allow comparison with a second model.

For a rational place $O$ write $t_O,y_O$ for the values of the generators. The source assigns value **zero at a pole** ([`residueValue`](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L24), `v080867`, `P.M25834 17`). This matters when counting fibers. The evaluation specification [`PlaceResidueProperties`](../Edition/P/Consequences/C/CurvesProofDependencyStatements.lean#L16-L20) (`w189488`, `P.M09629 10–14`) bounds the number of places with any prescribed value of $t_O$ by $2[K:F(t)]\le2n$ whenever $t$ is transcendental and $K/F(t)$ is finite-dimensional.

## The arithmetic input

The growth predicates in `P.M51105` ([`Good`, `jump2`, `Lift`, `IteratedLift`](../Edition/P/Vojta/E/EffectiveGrowthAndPolynomialPredicates.lean#L15-L21), `w767388`, `w126701`, `Lift`, `v383889`, `P.M51105 9–15`) say that $G:\mathbb N\to\mathbb N$ is `Good` when $G$ is monotone and $(b+2)^{b+2}\le G(b)$ for all $b$, that `Lift G G'` holds when $G$ is `Good` and $G^{[99]}(b)\le G'(b)$ for all $b$, and that `IteratedLift i G G'` holds when $G$ is `Good` and $J^{[i]}(G)(b)\le G'(b)$ for all $b$.

The proof of the counting step [`explicit_curve_point_bound_reduction`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L464-L505) (`w107846`, `P.M20793 458–499`, proving [`ExplicitCurvePointBoundReduction`](../Edition/P/Consequences/C/CurvesProofDependencyStatements.lean#L70-L71), `w244104`, `P.M09629 64–65`) takes several inputs and `Lift G G'`. Denote the common bounding function of those inputs by $G$, and write $L_E=\log|\operatorname{disc}E|$. Two central estimates are formulated at [`P.M25834 164–176`](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L179-L191). In the counting application the error parameter is

$$
m=\max\{0,L_E/(r+1)+G(r)\}
$$

for a sufficiently large integer $r\ge[E:\mathbb Q]$. The source uses [`DenseRelativeHeightBound`](../Edition/P/Consequences/D/DenseRelativeHeightReductions.lean#L38-L44) (`w302460`, `P.M19707 32–38`) with its second choice of error, [`BoundedDegreeDenseHeightBound`](../Edition/P/Consequences/D/DenseRelativeHeightReductions.lean#L48) (`w607234`, `P.M19707 42`). Given a curve function field $K/E$ of genus at least $2$ and a model $(P,t,y)$ of degree at most $n$:

* **Large values** ([`LargeHeightPointCountBound`](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L179-L183), `w483801`, `P.M25834 164–168`). With $a=G(n)$, $r\ge G(n)$ and $r\ge[E:\mathbb Q]$, at most $G(n+G(r))$ places satisfy the strict inequality $h(t_O)+h(y_O)>a(1+h_P+m)$. In its proof (`assemble_large_height_point_count`), [`P.M50494 49–55`](../Edition/P/Consequences/L/LargeHeightPointCountAssembly.lean#L54-L60) uses a ratio of independent functions with nonzero derivative.
* **A second model** ([`SmallModelAndPointExistence`](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L185-L191), `w011086`, `P.M25834 170–176`). Suppose $H\ge h_P$, a set $T$ of places satisfies $h(t_O)\le H$ throughout, $q\in\mathbb N$, $r\ge G(n+q)$, $r\ge[E:\mathbb Q]$, and $\#T>G(n+q+G(r))$ strictly. For any real $E_1\ge H/(q+1)+a m+G(n+q)$, there is a model $(P',t',y')$ of degree at most $12(\operatorname{genus}K)^3$ (matching $n$ when $n=12g^3$) with $h_{P'}\le E_1$, together with a place $O\in T$ satisfying $h(t_O)+h(y_O)\le a h_P+E_1$. The proof (`model_bounds_from_point_selection`) returns both witnesses together at [`P.M51829 451–475`](../Edition/P/Consequences/P/PointSelectionAndModelHeightReduction.lean#L456-L480).

The estimates rest on a determinant inequality for points satisfying bounded integer polynomial relations. The tangent vectors are normalized to the identity on the free coordinates, and a selected minor is $\det(v_s(I_j)/x_{I_j})_{s,j}$ ([`IsRegularPointWithTangentBasis` and `HasDenseRange`](../Edition/P/Consequences/D/DenseRelativeHeightReductions.lean#L20-L27) at `P.M19707 14–21`, and [`tangentLogMinor`](../Edition/P/Vojta/A/ArithmeticHeightConjectureForms.lean#L23-L24) at `P.M82343 17–18`). Starting from [`DegreeBoundStatement`](../Edition/P/Vojta/T/ThreeExceptionalHeightInequalities.lean#L16-L23) (`w291154`, `P.M54094 10–17`), the proof needs an estimate on a fiber with parameters held fixed. Under `IteratedLift 1 G G'`, it selects $3(r+1)$ samples at complexity $r$, avoids an exceptional integer polynomial relation, and applies the determinant estimate once to the combined tuple (`P.M73923 162–212`), yielding error $L_E/(r+1)+G'(r)$ when $[E:\mathbb Q]\le r$ (`P.M73923 236–251`). This small coefficient on $L_E$ is essential below.

### Fixed-parameter sampling and the factor $3(r+1)$

In `P.M73923`, write $r$ for the complexity parameter (named `g` in the file) and $F$ for the number field (later instantiated to $E$). Recall that [`Bounded2`](../Edition/P/Vojta/E/EffectiveGrowthAndPolynomialPredicates.lean#L25-L26) (`v992012`, `P.M51105 19–20`) requires an integer polynomial to have total degree at most $e$ and $\ell^1$-norm of coefficients at most $2^e$, and [`Exceptional2`](../Edition/P/Vojta/E/EffectiveGrowthAndPolynomialPredicates.lean#L31-L32) (`w536890`, `P.M51105 25–26`) asserts that some nonzero such polynomial vanishes at the tuple.

1. **Separating free parameters.** Define [`gridScale`](../Edition/P/Consequences/R/RegularSystemsAndDenseHeightBounds.lean#L46-L48) (`w996517`, `P.M73923 40–42`) recursively by
   $$
   s_0=r+3(r+1)r,\qquad s_{k+1}=2^{G(s_k)}\,G(s_k).
   $$
   Because $b<G(b)$ for every $b$ (`Good G`), $s_k$ is monotone in $k$ ([`grid_scale_monotone`](../Edition/P/Consequences/R/RegularSystemsAndDenseHeightBounds.lean#L50-L53), `w231428`, `P.M73923 44–47`). Given a parameter tuple $z:Z\to F$ with $\#Z\le r$ and $\operatorname{char}F=0$, [`exists_gridBoundary`](../Edition/P/Consequences/R/RegularSystemsAndDenseHeightBounds.lean#L112-L136) (`w445927`, `P.M73923 106–130`) starts at $(k,U,H)=(0,Z,0)$ and inducts on $\#U$, maintaining $k+\#U\le r$, `Bounded2` at scale $s_k$ for every $H_j$, and regularity [`IsRegularSystemAt`](../Edition/P/Vojta/E/EffectiveGrowthAndPolynomialPredicates.lean#L40-L43) (`w991101`, `P.M51105 34–37`). Whenever $z|_U$ is `Exceptional2` at scale $G(s_k)$, it weakens the bound on each $H_j$ from $s_k$ to $G(s_k)$ (via $s_k<G(s_k)$) and applies the hypothesis [`RegularSystemStep`](../Edition/P/Consequences/D/DenseRelativeHeightReductions.lean#L50-L52) (`w890905`, `P.M19707 44–46`) to eliminate some $j\in U$ at scale $2^{G(s_k)}G(s_k)=s_{k+1}$ (contradicting $\#U=0$ at the base case). It terminates with $k\le r$, a subset $U\subseteq Z$, and $s_k$-bounded relations $H$ such that $z|_U$ is not `Exceptional2` at scale $G(s_k)$. Since $1\le G(s_k)$, each coordinate variable $X_j$ is $G(s_k)$-bounded, so $z_j\ne0$ for all $j\in U$ ([`coord_ne_zero_of_not_exceptional`](../Edition/P/Consequences/R/RegularSystemsAndDenseHeightBounds.lean#L30-L32), `w183514`, `P.M73923 24–26`, used at lines 154–155).

2. **Choosing $3(r+1)$ samples and forming the product system.** Assume that every $(x,v)\in T$ satisfies `IsRegularPointWithTangentBasis ρ z x v` (P.M19707 14–18). Thus $x$ satisfies the defining equations, the dependent Jacobian is invertible, and $v$ is the normalized tangent basis. In [`exists_dense_point_height_bound`](../Edition/P/Consequences/R/RegularSystemsAndDenseHeightBounds.lean#L138-L218) (`w139008`, `P.M73923 132–212`), put $e=G(s_k)$ and $m_0=\#U+3(r+1)\#\sigma\le r+3(r+1)r=s_0\le s_k$ (named `m` in `w353468`), using $\#(Z\oplus\sigma\oplus\nu)\le r$. Using `IteratedLift 1 G G'` and the recursion clause of `GrowthClosureProperties`, [`iterate_grid_scale_add_le_lift`](../Edition/P/Consequences/R/RegularSystemsAndDenseHeightBounds.lean#L58-L83) (`w930803`, `P.M73923 52–77`) shows $G^{[99]}(s_r+d')\le G'(r+d')$, and [`grid_polynomial_count_le_lift`](../Edition/P/Consequences/R/RegularSystemsAndDenseHeightBounds.lean#L92-L108) (`w353468`, `P.M73923 86–102`, using $k\le r$ and $m_0\le s_k$) gives $e(2^{e+1}+1)^{(e+1)^{m_0}}\le G'(r)$. The density hypothesis `HasDenseRange (G' r) T` (no nonzero polynomial over $F$ of total degree $\le G'(r)$ vanishes on all free projections of $T$) therefore lets [`NonexceptionalTupleSelection`](../Edition/P/Consequences/D/DenseRelativeHeightReductions.lean#L54-L58) (`w009798`, `P.M19707 48–52`) pick $3(r+1)$ pairs $(x_i,v_i)\in T$ whose joint free tuple with $z|_U$ is not `Exceptional2` at scale $e$ (`P.M73923 162–163`). Assuming $\rho_i$ is `Bounded2` at scale $r$ for every $i$ (weakened to $s_k$ via $r\le s_k$), [`RegularSystemProductConstruction`](../Edition/P/Consequences/D/DenseRelativeHeightReductions.lean#L60-L70) (`w343511`, `P.M19707 54–64`) builds an $s_k$-bounded system $R$ and tangent frame $V$ on the combined tuple $X$ of $\#Z+3(r+1)(\#\sigma+\#\nu)\le s_k$ coordinates, whose logarithmic minor factors as $\bigl(\prod_{j\in U} z_j^{-1}\bigr)\prod_i \det\bigl(v_{i,s}(I_i(t))/x_i(I_i(t))\bigr)$ (`P.M73923 164–170`). Applying the unparametrized estimate at complexity $s_k$ rules out the exceptional disjunct immediately (`P.M73923 171–172`).

3. **Averaging and absorbing the base-place penalty.** For any choice of charts $(a_i,b_i)$ with nonzero sample minors, [`combined_log_det_ne_zero`](../Edition/P/Consequences/R/RelativeDeterminantHeightAveraging.lean#L172-L177) (`w231406`, `P.M96036 166–171`) uses $z_j\ne0$ ($j\in U$) to keep the combined minor nonzero. [`sum_relative_det_le_chart_sum`](../Edition/P/Consequences/R/RelativeDeterminantHeightAveraging.lean#L200-L251) (`w214326`, `P.M96036 194–245`) cancels $c=\prod_{j\in U} z_j\ne0$ across places via the logarithmic product formula ([`sum_local_bounds_by_product_formula`](../Edition/P/Consequences/R/RelativeDeterminantHeightAveraging.lean#L145-L165), `w640098`, `P.M96036 139–159`), bounds each finite-place penalty by the sum of the sample penalties and a base penalty when some nonzero $z_j$ is not a $w$-unit ([`combined_chart_penalty_le`](../Edition/P/Consequences/R/RelativeDeterminantHeightAveraging.lean#L179-L198), `w656669`, `P.M96036 173–192`), and bounds the base-penalty sum by $2\sum_{j\in Z} h_1(z_j)$ via $\log^+|z_j|_w+\log^+|z_j|_w^{-1}$ ([`sum_base_penalty_le_twice_height`](../Edition/P/Consequences/R/RelativeDeterminantHeightAveraging.lean#L128-L143), `w371147`, `P.M96036 122–137`). Because $r\le s_k$ and $h_1\ge0$, we have $\frac{1}{s_k+1}\le1$ on $\sum_j h_1(z_j)$ and $\frac{1}{s_k+1}\le\frac{1}{r+1}$ on $\sum_{i,l} h_1(x_{i,l})$. Write $S_{\mathrm{rel}}(z,x_i,v_i)$ for the place sum in [`CorrectedPlaceLogSumBound`](../Edition/P/Consequences/D/DenseRelativeHeightReductions.lean#L30-L35) (`w092658`, `P.M19707 24–29`) evaluated at $(a_i,b_i)$. Adding the extra $2\sum_j h_1(z_j)$ to the split coordinate height sum yields coefficient $3=(3(r+1))\cdot\frac{1}{r+1}$ on $\sum_j h_1(z_j)$ (`P.M73923 182–212`):
   $$
   \sum_i S_{\mathrm{rel}}(z,x_i,v_i)
   \le 3\sum_{j\in Z} h_1(z_j)+\frac{1}{r+1}\sum_i\sum_l h_1(x_{i,l})+K(s_k)
   \le \sum_i\Bigl(\frac{1}{r+1}\Bigl(\sum_{j\in Z} h_1(z_j)+\sum_l h_1(x_{i,l})\Bigr)+\mathrm{err}\Bigr)
   $$
   whenever $K(s_k)\le 3(r+1)\,\mathrm{err}$. Since $3(r+1)>0$, [`exists_relative_bound_of_sum_le`](../Edition/P/Consequences/R/RelativeDeterminantHeightAveraging.lean#L255-L274) (`w554708`, `P.M96036 249–268`) extracts one sample $(x_i,v_i)\in T$ satisfying the individual bound for all valid charts (otherwise picking a violating chart for each $i$ contradicts the summed inequality; `P.M73923 173–175`).

4. **The two error branches.** [`derive_dense_height_bound`](../Edition/P/Consequences/R/RegularSystemsAndDenseHeightBounds.lean#L223-L257) (`w623995`, `P.M73923 217–251`) first records $L_F=\log|\operatorname{disc}F|\ge0$ from $|\operatorname{disc}F|\ge1$ (`P.M73923 219–220`) and calls `w139008` twice, using [`growth_grid_scale_add_le_lift`](../Edition/P/Consequences/R/RegularSystemsAndDenseHeightBounds.lean#L85-L90) (`w409941`, `P.M73923 79–84`), which gives $G(s_k+d')\le G'(r+d')$ for $k\le r$. The unrestricted-degree branch takes $K(n')=G(n'+[F:\mathbb Q])(1+L_F)$ and $\mathrm{err}=G'(r+[F:\mathbb Q])(1+L_F)$ (`P.M73923 223–235`). The bounded-degree branch assumes $[F:\mathbb Q]\le r$ (so $[F:\mathbb Q]\le r\le s_k$ supplies the degree hypothesis of `DegreeBoundStatement G G`), sets $K(n')=L_F+G(n')$ and $\mathrm{err}=L_F/(r+1)+G'(r)$, and verifies $L_F+G(s_k)\le 3L_F+3(r+1)G'(r)=3(r+1)\,\mathrm{err}$ (`P.M73923 236–251`). Notice that all four prerequisite predicates of `w623995` are proved lemmas discharged in [`height_bound_implications_of_lift`](../Edition/P/Consequences/H/HeightBoundLiftImplicationsPart2.lean#L18-L20) (`w837130`, `P.M02883 13–15`).

### Building the second model and companion place

[`model_bounds_from_point_selection`](../Edition/P/Consequences/P/PointSelectionAndModelHeightReduction.lean#L348-L480) (`w580193`, `P.M51829 343–475`) proves [`SmallHeightPlaceAssembly`](../Edition/P/Consequences/C/CurvesProofDependencyStatements.lean#L64-L65) (`w686045`, `P.M09629 58–59`), turning three $G$-independent inputs (`PlaceResidueProperties`, `DifferentialBasisProperties`, `IndependentCurveCopiesExistence`), `Lift G G'`, and five $G$-level inputs into `SmallModelAndPointExistence G'`. To keep $g_K=\operatorname{genus}(K)\ge2$ distinct from the input parameters, write $n,q,r$ for the parameters named `g, k, g'` in `P.M51829`, $r_0$ for its local index count `r`, $q_0$ for its base tuple `q`, and $a_2$ for its local constant `a` (and $c_7,c_5$ for `scaleFactor28` / `w114470` and `constBound4` / `w319233`). Assume `DenseRelativeHeightBound N Q err`, `IsCurveFunctionField F K`, $2\le g_K$, `importedIsModel P t y`, `DegreeLe2 P n`, $h_P\le H$ (with $0\le h_P$ proved by `height_nonneg8 P` at `P.M51829 350`, giving $0\le H$), $h(t_O)\le H$ for all $O\in T$, $G'(n+q)\le r$, $Q(r,[F:\mathbb Q])$, the strict bound $G'(n+q+N(r))<\#T$, and $H/(q+1)+G'(n)m+G'(n+q)\le E$, where $m=\max\{0,\mathrm{err}(r,[F:\mathbb Q],L_F)\}\ge0$.

* **Smooth basis and good places** (`P.M51829 349–404`). Set $b=G(n)$, $r_0=b+2(12b^3)^2+2$, $g_2=2b+2(12b^3)^2+3=b+r_0+1$, $a_2=G(g_2)\ge1$, $\gamma=G(b)$, and $\beta=(8g_2^3+8)a_2$. [`SizedBasisExistence`](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L85-L88) (`w409717`, `P.M25834 76–79`) replaces $(P,t,y)$ by an integral-basis package $\mathcal B$ and a smooth model $(P_1,y_1)$ in $(\mathcal B.t,y_1)$ of degree bound $b$ and height bound $H_1=b(1+h_P)$, with degree-compatible expressions for the original generators $t,y$. Combining the hypothesis $2\le g_K$, $g_K\le\#\mathcal B.\mathrm{Index2}$ (from `DifferentialBasisProperties`), and $\#\mathcal B.\mathrm{Index2}\le b$ (from `BoundedSmoothModel.card_le`) gives $2\le g_K\le\#\mathcal B.\mathrm{Index2}\le b$ (`P.M51829 352, 366`), yielding two distinct indices $a_0\ne a_1$ in $\mathcal B.\mathrm{Index2}$ (`P.M51829 403–404`). After widening the smooth-model degree bound from $b$ to $g_2$, [`exists_small_error_set_chain_condition`](../Edition/P/Consequences/G/GoodReductionPointsForCurves.lean#L286-L291) (`w032775`, `P.M68273 280–285`, using transcendence of $t$ and $a_2\ge1$) returns an exceptional set $E_{\mathrm{err}}$ of size at most $\beta$, outside which [`ShiftChainCondition`](../Edition/P/Consequences/G/GoodReductionPointsForCurves.lean#L274-L284) (`w733139`, `P.M68273 268–278`) holds. Writing $u=1+H\ge1$ and using $H_1\le bu$, [`isBasis_of_shift_chain`](../Edition/P/Consequences/P/PointSelectionAndModelHeightReduction.lean#L131-L156) (`w013651`, `P.M51829 126–151`) chains the coordinate bounds on $T\setminus E_{\mathrm{err}}$ to obtain `IsGoodPoint` at height
  $$
  H_2=C_2\,u,\qquad C_2=a_2\bigl(1+b+a_2(b+2)+a_2(1+b+a_2(b+2))\bigr).
  $$
  Removing $E_{\mathrm{err}}$ still leaves strictly more than $2g_2 G((g_2+2)^2)$ places, so [`exists_admissible_point_family`](../Edition/P/Consequences/G/GoodReductionPointsForCurves.lean#L438-L444) (`w343905`, `P.M68273 432–438`) picks an admissible tuple $q_0:\mathcal B.\mathrm{Index2}\to T\setminus E_{\mathrm{err}}$ (`P.M51829 399–402`).

* **Joint selection on $M$** (`P.M51829 359–364, 405–453`). Set $M=\mathrm{Option}(\mathcal B.\mathrm{Index2}\oplus\mathrm{Fin}\,r_0)$, embedding $j:\mathcal B.\mathrm{Index2}\hookrightarrow M$ via `some ∘ inl` and designating `none` as the distinguished slot outside $\operatorname{range}j$. Define
  $$
  c_7=2a_2(1+a_2),\quad c_6=\gamma a_2+c_7 a_2,\quad k_2=2(q+1)c_6 C_2,\quad K_2=G(g_2+k_2),\quad g_b=g_2+K_2,
  $$
  and $c_5=G(g_b)(1+K_2+K_2 C_2+2g_2 C_2)$. Since $\#M=\#\mathcal B.\mathrm{Index2}+r_0+1\le g_2$ and $H_1\le H_2$, [`AuxiliaryRatioHeightBounds`](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L144-L164) (`w486920`, `P.M25834 131–149`) produces auxiliary functions on independent curve copies indexed by $\mathcal B.\mathrm{Index2}\oplus M$ and a second exceptional set $B$ with $\#B\le a_2$. Discarding both $E_{\mathrm{err}}$ and $B$ leaves strictly more than $G(g_b+N(r))$ places (`P.M51829 418–421`, using [`lt_encard_diff_of_encard_le`](../Edition/P/Consequences/P/PointSelectionAndModelHeightReduction.lean#L29-L40), `w135283`, `P.M51829 24–35`). With $G(g_b)\le r$ and $Q(r,[F:\mathbb Q])$, [`PointSelectionWithErrorBound`](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L129-L142) (`w267643`, `P.M25834 116–129`) selects $x:M\to(T\setminus E_{\mathrm{err}})\setminus B$ and a compatible specialization $z$ achieving the smallness estimate at parameter
  $$
  \eta=\frac{G(g_b)\bigl(1+K_2(1+H_2)+\Sigma_x\bigr)}{r+1}+m,\qquad
  \Sigma_x=\sum_{i\in M}\bigl(h(\mathcal B.t_{x_i})+h(y_{1,x_i})\bigr)
  $$
  (`P.M51829 426–439`). Because $g_K+2(12g_K^3)^2+2\le r_0\le\#M$, feeding the resulting ratio bounds into [`BoundedModelFromRatios`](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L166-L177) (`w054113`, `P.M25834 151–162`) produces a model $(P',t',y')$ of degree at most $12g_K^3$ with $h_{P'}\le G(g_K)\bigl(1+a_2(\eta+H_2/(k_2+1))+K_2\bigr)$ (`P.M51829 445–453`). At the same time, $x_{\mathrm{none}}\in T$ satisfies $\tau:=h(\mathcal B.t_{x_{\mathrm{none}}})\le a_2(1+H_1+\eta+H_2/(k_2+1))+K_2$, $w:=h(y_{1,x_{\mathrm{none}}})\le a_2(1+H_1+\tau)$, and both $h(t_{x_{\mathrm{none}}})$ and $h(y_{x_{\mathrm{none}}})$ are at most $a_2(1+H_1+\tau+w)$ (`P.M51829 441, 462`).

* **Splitting $u/(q+1)$ in half** (`P.M51829 155–341, 454–475`). Since every $x_i$ is good of bound $H_2$ and $\#M\le g_2$, we have $0\le\Sigma_x\le 2g_2 H_2$ (`P.M51829 435, 454–461`). In [`model_and_coordinate_height_bounds`](../Edition/P/Consequences/P/PointSelectionAndModelHeightReduction.lean#L264-L346) (`w334025`, `P.M51829 259–341`), this yields $\eta\le c_5 u/(r+1)+m$. Using $k_2=2(q+1)c_6 C_2<k_2+1$ and $2(q+1)c_6 c_5\le r<r+1$ (with $u,c_6\ge0$ and $q,r\ge0$), each of the two $u$-terms gets at most half of $u/(q+1)$ (`P.M51829 294–303`):
  $$
  c_6\,\frac{H_2}{k_2+1}\le\frac{u}{2(q+1)},\qquad
  c_6\,\frac{c_5 u}{r+1}\le\frac{u}{2(q+1)}.
  $$
  Adding them, applying $\frac{1+H}{q+1}\le\frac{H}{q+1}+1$ (as $q\ge0$), and scaling $\eta$ and $c_6\le G'(n)$ (using $c_6,m\ge0$) gives the shared inequality (`P.M51829 304–308, 312–316`)
  $$
  c_6\Bigl(\eta+\frac{H_2}{k_2+1}\Bigr)\le\frac{H}{q+1}+1+G'(n)m.
  $$
  Because $c_6=\gamma a_2+c_7 a_2$ dominates both $\gamma a_2$ and $c_7 a_2$, the proof closes both conclusions at once (`P.M51829 317–341`): monotonicity $G(g_K)\le G(b)=\gamma$ gives $h_{P'}\le \gamma(1+K_2)+\gamma a_2(\eta+H_2/(k_2+1))\le E$, while $h(t_{x_{\mathrm{none}}})+h(y_{x_{\mathrm{none}}})\le c_7(1+H_1+\tau)$ expands (via $H_1=b(1+h_P)$) to
  $$
  c_7(1+a_2+K_2)+c_7(1+a_2)b+c_7(1+a_2)b\,h_P+c_7 a_2\Bigl(\eta+\frac{H_2}{k_2+1}\Bigr)\le G'(n)h_P+E.
  $$
  All seven natural-number comparisons feeding this step — $c_6\le G'(n)$, $c_7(1+a_2)b\le G'(n)$, $2(q+1)c_6 c_5\le r$, $1+\gamma(1+K_2)\le G'(n+q)$, $1+c_7(1+a_2+K_2)+c_7(1+a_2)b\le G'(n+q)$, $G(g_b)\le r$, and $\beta+a_2+2g_2 G((g_2+2)^2)+G(g_b+N(r))\le G'(n+q+N(r))$ — are proved under `Lift G G'` and $G'(n+q)\le r$ in [`model_parameters_le_lift`](../Edition/P/Consequences/P/PointSelectionAndModelHeightReduction.lean#L160-L262) (`w420244`, `P.M51829 155–257`), which bounds $c_5\le G^{[40]}(n+q)$ and absorbs the entire chain into $G^{[99]}$.

## Count values in order of increasing height

First fix an arbitrary finite set $S$ of rational places. Put $s(O)=h(t_O)+h(y_O)\ge0$ and let

$$
E_O=\mathbb Q\bigl(Z\cup\{\,t_{O'},y_{O'} : O'\in S,\ s(O')\le s(O)\,\}\bigr),
$$

where $Z$ is the set of **nonzero** scalar coefficients of the near-minimal model $P_0$ (written `G₀` in `P.M20793`, distinct from $G_0(b)$ above; zero coefficients already lie in $E_O$, and restricting to $Z$ lets the proof apply [`ht_coeff_coeff_le_height2`](../Edition/P/Consequences/F/FixedDegreePointBoundReduction.lean#L23-L24) at `P.M94224 18–19`). The fields are nested: $s(O)\le s(O')$ implies $E_O\le E_{O'}$, and $[E_O:\mathbb Q]\le d$. In [`finite_parameter_image_bound`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L313-L368) (`w578967`, `P.M20793 307–362`), the proof sums over $0\le k\le d$ (`Finset.range (d + 1)`), disposing of any empty degree group $R_k=\{O\in S\mid [E_O:\mathbb Q]=k\}$ trivially (`P.M20793 337–339`). When $R_k$ is nonempty, finiteness of $S$ yields a place $O_0\in R_k$ minimizing $s$, with minimum $\sigma=s(O_0)\ge0$. By totality of $\le$ on $\mathbb R$, any two fields in $R_k$ are comparable and of the same degree $k$, hence equal to $E:=E_{O_0}$ (`P.M20793 340–344`). Every generator of $E$ has height at most $h_{P_0}+\sigma$ (by nonnegativity of $h$ and $h_{P_0}$), and every place $O\in R_k$ satisfies $t_O,y_O\in E$ and $\sigma\le s(O)$ (`P.M20793 345–361`), even if its own height is much larger.

For example, if $F$ is quadratic and the model has rational coefficients, the fields start at $\mathbb Q$ if the lowest group has rational evaluations. As soon as a nonrational coordinate appears, all subsequent fields are $F$. The proof pays for the discriminant of $F$ using the height at this first transition.

In [`parameter_image_bound_over_adjoin`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L235-L311) (`w540039`, `P.M20793 229–305`), [`exists_preimage_exactWeight`](../Edition/P/Consequences/F/FixedDegreePointBoundReduction.lean#L55-L56) (`P.M94224 50–51`) descends $P_0$ to $P_E\in E[T][Y]$ (written `G₁` in `P.M20793`) across $\iota:E\hookrightarrow F$. Height invariance $h(\iota(x))=h(x)$ (from `NumberFieldHeightFacts`) preserves $h_{P_E}=h_{P_0}$ and injectivity preserves the degree bound $n$ (`P.M20793 246–251`). The descent specification [`NumberFieldDescentModel`](../Edition/P/Consequences/C/CurvesProofDependencyStatements.lean#L22-L30) (`w807783`, `P.M09629 16–24`) returns a descended function field $K_0/E$ with model $(P_E,t_0,y_0)$ of the same genus $g\ge2$ and an exceptional set $B$ of at most $G(n)$ places of $K/F$. Lifting any $E$-model of $K_0$ of degree $\le n$ back to $K$ preserves degree and height, so near-minimality $h_{P_E}\le h_P+1$ transfers to $K_0/E$ (`P.M20793 262–267`). Apart from $B$, each coordinate pair $(t_O,y_O)$ in $R_k$ descends to a place $O'$ of $K_0/E$ with $\iota(t_{0,O'})=t_O$ and $\iota(y_{0,O'})=y_O$, hence $s_0(O'):=h(t_{0,O'})+h(y_{0,O'})=s(O)\ge\sigma$ (`P.M20793 287–295`). The discriminant bound in [`DiscriminantAndHeightCountBound`](../Edition/P/Consequences/U/UniformCurvePointCountSpecifications.lean#L30-L33) (`w171614`, `P.M78596 23–26`), applied to the preimage of the generating set in $E$ (which still generates $E$ by [`adjoin_preimage_coe_eq_top`](../Edition/P/Consequences/F/FixedDegreePointBoundReduction.lean#L64-L65), `P.M94224 59–60`), now gives

$$
L_E\le c_k(1+h+\sigma),\qquad c_k:=G(k),\quad h:=h_{P_E}.
$$

See [`P.M20793 244–267`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L250-L273). This explains why the proof takes the *smallest* height in each group.

### Eliminating the remaining height dependence

Write $a=G(n)$, $q=4(a+2)^2$ (named `k'` in `P.M20793`), $c=G(n+q)$ (named `gNK` / `w176945` in `w788641`, where `c` denotes $c_k=G(k)$, and then passed as `c` to `w807332`), $r=G(n+q+k)+4(a+2)a c_k$ (named `g'`), $e=G(r)$, $m=\max\{0,L_E/(r+1)+e\}\ge0$, and $\Lambda_0=a(1+h+m)$; the six helpers $(a,q,r,M,\Lambda_{\max},\mathrm{subfieldCountBound})$ — the last three introduced below — are defined at [`P.M20793 108–126`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L114-L132) (`w621397`, `w047499`, `w324695`, `w247143`, `w345416`, `w184559`). Because `Good G` gives $x\le G(x)$ and monotonicity, we have $n+q+k\le G(n+q+k)\le r$, so $k\le r$, $G(n)\le r$, and $c=G(n+q)\le r$ (`P.M20793 168–170, 268–271`). The $t$-image of $R_k$ is contained in the union of three sets. The first is the $t$-image of $B$, which contains at most $G(n)$ exceptional places. The other two are the images under $\iota$ of the $t_0$-values on the large descended places, where $s_0(O')>\Lambda_0$, and on $\mathrm{Small}=\{O'\mid \sigma\le s_0(O')\le\Lambda_0\}$. There are at most $G(n+e)$ large descended places by `LargeHeightPointCountBound`. This step only needs a descended place for each nonexceptional pair ([`P.M20793 272–305`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L278-L311)).

[`encard_bound_of_discriminant_estimate`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L151-L233) (`w788641`, `P.M20793 145–227`) bounds the $t_0$-image of $\mathrm{Small}$ by $G(n+q+e)+G(k+\Lambda_{\max})$ via two cases. If $\#\mathrm{Small}\le G(n+q+e)$, the image has at most the same cardinality (`P.M20793 226–227`). If strictly $\#\mathrm{Small}>G(n+q+e)$ (`P.M20793 178`), note $\Lambda_0\ge0$, set $H=\Lambda_0+h\ge h$ (so $h(t_{0,O'})\le s_0(O')\le\Lambda_0\le H$ on $\mathrm{Small}$ since $h(y_{0,O'})\ge0$), and apply `SmallModelAndPointExistence` with $E_1=H/(q+1)+am+c$ (`P.M20793 180–186`). It returns a model $P'$ of degree at most $12g^3=n$ with $p:=h_{P'}\le E_1$ and a place $O_1\in\mathrm{Small}$ with $s_0(O_1)\le ah+E_1$. Near-minimality and the lower endpoint $\sigma\le s_0(O_1)$ give

$$
h\le p+1\le E_1+1,\qquad \sigma\le a h+E_1.
$$

Put $\kappa=q+1$, $u=H/(q+1)$ (so $u\kappa=a(1+h+m)+h$), and $w=c_k(1+h+\sigma)/(r+1)$. Since $4(a+2)a c_k\le r<r+1$, [`scaled_ratio_mul_le`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L134-L138) (`w007659`, `P.M20793 128–132`) gives $4(a+2)aw\le 1+h+\sigma$, and since $L_E\le c_k(1+h+\sigma)$ with $c_k(1+h+\sigma)\ge0$ and $e\ge0$, [`max_zero_div_add_le`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L140-L142) (`w539735`, `P.M20793 134–136`) gives $m\le w+e$. Under $a,e,h,\sigma,m\ge0$, [`height_add_sigma_explicit_bound`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L80-L111) (`w807332`, `P.M20793 74–105`) keeps both terms proportional to $1+h+\sigma$ at most a quarter:

1. Because $4(a+2)\ge1$ and $1+h+\sigma\ge0$, we have $aw\le 1+h+\sigma$, so $H=a(1+h+m)+h\le (a+2)(1+h+\sigma)+ae$ (`P.M20793 81–83`).
2. Since $\kappa>0$ and $u\kappa\ge0$, we have $u\ge0$. Multiplying by $(a+2)>0$ and using $4(a+2)^2\le\kappa$, $a+2\le 4(a+2)^2$, and $ae\ge0$ yields $4(a+2)^2(a+2)u\le (a+2)^2(1+h+\sigma)+4(a+2)^2 ae$, so $(a+2)u\le\frac{1+h+\sigma}{4}+ae$ (`P.M20793 80, 84–98`).
3. Dividing $4(a+2)aw\le 1+h+\sigma$ by $4$ gives the second quarter, $(a+2)aw\le\frac{1+h+\sigma}{4}$ (`P.M20793 99`).
4. Multiplying $E_1=u+am+c$ by $a+2$ and substituting $m\le w+e$ gives $(a+2)E_1\le\frac{1+h+\sigma}{2}+ae+(a+2)(ae+c)$ (`P.M20793 100–102`).
5. Combining $(a+1)h\le (a+1)(E_1+1)$ (as $a+1\ge1$) with $\sigma\le ah+E_1$ gives $h+\sigma\le (a+2)E_1+a+1$, and clearing the half yields (`P.M20793 103–105`)

$$
h+\sigma\le 1+2\bigl(ae+(a+2)(ae+c)+a+1\bigr)=:M.
$$

The substitutions are in [`P.M20793 158–210`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L164-L216). Next, $r+1\ge1$ weakens $m\le w+e$ to $m\le c_k(1+h+\sigma)+e$, so [`coordinate_height_le_of_sum_bound`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L144-L149) (`w835408`, `P.M20793 138–143`) gives $\Lambda_0\le a(1+c_k)(1+M)+ae=:\Lambda_{\max}$ (`coordinateHeightBound`, `w345416`), a natural number depending only on $g,k,G$. Every $O'\in\mathrm{Small}$ has $h(t_{0,O'})\le\Lambda_{\max}$, so the second half of `DiscriminantAndHeightCountBound` (`P.M78596 26`) bounds the number of possible values of $t_{0,O'}$ in $E$ by $G(k+\Lambda_{\max})$ ([`P.M20793 211–225`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L217-L231)).

## Recover the point count and its growth rate

Adding the four pieces from `w540039` gives the per-degree bound `subfieldCountBound G g k` $=G(n)+G(n+e)+G(n+q+e)+G(k+\Lambda_{\max})$ (`P.M20793 124–126`), summed over $0\le k\le d$. Since any excess over $B$ distinct values would supply a finite subset of size $B+1$ in the image and hence a finite preimage witnessing the excess, the estimate passes from finite $S$ to all rational places ([`image_encard_le_of_finite_subsets`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L19-L31), `w368402`, `P.M20793 13–25`). Because $0<\deg_Y P_0=[K:F(t)]$, $K/F(t)$ is finite-dimensional, so multiplying by the fiber bound $2n$ bounds all places (`P.M20793 471–497`).

There are two layers of iteration bookkeeping before reaching $G_{16}(g+d)$.

**Collapsing `P.M20793` into one `Lift`.** From $(x+2)^2\le (x+2)^{x+2}\le G(x)$, constants $1,2,4$ lie below $G^{[1]}(b)$, and sums, products, and applications of $G$ each add at most one iterate (`P.M20793 27–72`). For $g,k\le b$, [`subfield_count_le_iterate_twenty_eight`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L370-L432) (`w873109`, `P.M20793 364–426`) tracks $n=12g^3\le 16g^3\le G^{[3]}(b)$, $a\le G^{[4]}(b)$, $q\le G^{[7]}(b)$, $r\le G^{[11]}(b)$, $e\le G^{[12]}(b)$, $M\le G^{[20]}(b)$, $\Lambda_{\max}\le G^{[23]}(b)$, $G(k+\Lambda_{\max})\le G^{[25]}(b)$, and `subfieldCountBound G g k` $\le G^{[28]}(b)$. Setting $b=g+d$, [`subfield_count_sum_mul_le_iterate`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L434-L460) (`w754256`, `P.M20793 428–454`, stated at lines 428–429) multiplies by $d+1\le G^{[2]}(b)$ (giving $\le G^{[29]}(b)$) and $2n\le G^{[4]}(b)$ to land at $G^{[30]}(g+d)\le G^{[99]}(g+d)$, applied at [`P.M20793 465–499`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L471-L505) and converted to $G'(g+d)$ via `Lift G G'`.

**Counting the sixteen jumps.** The published index $16$ is assembled as follows.

1. The starting determinant estimate uses $G_9$: [`heightThreshold5`](../Edition/P/Vojta/A/AckermannArithmeticHeightThreshold.lean#L12) (`w704379`, `P.M83104 7`) is $J^{[9]}(G_0)$, proved `Good` as [`base_bound_is_growth`](../Edition/P/Arithmetic/E/ExplicitAckermannIntegralBounds.lean#L105-L106) (`w599518`, `P.M51103 75–76`), and [`combined_bounds_at_height_threshold`](../Edition/P/Arithmetic/C/CombinedBoundsAtHeightThreshold.lean#L11-L12) (`w904223`, `P.M56113 6–7`) establishes [`CombinedArithmeticBounds`](../Edition/P/Vojta/A/ArithmeticBoundsGrowthAssembly.lean#L26) (`w236774`, `P.M12374 20`), whose first component is `DegreeBoundStatement` at $G_9$.
2. In `P.M33361`, [`sixteenJumpPointBound`](../Edition/P/Arithmetic/E/ExplicitUniformCurveAndPointBounds.lean#L49) (`w565234`, `P.M33361 10`) is $G_{16}=J^{[16]}(G_0)$. [`iterate_sixteen_eq_seven_of_nine`](../Edition/P/Arithmetic/E/ExplicitUniformCurveAndPointBounds.lean#L57-L59) (`w780474`, `P.M33361 18–20`) rewrites $J^{[16]}(G_0)=J^{[7]}(G_9)$ definitionally, giving [`uniform_bound_eq_jump_seven`](../Edition/P/Arithmetic/E/ExplicitUniformCurveAndPointBounds.lean#L68-L69) (`w438144`, `P.M33361 29–30`). [`computable_of_eq_jump_seven`](../Edition/P/Arithmetic/E/ExplicitUniformCurveAndPointBounds.lean#L61-L66) (`w749144`, `P.M33361 22–27`) preserves computability across `jump2^[7]`, and [`computable_uniform_bound`](../Edition/P/Arithmetic/E/ExplicitUniformCurveAndPointBounds.lean#L71-L72) (`w059699`, `P.M33361 32–33`) applies it to `uniform_bound_eq_jump_seven` and `height_bound_function_computable computable_amplify_growth` to establish `Computable sixteenJumpPointBound`.
3. The passage to fixed parameters takes one jump (`IteratedLift 1`), giving `BoundedDegreeDenseHeightBound` at $J^{[n]}(G_9)=G_{9+n}$ for any $n\ge1$ via `P.M02883 13–15`. The curve-counting pipeline [`QuantitativeIntegralAndThueBounds`](../Edition/P/Consequences/U/UniformCurvePointCountSpecifications.lean#L37-L39) (`w602133`, `P.M78596 30–31`) asks for `IteratedLift 5` (though its proof [`assemble_curve_reductions`](../Edition/P/Consequences/C/CurveBoundMonotonicityAndAssembly.lean#L215-L315), `w758736`, `P.M05735 210–310`, applied to an input function $G$, places `SmallModelAndPointExistence` and `LargeHeightPointCountBound` at $(J^{[2]}G)^{[99]}$, `UniformPointCountBound` at $(J^{[2]}G)^{[99^2]}\le J^{[3]}G$ via its `ExplicitCurvePointBoundReduction` parameter — instantiated to `w107846` in `quantitative_bounds_of_pipeline` at [`P.M84528 191`](../Edition/P/Consequences/Q/QuantitativeBoundsAssemblyPart2.lean#L197) — and `UniformAffineZeroCountBound` at $(J^{[2]}G)^{[99^3]}\le J^{[3]}G$, spending three of the five jumps; `P.M05735 253–259, 294–310`).
4. [`UniformCurveAndPointBounds`](../Edition/P/Arithmetic/E/ExplicitUniformCurveAndPointBounds.lean#L82-L88) (`w594805`, `P.M33361 43–49`) packages six conclusions under a single function $B$: `UniformPointCountBound B`, `UniformAffineZeroCountBound B`, a number-field Thue bound with $B$, and three geometric bounds evaluated at $B(0)$ (rational-distance structure, general position, and line-or-circle exceptions). [`uniform_bounds_of_jump_seven`](../Edition/P/Arithmetic/E/ExplicitUniformCurveAndPointBounds.lean#L90-L104) (`w948147`, `P.M33361 51–65`) defines a local helper `up i k n : k + i ≤ n → IteratedLift k (J^[i] G) (J^[n] G)` (writing $n=(k+i)+j$ and invoking monotonicity of jump iterates) and `first n : 1 ≤ n → BoundedDegreeDenseHeightBound (J^[n] G)`. Applied at $G=G_9$ (so $J^{[i]}G=G_{9+i}$), `c₆` calls [`quantitative_bounds_of_pipeline`](../Edition/P/Consequences/Q/QuantitativeBoundsAssemblyPart2.lean#L144) (`w671944`, `P.M84528 138`) with `up 1 5 6 le_rfl` and `first 1 le_rfl` to obtain the point-count and affine-zero bounds at $G_{15}$ (`P.M33361 60`). Setting `f₆ := first 6` (at $G_{15}$), the four companion bounds each spend one further jump via `up 6 1 7 le_rfl` (with the sixth passing `(up 6 (0 + 1) 7 le_rfl).lift`, a single `Lift` from $G_{15}$ to $G_{16}$) to reach $G_{16}=J^{[7]}(G_9)$ (`P.M33361 62–65`). To put all six fields on the same function, `hPointAndZeroCounts` (archive `w114470`, `P.M33361 61`) invokes the pipeline again with `up 1 5 7` ($5+1\le7$) so the first two fields also sit at $G_{16}$. Finally [`uniform_bounds_sixteen_jumps`](../Edition/P/Arithmetic/E/ExplicitUniformCurveAndPointBounds.lean#L106-L107) (`w771921`, `P.M33361 67–68`) instantiates `w948147` at $G_9$, and [`point_bound_sixteen_jumps`](../Edition/P/Arithmetic/E/ExplicitUniformCurveAndPointBounds.lean#L109) (`w540378`, `P.M33361 70`) projects its `degree` field.

## The field attached to a place, step by step

The grouping is carried out for a finite set $S$ of rational places in [`finite_parameter_image_bound`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L313-L368) (`P.M20793 307–362`). Fix the near-minimal model $P_0$ above, with $h_{P_0}$ its coefficient height, and put $s(O)=h(t_O)+h(y_O)\ge0$ for a place $O$. Let $Z$ be the set of **nonzero** scalar coefficients of $P_0$, and for each $O$ let $T(O)$ consist of $Z$ together with the values $t_{O'},y_{O'}$ for those $O'\in S$ with $s(O')\le s(O)$. The attached field is $\Phi(O)=\mathbb Q(T(O))$ ([`P.M20793 317–323`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L323-L329)). Three properties are recorded immediately: $\Phi$ is monotone for the order on $s$, because enlarging the height threshold only enlarges $T(O)$; every $\Phi(O)$ has degree at most $d=[F:\mathbb Q]$ over $\mathbb Q$, since $\Phi(O)\le F$; and the $t$-image of $S$ is covered by the images of the degree groups $R_k=\{O\in S:[\Phi(O):\mathbb Q]=k\}$ for $0\le k\le d$ ([`P.M20793 324–335`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L330-L341)).

Fix $k$ with $R_k$ nonempty. Finiteness of $S$ is used exactly once here: `Set.exists_min_image` produces $O_0\in R_k$ minimizing $s$ on $R_k$, and we write $\sigma=s(O_0)$ ([`P.M20793 340`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L346)). The claim that **all** fields in $R_k$ coincide is then a two-line totality argument. For $O\in R_k$, either $s(O)\le\sigma$ or $\sigma\le s(O)$; monotonicity gives an inclusion of intermediate fields in the corresponding direction, and both sides have the same finite degree $k$, so `IntermediateField.eq_of_le_of_finrank_eq` forces equality ([`P.M20793 341–344`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L347-L350)). Write $E=\Phi(O_0)$. Two consequences are used constantly below. First, each chosen generator in $T(O_0)$ has height at most $h_{P_0}+\sigma$: a nonzero coefficient is bounded by $h_{P_0}$ alone, via `ht_coeff_coeff_le_height2`, and a coordinate value $t_{O'}$ or $y_{O'}$ is bounded by $s(O')\le\sigma$, after which nonnegativity of $h_{P_0}$ and $\sigma$ absorbs the other summand ([`ht_coeff_coeff_le_height2`](../Edition/P/Consequences/F/FixedDegreePointBoundReduction.lean#L23-L30) at `P.M94224 18–25`, used at [`P.M20793 345–349`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L351-L355)). Second, $t_O,y_O\in E$ for **every** $O\in R_k$, not only for places of height $\le\sigma$: membership in $\Phi(O)$ is by construction, and $\Phi(O)=E$ transports it ([`P.M20793 355–358`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L361-L364)). This is the point of taking the *minimum* in the group: one field, generated by elements of height $\le h_{P_0}+\sigma$, serves the whole group, including places of much larger height.

Zero coefficients need a separate word. They are excluded from $Z$ because the coefficient-height estimate only applies to a nonzero coefficient, which is then a summand of the sum defining $h_{P_0}$. But $0\in E$ always, so every coefficient of $P_0$, zero or not, lies in $E$ ([`P.M20793 350–354`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L356-L360)). Note that places whose generating values are all rational produce $\Phi(O)=\bot\simeq\mathbb Q$, which has $\operatorname{finrank}_{\mathbb Q}\Phi(O)=1$, so they lie in the $k=1$ group (with $c_1=G(1)$ and $L_{\mathbb Q}=\log|\operatorname{disc}\mathbb Q|=0\le G(1)(1+h+\sigma)$); the $k=0$ summand in $\sum_{0\le k\le d}$ is vacuous because every intermediate field has positive $\mathbb Q$-dimension.

## Descent to that field and control of its discriminant

The group bound is proved in [`parameter_image_bound_over_adjoin`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L235-L311) (`P.M20793 229–305`), which receives $E=\operatorname{adjoin}_{\mathbb Q}T$, a height threshold $\sigma\ge0$, height bounds $h(x)\le h_{P_0}+\sigma$ on $T$, the membership of all coefficients of $P_0$ in $E$, and a set $Q$ of places with values in $E$ and $s(O)\ge\sigma$. Let $\iota:E\hookrightarrow F$ be the inclusion. Height invariance under $\iota$, supplied by `NumberFieldHeightFacts`, says $h(\iota(x))=h(x)$ for $x\in E$ ([`P.M20793 244–246`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L250-L252)). This single invariance is what makes the next three transfers lossless.

First, the polynomial descends. Since every coefficient of $P_0$ lies in $E$, [`exists_preimage_exactWeight`](../Edition/P/Consequences/F/FixedDegreePointBoundReduction.lean#L55-L62) (`P.M94224 50–57`) gives $P_E\in E[T][Y]$ mapping to $P_0$ under $\iota$, and the degree bound and height pass to $P_E$ by injectivity and height invariance, respectively. `degree_le_map_iff` gives $\operatorname{DegreeLe2}P_E\,n$ from $\operatorname{DegreeLe2}P_0\,n$ by the forward direction of the iff applied to the mapped polynomial, and `family_height_map_eq` gives $h_{P_E}=h_{P_0}$ ([`degree_le_map_iff`](../Edition/P/Consequences/F/FixedDegreePointBoundReduction.lean#L41-L46) at `P.M94224 36–41` and [`family_height_map_eq`](../Edition/P/Consequences/F/FixedDegreePointBoundReduction.lean#L32-L39) at `P.M94224 27–34`, used at [`P.M20793 247–251`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L253-L257)). Second, the function field descends apart from a small exceptional set. The specification [`NumberFieldDescentModel`](../Edition/P/Consequences/C/CurvesProofDependencyStatements.lean#L22-L30) (`P.M09629 16–24`) is applied with degree parameter $n$, so it returns a curve function field $K_0/E$ of the same genus $g$, the descended model $(P_E,t_0,y_0)$, an exceptional set $B$ of places of $K/F$ with $\#B\le G(n)$, a lifting property for $E$-models of $K_0$, and the statement that every $O\notin B$ whose values $t_O,y_O$ lie in the image of $E$ has a matching pair of values at some place of $K_0/E$ ([`P.M20793 252–255`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L258-L261)). Near-minimality transfers through the lifting property in the opposite direction: an $E$-model $P'$ of $K_0$ of degree $\le n$ lifts to a model over $F$ of the same degree and height, so $h_{P_E}\le h_{P'}+1$ follows from the near-minimality of $P_0$ ([`P.M20793 262–267`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L268-L273)).

Third, the discriminant of $E$ is controlled by the generating heights. The first clause of [`DiscriminantAndHeightCountBound`](../Edition/P/Consequences/U/UniformCurvePointCountSpecifications.lean#L30-L33) (`P.M78596 23–26`) says that if $\operatorname{adjoin}_{\mathbb Q}T=\top$ in a number field and every $x\in T$ satisfies $h(x)\le H$ with $H\ge0$, then $\log|\operatorname{disc}|\le G([\text{field}:\mathbb Q])(1+H)$. It is applied in $E$ to the preimage $\iota^{-1}(T(O_0))$, which still generates $E$ by [`adjoin_preimage_coe_eq_top`](../Edition/P/Consequences/F/FixedDegreePointBoundReduction.lean#L64-L68) (`P.M94224 59–63`), with $H=h_{P_0}+\sigma$; height invariance rewrites $h$ of a preimage element as $h$ of its image in $F$, where the bound is assumed. The outcome, with $h=h_{P_E}=h_{P_0}$ and $L_E=\log|\operatorname{disc}E|$, is
$$
L_E\le G(k)(1+h+\sigma),\qquad k=[E:\mathbb Q].
$$
See [`P.M20793 256–261`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L262-L267). Note the coefficients: the discriminant is paid for at the rate $G(k)$, depending only on the degree of the group, times $1+h+\sigma$, where $\sigma$ is the *smallest* height in the group. A place of large height in $R_k$ never enters this estimate directly; it enters only through the cases below, where its height is compared with the threshold $\Lambda_0$ built from $L_E$.

## The three-way split of one degree group

With $E$, $K_0/E$, $B$, $L_E$ as above, the proof fixes global constants $n=12g^3$, $a=G(n)$, $k' =q=4(a+2)^2$, $r=G(n+q+k)+4(a+2)ac_k$ with $c_k=G(k)$, and $e=G(r)$ ([`P.M20793 108–126`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L114-L132)), together with the local definitions $m=\max\{0,L_E/(r+1)+e\}$ and $\Lambda_0=a(1+h+m)$ ([`P.M20793 173–175`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L179-L181) and [`P.M20793 276–278`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L282-L284)). The $t$-image of $Q$ is contained in three sets: the $t$-image of $B$; the image under $\iota$ of $t_0$-values at descended places $O'$ with $s_0(O')>\Lambda_0$, where $s_0(O')=h(t_{0,O'})+h(y_{0,O'})$; and the image under $\iota$ of $t_0$-values at descended places with $\sigma\le s_0(O')\le\Lambda_0$. The inclusion is proved place by place: if $O\in B$ there is nothing to show, and if $O\notin B$ the descent supplies $O'$ with $\iota(t_{0,O'})=t_O$ and $\iota(y_{0,O'})=y_O$, hence $s_0(O')=s(O)\ge\sigma$ by height invariance, and the two alternatives are $s_0(O')\le\Lambda_0$ or $s_0(O')>\Lambda_0$ ([`P.M20793 279–298`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L285-L304)).

Each piece is then charged to a different input, and the charges add exactly to `subfieldCountBound` $=G(n)+G(n+e)+G(n+q+e)+G(k+\Lambda_{\max})$:

* **Exceptional places.** at most $G(n)$, from $B.encard\le G(n)$ in `NumberFieldDescentModel` with degree parameter $n$, transported through the $t$-image by `Set.encard_image_le` ([`P.M20793 299–305`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L305-L311)).
* **Large descended places.** at most $G(n+e)$. This is `LargeHeightPointCountBound` ([`LargeHeightPointCountBound`](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L179-L183), `P.M25834 164–168`) instantiated over $E$ with model degree parameter $n$, complexity parameter $r$, the bounded-degree predicate `fun g d => d ≤ g` (satisfied since $k\le r$), and hypotheses $G(n)\le r$ and $2\le\operatorname{genus}(K_0)=g$. Its conclusion bounds the set $\{O':\Lambda_0<s_0(O')\}$ by $G(n+G(r))=G(n+e)$, using that the density-input function in `BoundedDegreeDenseHeightBound` is $G$ itself ([`P.M20793 268–275`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L274-L281)).
* **Small descended places.** at most $G(n+q+e)+G(k+\Lambda_{\max})$, by `encard_bound_of_discriminant_estimate` ([`P.M20793 145–227`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L151-L233)). This is the piece whose bound depends on the discriminant estimate, through $M$ and $\Lambda_{\max}$.

The small piece is a case split on cardinality. Let $\mathrm{Small}=\{O':\sigma\le s_0(O')\le\Lambda_0\}$. If $\#\mathrm{Small}\le G(n+q+e)$, its $t_0$-image has at most the same cardinality and there is nothing more to prove ([`P.M20793 226–227`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L232-L233)). Otherwise the strict inequality $\#\mathrm{Small}>G(n+q+e)$ is exactly the hypothesis needed to invoke `SmallModelAndPointExistence` ([`SmallModelAndPointExistence`](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L185-L191), `P.M25834 170–176`) over $E$, with model degree parameter $n$, auxiliary parameter $q$, complexity parameter $r$, height bound $H=\Lambda_0+h$, error allowance $E_1=H/(q+1)+am+G(n+q)$, and $T=\mathrm{Small}$. The hypotheses check out as follows: $h_{P_E}=h\le H$ since $\Lambda_0\ge0$; $h(t_{0,O'})\le H$ on $\mathrm{Small}$ since $h(t_{0,O'})\le s_0(O')\le\Lambda_0\le H$; $G(n+q)\le r$ and $k\le r$ hold by the definition of $r$ and monotonicity of $G$ ([`P.M20793 168–171`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L174-L177)); and the error allowance is an equality by definition. The conclusion returns a model $P'$ of $K_0/E$ of degree at most $12g^3=n$ — the degree bound in the specification is stated with $\operatorname{genus}(K_0)$, which equals $g$ — with $p:=h_{P'}\le E_1$, together with a place $O_1\in\mathrm{Small}$ satisfying $s_0(O_1)\le ah+E_1$ ([`P.M20793 178–194`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L184-L200)). Near-minimality of $P_E$ gives $h\le p+1$, and $\sigma\le s_0(O_1)$ gives the two coupled inequalities $h\le E_1+1$ and $\sigma\le ah+E_1$ fed into `height_add_sigma_explicit_bound`.

That lemma, and the algebra producing $h+\sigma\le M$ and then $\Lambda_0\le\Lambda_{\max}=a(1+c_k)(1+M)+ae$, is the part summarized under [Eliminating the remaining height dependence](#eliminating-the-remaining-height-dependence) above. What remains is to convert $\Lambda_0\le\Lambda_{\max}$ into a count of **values**. Every $O'\in\mathrm{Small}$ satisfies $h(t_{0,O'})\le s_0(O')\le\Lambda_0\le\Lambda_{\max}$, so the $t_0$-image of $\mathrm{Small}$ is contained in $\{x\in E:h(x)\le\Lambda_{\max}\}$, where $\Lambda_{\max}$ is cast from $\mathbb N$ to $\mathbb R$. The second clause of `DiscriminantAndHeightCountBound` — a Northcott-type bound $\{x:h(x)\le H\}.encard\le G([E:\mathbb Q]+H)$ for $H\in\mathbb N$ — therefore bounds this image by $G(k+\Lambda_{\max})$ ([`P.M20793 215–225`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L221-L231)). Adding the trivial bound $G(n+q+e)$ from the cardinality case gives the small-piece charge. The final assembly of the three charges is a single `add_le_add` chain ending in `le_rfl` against the definition of `subfieldCountBound` ([`P.M20793 299–305`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L305-L311)).

## The fiber over one value of $t$: why $2n$, and why $n=12g^3$ suffices

Everything above bounds distinct values $t_O$, not places. The passage from values to places is short and completely explicit. The degree parameter is `modelDegreeBound g = 12 * g^3` ([`modelDegreeBound`](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L74) at `P.M25834 65`), and `DegreeLe2 P n` means both $\deg_Y P\le n$ and $\deg_T P_i\le n$ for every coefficient $P_i$ ([`DegreeLe2`](../Edition/P/Consequences/C/CurvePointCountingCorollaries.lean#L40) at `P.M52362 34`). For a model in the sense of `importedIsModel`, $\deg_Y P=[K:F(t)]$ ([`importedIsModel`](../Edition/P/Consequences/C/CurvePointCountingCorollaries.lean#L33-L38) at `P.M52362 27–32`), so `DegreeLe2 P n` gives $[K:F(t)]\le n$ through the first component alone. Positivity is part of the model structure: $0<\deg_Y P$, hence $[K:F(t)]>0$ and $K/F(t)$ is finite-dimensional ([`P.M20793 471–474`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L477-L480)).

The fiber bound itself is not proved in `P.M20793`; it is the second clause of the input `PlaceResidueProperties` ([`PlaceResidueProperties`](../Edition/P/Consequences/C/CurvesProofDependencyStatements.lean#L16-L20), `P.M09629 10–14`): for transcendental $t$ with $K/F(t)$ finite-dimensional, every fiber $\{O:t_O=c\}$ has cardinality at most $2[K:F(t)]$. Applied with the near-minimal model and weakened by $[K:F(t)]\le n$, this gives $\#\{O:t_O=c\}\le2n$ for every $c\in F$ ([`P.M20793 475–481`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L481-L487)). Two conventions are worth noting. First, the factor $2$ is already in the specification; `P.M20793` only replaces $[K:F(t)]$ by the uniform bound $n$. Second, `residueValue` is defined to be $0$ at a pole ([`residueValue`](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L24) at `P.M25834 17`), so the fiber over $0$ contains both genuine zeros and poles of $t$. No separate pole count is needed at this step, because the specification is stated for the fiber of `residueValue` itself, for every $c$ including $0$.

The covering argument is then finite combinatorics. The grouping bound applied to finite subsets and transferred to all places (see below) shows the $t$-image of all places is finite, with at most $\sum_{0\le k\le d}\mathrm{subfieldCountBound}(G,g,k)$ values; call this finite set $V$ and the displayed sum $B$. Every place lies in the union of the fibers over $c\in V$, so by `encard_bi_union_le_sum` ([`encard_bi_union_le_sum`](../Edition/P/Consequences/F/FixedDegreePointBoundReduction.lean#L98-L104) at `P.M94224 93–99`),
$$
\#\{\text{places}\}\le\sum_{c\in V}2n=|V|\cdot2n\le B\cdot2n.
$$
See [`P.M20793 482–497`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L488-L503). The model degree $n=12g^3$ enters the final bound in exactly two places: inside the group charges through $a=G(n)$, $r$, $e$, $M$ and $\Lambda_{\max}$, and here as the multiplicative fiber factor $2n$, which is absorbed into the iterate count by `subfield_count_sum_mul_le_iterate` ([`P.M20793 428–454`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L434-L460)).

## Where the two `P.M25834` estimates come from

Both estimates in `P.M25834` are implications whose proofs are assembled elsewhere, and the grouping proof only consumes the statements. It is still useful to see what the two proofs have in common, because the design of `P.M20793` — a threshold $\Lambda_0$ linear in $1+h+m$, and an error $m$ with small coefficient on $L_E$ — is dictated by them.

**Large height.** The proof is `assemble_large_height_point_count` in `P.M50494` ([`assemble_large_height_point_count`](../Edition/P/Consequences/L/LargeHeightPointCountAssembly.lean#L18-L20) at `P.M50494 13–15`). Starting from a model, it replaces the model by a smooth integral-basis model via `SizedBasisExistence`, picks two distinct basis indices — possible since the genus is at least $2$ — and forms the ratio $r=s_1/s_0$ of the corresponding basis elements. The ratio is transcendental, and its derivative is nonzero, so `FunctionArithmeticAndValueBounds` controls both the vanishing residue values of a fixed nonzero controlled function and the places where one controlled function has much larger height than another ([`P.M50494 49–55`](../Edition/P/Consequences/L/LargeHeightPointCountAssembly.lean#L54-L60)). The complement of the resulting set of "good" places has cardinality at most $\beta=G(g_4)(6+2g_1)+4g_1^3$. It is contained in a union of nine exceptional sets. The bad places for the basis, places with zero residue value of $s_0$, and four height-comparison sets are bounded by $G(g_4)$ each (six sets contributing $6G(g_4)$); the unions of zero-residue sets of the basis elements $\omega_j$ and their duals each cost at most $(\mathfrak m+1)G(g_4)$ (where $\mathfrak m+1\le g_1$, contributing $2g_1 G(g_4)$); and the roots of the determinant polynomial are bounded by the fiber bound $2[K:F(\mathcal B.t)]\le2g_1$ summed over at most $(\mathfrak m+1)(2g_1)$ roots, giving at most $4g_1^3$ — summing all nine pieces gives $\beta$ ([`P.M50494 74–110`](../Edition/P/Consequences/L/LargeHeightPointCountAssembly.lean#L79-L115), [`P.M50494 117–124`](../Edition/P/Consequences/L/LargeHeightPointCountAssembly.lean#L122-L129), and [`P.M50494 149–161`](../Edition/P/Consequences/L/LargeHeightPointCountAssembly.lean#L154-L166)). On good places the ratio height controls the basis parameter height, which in turn
controls both original coordinate heights. The argument then proceeds by contradiction: if too many places were large, intersecting with the good places would still leave a large set, from which `PointSelectionWithErrorBound` selects a place and a compatible specialization. The local estimates on logarithmic
derivatives bound the height of the ratio itself (`ht_div_le_of_local_bounds`,
`P.M50494 312–325`). This contradicts the height comparisons on good places.
Here `Lift G G'` allows the output threshold $G'(g)(1+h_P+m)$ to absorb the
constants built from $G$ (`P.M50494 162–166, 353–370`).

**Small height.** The proof is `model_bounds_from_point_selection` in `P.M51829`, proving `SmallHeightPlaceAssembly` ([`SmallHeightPlaceAssembly`](../Edition/P/Consequences/C/CurvesProofDependencyStatements.lean#L64-L65) at `P.M09629 58–59`). Its supply chain, in the order used, is: `SizedBasisExistence` for a smooth basis model of degree $\le G(n)$ ([`SizedBasisExistence`](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L85-L88) at `P.M25834 76–79`); the shift-chain construction of good places of height $\le H_2=C_2(1+H)$; `AuxiliaryRatioHeightBounds` for ratio functions on independent copies, with an exceptional set of size $\le a_2$ ([`AuxiliaryRatioHeightBounds`](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L144-L164) at `P.M25834 131–149`); `PointSelectionWithErrorBound` to choose places for the given copies and a compatible specialization satisfying `Small2` with error $\eta$ ([`PointSelectionWithErrorBound`](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L129-L142) at `P.M25834 116–129`); and `BoundedModelFromRatios` to rebuild a model of degree $\le12g_K^3$ from the ratio bounds ([`BoundedModelFromRatios`](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L166-L177) at `P.M25834 151–162`). The detailed height bookkeeping — how the height-dependent parts of $c_6\eta$ and $c_6 H_2/(k_2+1)$ share the budget $(1+H)/(q+1)$ under `Lift G G'` — is the content of [Building the second model and companion place](#building-the-second-model-and-companion-place) above. For the grouping proof only two features of the conclusion matter: the new model has degree at most $12(\operatorname{genus}K_0)^3=12g^3=n$, so near-minimality of $P_E$ applies to it; and the companion place satisfies $s_0(O_1)\le G(n)h_{P_E}+E_1$ with the **same** $G(n)$ that defines the threshold $\Lambda_0$, which is what makes the quartering algebra in `height_add_sigma_explicit_bound` close.

## Assembling `explicit_curve_point_bound_reduction`

The theorem proved in `P.M20793` is `ExplicitCurvePointBoundReduction` ([`explicit_curve_point_bound_reduction`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L464-L467), `P.M20793 458–461`), whose statement lists its inputs in a fixed order: `PlaceResidueProperties`, `HasPlaneModelOfBoundedDegree modelDegreeBound`, `NumberFieldHeightFacts`, then for all $G,G'$ with `Lift G G'`, the inputs `DiscriminantAndHeightCountBound G`, `NumberFieldDescentModel G`, `LargeHeightPointCountBound G`, `SmallModelAndPointExistence G`, `BoundedDegreeDenseHeightBound G`, concluding `UniformPointCountBound G'` ([`ExplicitCurvePointBoundReduction`](../Edition/P/Consequences/C/CurvesProofDependencyStatements.lean#L70-L71) at `P.M09629 64–65`). The proof destructures `Lift G G'` into `Good G` and the domination $G^{[99]}(b)\le G'(b)$ for all $b$ ([`Lift`](../Edition/P/Vojta/E/EffectiveGrowthAndPolynomialPredicates.lean#L19) at `P.M51105 13`), obtains the near-minimal model of degree $\le12g^3$ from `HasPlaneModelOfBoundedDegree` via `exists_near_minimal_height_model` ([`exists_near_minimal_height_model`](../Edition/P/Consequences/F/FixedDegreePointBoundReduction.lean#L70-L82) at `P.M94224 65–77`), and then runs the argument above. The finiteness hypothesis on $S$ in the grouping is removed by `image_encard_le_of_finite_subsets`: if the $t$-image of all places had more than $B$ elements, a subset of $B+1$ values would lift to a finite subset of places violating the finite bound ([`image_encard_le_of_finite_subsets`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L19-L31) at `P.M20793 13–25`, applied at [`P.M20793 465–468`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L471-L474)). The fiber step and the iterate collapse then give, in one chain,
$$
\#\{\text{places}\}\le\Bigl(\sum_{0\le k\le d}\mathrm{subfieldCountBound}(G,g,k)\Bigr)\cdot2n\le G^{[99]}(g+d)\le G'(g+d),
$$
which is `UniformPointCountBound G'` ([`UniformPointCountBound`](../Edition/P/Consequences/U/UniformCurvePointCountSpecifications.lean#L17-L18) at `P.M78596 11–12`; final step at [`P.M20793 498–499`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L504-L505)).

It remains to name where the pipeline inputs come from. In `quantitative_bounds_of_pipeline` ([`quantitative_bounds_of_pipeline`](../Edition/P/Consequences/Q/QuantitativeBoundsAssemblyPart2.lean#L144) at `P.M84528 138`) the seven curve-pipeline bindings are `PlaceResidueProperties` from `point_evaluation_and_fiber_bounds`, `DiscriminantNorthcottStatement` from `discriminant_and_northcott_bounds`, `LargeHeightPlaceCountAssembly` from `assemble_large_height_point_count`, `ExplicitCurvePointBoundReduction` from `explicit_curve_point_bound_reduction`, `NumberFieldDescentAssembly` from `assemble_model_fiber_bounds`, `SmallHeightPlaceAssembly` from `model_bounds_from_point_selection`, and `HasPlaneModelOfBoundedDegree modelDegreeBound` from `bounded_model_of_differential_model` ([`P.M84528 172–195`](../Edition/P/Consequences/Q/QuantitativeBoundsAssemblyPart2.lean#L178-L201) and [`P.M84528 246–247`](../Edition/P/Consequences/Q/QuantitativeBoundsAssemblyPart2.lean#L252-L253)); `NumberFieldHeightFacts` is supplied by `number_field_height_facts` ([`P.M84528 154`](../Edition/P/Consequences/Q/QuantitativeBoundsAssemblyPart2.lean#L160)), and `assemble_curve_reductions` takes `BoundedDegreeDenseHeightBound` as the premise
of its second implication and passes it through `bounds_mono_of_le` ([`P.M05735 305–306`](../Edition/P/Consequences/C/CurveBoundMonotonicityAndAssembly.lean#L310-L311)). These are fed to `assemble_curve_reductions`, which is applied to the named hypotheses at the end of the same proof ([`P.M84528 284–286`](../Edition/P/Consequences/Q/QuantitativeBoundsAssemblyPart2.lean#L290-L292)). The sixteen-jump bookkeeping that turns the resulting `UniformPointCountBound` at $G_{16}$ into the statement of the theorem is traced in [Recover the point count and its growth rate](#recover-the-point-count-and-its-growth-rate) above; the last identification is definitional, since `degreeBound` for the public statement is *equal* (by `rfl`) to `sixteenJumpPointBound`, and the point-count equivalence transports the imported bound to `Statement` ([`bound` and `uniformMordellCount`](../EntryPoints/project-08/UniformMordellCount.lean#L31-L43)).

### Three supplier proofs

**Place residues and the fiber bound.** [`point_evaluation_and_fiber_bounds`](../Edition/P/Consequences/V/ValuationSeparationAndCurvePointFibers.lean#L337-L375) (`P.M07004`) proves `PlaceResidueProperties` in two parts. First it builds the residue map at a place $O$ from `residueValue`. The ring homomorphism fields are `value_algebra_map`, `value_mul4`, and `value_add4`. A nonzero value gives an inverse in the valuation ring by `inv_mem_of_value_ne_zero`.

Then it bounds the fiber over a value $c$ of a transcendental element $t$. Every place in the fiber lies in one of two sets. Either $t$ is in the valuation ring and $t-c$ has valuation below $1$. Or $t$ is outside the ring, so $t^{-1}$ has valuation below $1$ and the place lies in the fiber of $t^{-1}$ over $0$. The lemma `regular_fiber_encard_le_finrank` bounds each set by the degree $[K:F(t)]$, resp. $[K:F(t^{-1})]$.

The two fields agree, since $F(t^{-1})=F(t)$. The fiber bound is $2[K:F(t)]$. That regular fiber lemma is traced next.

**The regular fiber lemma.** [`regular_fiber_encard_le_finrank`](../Edition/P/Consequences/V/ValuationSeparationAndCurvePointFibers.lean#L311-L333) (`P.M07004 305–327`) bounds the number of places $O$ with $t\in O$ and $v_O(t-a)<1$ by $n=[K:F(t)]$. Suppose there were $n+1$ of them, $O_1,\dots,O_{n+1}$.

1. **Distinct places are incomparable** ([`point_eq_of_le`](../Edition/P/Consequences/V/ValuationSeparationAndCurvePointFibers.lean#L244-L252)). Let $O\le O'$ be places and $f\in O'$. Every residue of $O'$ lies in $F$, so some $c\in F$ has $v_{O'}(f-c)<1$. A nonunit of $O'$ is a nonunit of $O$, so $f-c\in O$ and $f\in O$. Hence $O=O'$.
2. **Residue indicators** ([`exists_residue_indicator`](../Edition/P/Consequences/V/ValuationSeparationAndCurvePointFibers.lean#L93-L108)). For incomparable rings $A,B$, a quotient $p/q$ has valuation below $1$ at $A$ and above $1$ at $B$ ([`exists_separator_of_incomparable`](../Edition/P/Consequences/V/ValuationSeparationAndCurvePointFibers.lean#L19-L33)). Induction over the other rings gives $y$ with $v_i(y)<1$ and $v_j(y)>1$ for $j\ne i$ ([`exists_separator_for_finset`](../Edition/P/Consequences/V/ValuationSeparationAndCurvePointFibers.lean#L60-L91)). Let $z$ separate $O_i$ from the rings already treated. To include $O_k$, choose $w$ separating $O_i$ from $O_k$. Every candidate $z+w^{m+1}$ still has valuation below $1$ at $O_i$. If all $r+1$ candidates failed, two exponents would fail at the same ring, contradicting [`exponent_unique_of_valuation_le_one`](../Edition/P/Consequences/V/ValuationSeparationAndCurvePointFibers.lean#L35-L58). Then $x_i=(1+y)^{-1}$ has $v_i(x_i-1)<1$ and $v_j(x_i)<1$ for $j\ne i$.
3. **Independence over $F(t)$** ([`residue_indicators_linearIndependent`](../Edition/P/Consequences/V/ValuationSeparationAndCurvePointFibers.lean#L210-L236)). Clearing denominators turns a relation into $\sum_iP_i(t)\,x_i=0$ with polynomials $P_i$. Reducing at $O_i$, where $t$ is close to $a$, $x_i$ to $1$ and every other $x_j$ to $0$, gives $P_i(a)=0$ ([`eval_eq_zero_of_indicator_relation`](../Edition/P/Consequences/V/ValuationSeparationAndCurvePointFibers.lean#L152-L184)). Dividing every $P_j$ by $X-a$ and repeating shows $(X-a)^k\mid P_i$ for every $k$ ([`linear_pow_dvd_relation_coeff`](../Edition/P/Consequences/V/ValuationSeparationAndCurvePointFibers.lean#L186-L208)), so $P_i=0$. The division uses $t-a\ne0$, which holds because $t$ is transcendental.
4. **The count** ([lines 315–333](../Edition/P/Consequences/V/ValuationSeparationAndCurvePointFibers.lean#L315-L333)). The $n+1$ indicators are then independent in a space of dimension $n$ over $F(t)$, a contradiction.

**Discriminant and Northcott bounds.** [`discriminant_and_northcott_bounds`](../Edition/P/Consequences/D/DiscriminantAndNorthcottBounds.lean#L282-L297) (`P.M46960`) proves both clauses of `DiscriminantNorthcottStatement` by weakening a sharper bound to the lifted growth function. For the discriminant clause, `log_discr_le_growth_iterate` gives the bound with $G(G([F:\mathbb Q]))$ in place of $G'([F:\mathbb Q])$. Two iterates of $G$ sit below $99$ iterates, and the lift hypothesis bounds those by $G'$.

For the Northcott clause, `encard_bounded_ht_le` counts the possible denominators, polynomials and roots. Then `northcott_count_le_three_pow` bounds their product by a power of three. The lemma `three_pow_quartic_le_third_iterate` puts the power of three below three iterates of $G$ at $[F:\mathbb Q]+H$. The same lift step finishes.

The discriminant lemma [`log_discr_le_growth_iterate`](../Edition/P/Consequences/D/DiscriminantAndNorthcottBounds.lean#L145-L165) (`P.M46960`) starts from generators of normalized height at most $H$. The unnormalized height is the degree times the normalized one. So every generator has $\mathrm{logHeight}_1$ at most $J=d(1+H)$, and $J\ge1$.

Its engine [`log_discr_le_of_generator_height`](../Edition/P/Consequences/D/DiscriminantAndNorthcottBounds.lean#L87-L119) first replaces the generating set by a bounded subset. A primitive element is then a weighted sum of that subset. Its $\mathrm{logHeight}_1$ is at most $(d^2+d^4+d)J$. Clearing denominators multiplies the height bound by $d+1$.

The absolute value of the field discriminant is at most the absolute value of the power discriminant of the cleared element. The logarithm of this latter absolute value is at most $2(d-1)$ times the height, plus $d^2\log 2$. Use $J\ge1$ to bound the last term by $(d^2\log 2)J$. With $J=d(1+H)$, the resulting upper bound for $\log|\operatorname{discr} F|$ has coefficient of $1+H$ equal to $\bigl(2(d-1)(d+1)(d^2+d^4+d)+d^2\log 2\bigr)d$.

The estimate [`discr_coeff_poly_le_seven_pow`](../Edition/P/Consequences/D/DiscriminantAndNorthcottBounds.lean#L121-L143) bounds this by $7d^7$. It uses $\log 2\le1$, $(d-1)(d+1)\le d^2$, and $d^2+d^4+d\le3d^4$.

Finally, $7d^7\le(G(d)+2)^8\le G(G(d))$. A good growth function dominates $(y+2)^{y+2}$, and $8\le G(d)+2$. The bounded generating subset, the primitive element, the height bounds, and the power discriminant estimate stay cited by statement.

The Northcott count is reduced to a power of three in [`northcott_count_le_three_pow`](../Edition/P/Consequences/D/DiscriminantAndNorthcottBounds.lean#L207-L278). Since $e\le3$, the factor $\lfloor e^{dH}\rfloor$ is at most $3^{dH}$. Inside the ceiling, the maximum is the exponential product, because that product is at least $1$.

Its $d$-th power times the central binomial coefficient is at most $(3^{2dH})^d\cdot2^d$. That is at most $3^{2d^2H+d}$. So twice the ceiling plus one is at most $3^{2d^2H+d+1}$. The last factor $d$ is at most $3^d$.

The total exponent is $dH+(2d^2H+d+1)(d+1)+d$. Each piece is at most $(d+H)^4$. The pieces sum to at most $10(d+H)^4$.

The quartic exponent is absorbed by three iterates in [`three_pow_quartic_le_third_iterate`](../Edition/P/Consequences/D/DiscriminantAndNorthcottBounds.lean#L61-L85). Write $y=G(b)$ and $w=G(y)$ for $b\ge1$. Then $10b^4\le(y+2)^5\le w$. Here $b+2\le y$, and a good growth function dominates $(y+2)^{y+2}$ with $5\le y+2$.

Raising three to that exponent gives $3^{10b^4}\le3^{w+2}\le(w+2)^{w+2}\le G(w)=G^{[3]}(b)$.

**Why bounded height leaves few elements.** [`encard_bounded_ht_le`](../Edition/P/Consequences/D/DiscriminantAndNorthcottBounds.lean#L168-L201) (`w721832`, `P.M46960 162–195`) bounds the number of $x\in F$ with normalized logarithmic height $\mathrm{ht}\,x\le H$ by $\lfloor e^{B}\rfloor\,(2M+1)^{d+1}\,d$. Here $H$ is a natural number, $d=[F:\mathbb Q]$, $B=dH$ and $M=\lceil\max(e^Be^B,1)^d\binom{d}{\lfloor d/2\rfloor}\rceil$ ([reading lines 175–177](../Edition/P/Consequences/D/DiscriminantAndNorthcottBounds.lean#L175-L177)). This is the count that `northcott_count_le_three_pow` starts from. The proof has two steps.

1. **Every such $x$ is a scaled root of a bounded polynomial.** The unnormalized height is $\mathrm{logHeight}_1x=d\cdot\mathrm{ht}\,x$ ([`logHeight_eq_finrank_mul_ht2`](../Edition/P/Consequences/D/DiscriminantAndNorthcottBounds.lean#L26-L30), `w759616`, `P.M46960 20–24`), so $\mathrm{logHeight}_1x\le B$. Then [`mem_scaled_roots_of_height_le2`](../Edition/P/Vojta/U/UniformCountingByBoundedPolynomials.lean#L55-L86) (`w252662`, `P.M68805 50–81`) gives $1\le n\le e^B$ and a polynomial $q$ in the box [`boundedIntPolynomials`](../Edition/P/Vojta/U/UniformCountingByBoundedPolynomials.lean#L15-L17) with parameters $d,M$ (`w481558`, `P.M68805 10–12`) such that $nx$ is a root of $q$. Mathlib's `NumberField.exists_nat_le_mulHeight₁` supplies $n\le\mathrm{mulHeight}_1x\le e^B$ with $nx$ integral ([reading lines 61–65](../Edition/P/Vojta/U/UniformCountingByBoundedPolynomials.lean#L61-L65)). The polynomial $q$ is the minimal polynomial of $w=nx$ over $\mathbb Z$. Every complex embedding $\varphi$ has $|\varphi(x)|\le e^B$, because the archimedean term at $\varphi$ is one of the nonnegative terms of $\mathrm{logHeight}_1x$ ([`norm_embedding_le_exp_of_height_le`](../Edition/P/Vojta/U/UniformCountingByBoundedPolynomials.lean#L37-L53), `w508327`, `P.M68805 32–48`). So $|\varphi(w)|\le e^Be^B$ ([reading lines 68–71](../Edition/P/Vojta/U/UniformCountingByBoundedPolynomials.lean#L68-L71)). Mathlib's `NumberField.Embeddings.coeff_bdd_of_norm_le` bounds the coefficients of the minimal polynomial over $\mathbb Q$ by $\max(e^Be^B,1)^d\binom{d}{\lfloor d/2\rfloor}$. Since $\mathbb Z$ is integrally closed, that polynomial is the image of the minimal polynomial over $\mathbb Z$, whose degree is at most $d$ ([reading lines 72–82](../Edition/P/Vojta/U/UniformCountingByBoundedPolynomials.lean#L72-L82)). [`mem_bounded_int_polynomials`](../Edition/P/Vojta/U/UniformCountingByBoundedPolynomials.lean#L30-L35) (`w870244`, `P.M68805 25–30`) turns these two bounds into membership of the box. Finally $x=w/n$ ([reading lines 83–86](../Edition/P/Vojta/U/UniformCountingByBoundedPolynomials.lean#L83-L86)).
2. **Count the candidates.** So the set lies in the finite union $S$, over pairs $(n,q)$, of the roots of $q$ divided by $n$ ([reading lines 178–187](../Edition/P/Consequences/D/DiscriminantAndNorthcottBounds.lean#L178-L187)). Each pair contributes at most $\deg q\le d$ elements, by `Polynomial.card_roots'` and [`nat_degree_le_of_mem_bounded_polys`](../Edition/P/Vojta/U/UniformCountingByBoundedPolynomials.lean#L24-L28) (`w911934`, `P.M68805 19–23`). There are $\lfloor e^B\rfloor$ choices of $n$, and [`card_bounded_int_polynomials_le`](../Edition/P/Vojta/U/UniformCountingByBoundedPolynomials.lean#L19-L22) (`w199786`, `P.M68805 14–17`) allows at most $(2M+1)^{d+1}$ choices of $q$ ([reading lines 188–198](../Edition/P/Consequences/D/DiscriminantAndNorthcottBounds.lean#L188-L198)). The closing `calc` passes from the `encard` of the set to the cardinality of $S$ ([reading lines 199–201](../Edition/P/Consequences/D/DiscriminantAndNorthcottBounds.lean#L199-L201)).

The box and its count are the same as in the project-02 copy that the Bombieri–Lang hypersurface guide describes under "Counting the coefficient box". Here the proof bounds the coefficients using the embeddings of $nx$.

**Descent and the exceptional set.** [`assemble_model_fiber_bounds`](../Edition/P/Consequences/P/PrimitiveCurveModelsAndFiberBounds.lean#L114-L234) (`P.M69209`) proves `NumberFieldDescentAssembly` from four inputs. They are the place residue properties, a descent alternative, genus invariance, and a model comparison. The input polynomial $P$ is defined over $F_0$, with $\iota:F_0\to F$. The descent alternative gives a curve function field $K_0$ over $F_0$ modeled by $P$, since the other branch contradicts the given model over $F$.

The primitive part $Q$ of $P$ is still a model, with degree at most $g$.

The exceptional set $S$ has three parts. They are $0$, the roots of the leading coefficient of $P$, and the first coordinates of the singular locus of $Q$. The singular locus has at most $g^2(2g-1)$ points by `singular_fibres_bounded`. The leading coefficient has at most $g$ roots. So $\#S\le1+g+g^2(2g-1)$.

Each fiber of $t$ has at most $2g$ places, by the place residue input and $[K:F(t)]\le g$. The places whose $t$-residue lies in $\iota(S)$ number at most $2g(1+g+g^2(2g-1))$, which the growth hypotheses put below $G'(g)$.

Suppose the $t$-residue lies outside $\iota(S)$ and the $t,y$-residues are $\iota(a),\iota(b)$ for $a,b\in F_0$. The leading coefficient of $P$ is nonzero at $a$, so its content is nonzero there. Thus $P(a,b)=0$ gives $Q(a,b)=0$. The choice of $S$ makes the $y$-derivative of $Q$ nonzero at this point. The lemma `smooth_point_gives_place` then gives a place of the descended model with the same residue values. The singular locus bound and the smooth point lemma are cited by statement.

### Supplier proofs for the height and model inputs

**Large height count.** [`assemble_large_height_point_count`](../Edition/P/Consequences/L/LargeHeightPointCountAssembly.lean#L18-L375) proves [`LargeHeightPlaceCountAssembly`](../Edition/P/Consequences/C/CurvesProofDependencyStatements.lean#L62-L63).

The inputs are the place residue properties, the differential basis properties, and, at the unlifted growth function, function arithmetic bounds, a sized basis model, local auxiliary bounds, and point selection with an error bound. The output is the large height point count bound at the lifted function.

The proof first replaces the given model by a smooth basis model. It then sets four successive scales by iterating the growth function. Function arithmetic is applied at the last three scales. Two basis elements give a ratio with nonzero derivative, since the genus is at least two.

At a [good place](../Edition/P/Consequences/L/LargeHeightPointCountAssembly.lean#L74-L78), the valuation ring contains `𝓑.t` and `y₁` and is closed under `𝓑.D`. The residues of every basis element, its dual and `s₀` are nonzero. The determinant polynomial evaluated at the residue of `𝓑.t` is nonzero, and four height comparisons hold. Their complement has size at most $\beta$, as counted in [the nine exceptional sets](#the-nine-exceptional-sets-in-the-large-height-proof) below.

The count bound is proved by contradiction. If more places than the bound allows have large height, removing the bad places still leaves more good large places than point selection needs.

The growth bookkeeping absorbs $\beta$ and the local constants into seven iterates, hence into the lifted function ([`P.M50494 166–234`](../Edition/P/Consequences/L/LargeHeightPointCountAssembly.lean#L171-L239)). Point selection then returns one good large place with the local covering data.

The local bounds control the height of the basis ratio at that place. A final height estimate contradicts the assumption that the place was large. The point selection input and the final height estimate are cited by statement.

**Small height model.** [`model_bounds_from_point_selection`](../Edition/P/Consequences/P/PointSelectionAndModelHeightReduction.lean#L348-L480) proves [`SmallHeightPlaceAssembly`](../Edition/P/Consequences/C/CurvesProofDependencyStatements.lean#L64-L65).

The inputs are the place residue properties, the differential basis properties, independent curve copies, and, at the unlifted growth function, function arithmetic bounds, a sized basis model, point selection, auxiliary ratio bounds, and a bounded model from ratios. The output is the small model and point existence statement at the lifted function.

The proof again starts from a smooth basis model. A shift chain removes an error set of bounded size. Outside that set, every place in the given set is a good point at the second height scale. The remaining places are still numerous enough for two further steps. First, an admissible family of places and the auxiliary ratio bounds produce ratio data on independent copies.

Second, point selection specializes that data at places outside a further bounded exceptional set ([`P.M51829 402–438`](../Edition/P/Consequences/P/PointSelectionAndModelHeightReduction.lean#L407-L443)).

The bounded model from ratios input then rebuilds a model of degree at most $12g^3$ from the specialized ratios. One height lemma bounds both the height of the new model and the coordinate height at the chosen place. The proof returns the new model and that place together. The shift chain, the admissible family, and the height lemma are cited by statement.

The constants are absorbed into the lifted function before the two selection steps, in [`model_parameters_le_lift`](../Edition/P/Consequences/P/PointSelectionAndModelHeightReduction.lean#L160-L262), applied at [`P.M51829 370-373`](../Edition/P/Consequences/P/PointSelectionAndModelHeightReduction.lean#L375-L378).

Every constant in the small height proof is built from $b=G(g)$ by sums, products and applications of $G$. The proof bounds each one by an iterate of $G$ at $g$, $g+k$ or $g+k+N(g')$.

The model degree bound sits below $G^{[13]}(g)$, the second scale below $G^{[17]}(g)$, and `constBound4` below $G^{[40]}(g+k)$. Each sum or product adds at most one iterate. That is the content of the three iterate lemmas the proof applies throughout.

All seven conclusions then follow from the lift. Ninety-nine iterates of $G$ sit below $G'$, and the [product in `A2`](../Edition/P/Consequences/P/PointSelectionAndModelHeightReduction.lean#L220-L232) needs one more step after `constBound4`, taking the count to forty-one. Two conclusions land at $G'(g)$, two at $G'(g+k)$, two below the parameter $g'$, and the last at $G'(g+k+N(g'))$. The iterate lemmas are cited by statement.

**Bounded degree model.** [`bounded_model_of_differential_model`](../Edition/P/Consequences/D/DifferentialModelBoundedness.lean#L60-L68) proves `BoundedModelOfDifferentialModel`. That statement takes a regular dual basis, the differential basis properties, and the homogeneous construction at a degree bound $n$.

It returns [`HasPlaneModelOfBoundedDegree n`](../Edition/P/Consequences/C/CurveSpecializationAndHeightReductions.lean#L112-L113): over a field of characteristic zero, every curve function field of genus at least two has a model with both degrees at most $n$ evaluated at the genus.

In the pipeline $n$ is the model degree bound, so the bound is $12g^3$ ([`P.M84528 246–247`](../Edition/P/Consequences/Q/QuantitativeBoundsAssemblyPart2.lean#L252-L253)).

The proof chooses the parameter first. Two independent basis elements exist since the genus is at least two. Their ratio is transcendental. If it were algebraic over the constant field, it would lie in that field, and the two elements would be dependent. A second basis at this parameter writes one basis element as a coefficient $s$ times the differential of the parameter.

Then $s$ and $t s$ are both regular differential coefficients, and $s$ is nonzero ([`exists_transcendental_regular_pair`](../Edition/P/Consequences/D/DifferentialModelBoundedness.lean#L29-L55)).

The homogeneous construction is then applied to this pair and to the basis elements, reindexed by the genus. It returns a polynomial $G$ and a second generator $y$ with `importedIsModel G t y` and both degrees bounded by $n(g)$.

In the pipeline the homogeneous construction is supplied by [`bounded_model_of_differential_basis`](../Edition/P/Consequences/P/PrimitiveCurveModelDegreeBounds.lean#L136-L146), applied to the regular dual basis and differential basis properties at [`P.M84528 246-247`](../Edition/P/Consequences/Q/QuantitativeBoundsAssemblyPart2.lean#L252-L253).

The proof uses the basis `𝓑.ω` to establish finite dimensionality over $k(t)$. The family $\sigma$ supplies the regular coefficients. A bound on the basis size gives $m+1\le2g$ for the genus $g$. The regular coefficients generate the whole field. A primitive element step then chooses an integer $e$ so that one weighted sum of the elements of $\sigma$, with weights $e^a$, is a second generator $y$. That weighted sum is still a regular differential coefficient, since each term is a scalar multiple of one.

The model polynomial comes from a primitive model construction applied to $t$ and $y$. Both degrees have the [same bound](../Edition/P/Consequences/P/PrimitiveCurveModelDegreeBounds.lean#L40-L45), $m(g+2m(g+1)+2(g+1))$. The weight parameter satisfies $e\le gm^2$. The [two estimates](../Edition/P/Consequences/P/PrimitiveCurveModelDegreeBounds.lean#L125-L134) use $m+1\le2g$ to put each bound at most $12g^3$. The field generation, primitive element and primitive model steps are cited by statement.

**Bounded degree height bound.** This is the last pipeline input. It does not come from the curve pipeline itself. The starting determinant estimate gives the degree bound statement at $G_9$, as the first component of the combined arithmetic bounds ([`combined_bounds_at_height_threshold`](../Edition/P/Arithmetic/C/CombinedBoundsAtHeightThreshold.lean#L11-L12)).

One jump then converts it. [`height_bound_implications_of_lift`](../Edition/P/Consequences/H/HeightBoundLiftImplicationsPart2.lean#L18-L20) takes an iterated lift of length one and returns two implications. The second sends the degree bound statement at $G$ to the bounded degree dense height bound at the lifted function. Its proof is the dense height bound derivation traced above.

In that derivation the bounded degree branch assumes $[F:\mathbb Q]\le r$. It sets the error to $L_F/(r+1)+G'(r)$.

The conversion is packaged as `first` in [`uniform_bounds_of_jump_seven`](../Edition/P/Arithmetic/E/ExplicitUniformCurveAndPointBounds.lean#L90-L104). For every $n\ge1$ it gives the bounded degree bound at $J^{[n]}(G)$, by applying the second implication to the lift from $G$ to $J^{[n]}(G)$. Both pipeline calls use `first 1` at $G_{10}$. The first yields `c₆` at $G_{15}$ and the second yields `hPointAndZeroCounts` at $G_{16}$.

Inside the assembly the bound is only weakened to larger growth functions, by [`bounds_mono_of_le`](../Edition/P/Consequences/C/CurveBoundMonotonicityAndAssembly.lean#L177-L183). A pointwise larger function gives a larger threshold and a larger error, so the same dense set works. The determinant estimate behind the degree bound statement is cited by statement.

## The constants of `P.M20793`, in one table

The global constants below ($a,q,c_k,r,e,c,M,\Lambda_{\max}$) are defined at [`P.M20793 108–126`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L114-L132); the local constants $m,\Lambda_0,H,E_1$ are set inside `encard_bound_of_discriminant_estimate` at [`P.M20793 173–181`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L179-L187) (with $\Lambda_0$ also set at [`P.M20793 276–278`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L282-L284) in `parameter_image_bound_over_adjoin`).
Here $n=12g^3$, $k=[E:\mathbb Q]$ for the group field $E$, and $h=h_{P_E}$.

| Symbol | Definition | Role |
|---|---|---|
| $a$ | $G(n)$ | height multiplier in $\Lambda_0$ and in the companion-place bound |
| $q$ | $4(a+2)^2$ | auxiliary parameter in `SmallModelAndPointExistence`; gives the saving $H/(q+1)$ |
| $c_k$ | $G(k)$ | discriminant rate for degree-$k$ fields |
| $r$ | $G(n+q+k)+4(a+2)ac_k$ | complexity parameter; $k\le r$, $G(n+q)\le r$, $4(a+2)ac_k\le r$ |
| $e$ | $G(r)$ | additive part of the error $m$ |
| $c$ | $G(n+q)$ | constant term of $E_1$ |
| $m$ | $\max\{0,L_E/(r+1)+e\}$ | error fed to the two `P.M25834` estimates |
| $\Lambda_0$ | $a(1+h+m)$ | large/small threshold for $s_0(O')$ |
| $M$ | $1+2(ae+(a+2)(ae+c)+a+1)$ | bound for $h+\sigma$ in the large-`Small` case |
| $\Lambda_{\max}$ | $a(1+c_k)(1+M)+ae$ | bound for $\Lambda_0$, hence for $h(t_{0,O'})$ on `Small` |
| $H$ | $\Lambda_0+h$ | height bound for $t_0$ on `Small` in the small-model application |
| $E_1$ | $H/(q+1)+am+c$ | height bound for the second model $P'$ |

The inequalities $k\le r$, $G(n)\le r$ and $c=G(n+q)\le r$ are not extra hypotheses.
They follow from the definition of $r$, from $x\le G(x)$ for `Good G`,
and from monotonicity of $G$ ([`P.M20793 168–171`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L174-L177)
and [`P.M20793 268–271`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L274-L277)).
Each is used exactly where a hypothesis of a `P.M25834` specification requires it:
$k\le r$ is the bounded-degree predicate $Q(r,k)$;
$G(n)\le r$ is the hypothesis $G(g)\le g'$ in `LargeHeightPointCountBound`;
and $G(n+q)\le r$ is the hypothesis $G(g+k_{\mathrm{aux}})\le g'$ in `SmallModelAndPointExistence`.

## The two clauses of the discriminant bound, side by side

[`DiscriminantAndHeightCountBound`](../Edition/P/Consequences/U/UniformCurvePointCountSpecifications.lean#L30-L33)
(`P.M78596 23–26`) packages two different finiteness statements under one name.
Confusing them makes the grouping argument look circular, so it is worth separating them.

1. **Discriminant from generators.**
   If $T$ generates a number field $F$ over $\mathbb Q$ and $h(x)\le H$ for all $x\in T$,
   with $H\ge0$, then $\log|\operatorname{disc}F|\le G([F:\mathbb Q])(1+H)$.
   In `P.M20793` this is applied once per degree group, in the field $E$,
   to the preimage of $T(O_0)$, with $H=h_{P_0}+\sigma$.
   The output is the estimate $L_E\le G(k)(1+h+\sigma)$ used to define $m$.
2. **Northcott count.**
   For $H\in\mathbb N$, the set $\{x\in F:h(x)\le H\}$ has cardinality at most $G([F:\mathbb Q]+H)$.
   In `P.M20793` this is applied once per group, after the height comparison,
   to count the possible values $t_{0,O'}$ for $O'\in\mathrm{Small}$,
   with $H=\Lambda_{\max}$ (a natural number) and the bound sharpened to $G(k+\Lambda_{\max})$.

The first clause is used with a **real** height bound $H=h+\sigma$.
The second is used with a **natural** height bound $\Lambda_{\max}$.
The two bounds are different. At the counting step Lean casts $\Lambda_{\max}$
to a real number and proves
$\{t_{0,O'}:O'\in\mathrm{Small}\}\subseteq\{x\in E:h(x)\le\Lambda_{\max}\}$ at
[`P.M20793 220–224`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L226-L230).
Both clauses belong to the single hypothesis `hW` of
`explicit_curve_point_bound_reduction`, supplied in the pipeline by
`discriminant_and_northcott_bounds` via `DiscriminantNorthcottStatement`
([`DiscriminantNorthcottStatement`](../Edition/P/Consequences/U/UniformCurvePointCountSpecifications.lean#L35),
`P.M78596 28`).

## A worked degree tower, schematically

The following schematic is not a Lean example; it only makes the definitions concrete.
Suppose $[F:\mathbb Q]=3$ and $P_0$ has rational coefficients, so $Z\subseteq\mathbb Q$ and $h_{P_0}$ is computed over $\mathbb Q$.

* Places with $t_O,y_O\in\mathbb Q$ and small $s(O)$ generate $\Phi(O)=\bot\simeq\mathbb Q$,
  if no nonrational value has appeared at height $\le s(O)$.
  They lie in the group $k=1$, with $E=\bot\simeq\mathbb Q$ of degree $1$ and $\sigma$ the least such height (the $k=0$ summand in $\sum_{0\le k\le d}$ is vacuous).
* If a coordinate value is cubic, let $\tau$ be the least height $s(O)$ where
  this occurs. Then $\Phi(O)=F$ whenever $s(O)\ge\tau$, even if both
  coordinates of $O$ are rational. All places of height $\tau$ minimize $s$
  in the group $k=3$.
* A field of degree three has no quadratic subfield by the tower law.
  Thus $R_2$ is empty. Its actual image has size zero, though the uniform sum
  of upper bounds still includes the term for $k=2$.

In each group the discriminant charge is $G(k)(1+h+\sigma)$ for **that group's** minimum $\sigma$.
For $k=1$ the proof uses $L_{\mathbb Q}=0$. Once a cubic coordinate enters the
generating set, the discriminant used for the entire group is that of $F$.

## Edge cases, and what each hypothesis is for

* **Empty degree group.** If $R_k=\varnothing$, its $t$-image is empty and contributes $0$.
  The proof discharges this before choosing a minimizer
  ([`P.M20793 337–339`](../Edition/P/Consequences/E/ExplicitGrowthBoundForCurvePoints.lean#L343-L345)).
* **Infinite $S$.** `Set.exists_min_image` needs finiteness.
  This is why the grouping is proved for finite $S$ first and only afterwards transferred
  to all places by `image_encard_le_of_finite_subsets`.
  There is no claim that a global minimizer exists among all places.
* **No near-minimal model.** The inequality $h\le p+1$ for the second model $P'$
  is used to bound $1+h+\sigma$ by a multiple of itself plus constants.
  The construction bounds $p$ by $E_1$. Near-minimality at the same degree bound
  $n$ is what transfers this estimate back to $h$.
* **$[K:F(t)]=0$.** Excluded by `natDegree_pos` in `importedIsModel`.
  It is also what makes $K/F(t)$ finite-dimensional, which the fiber bound requires.
* **$t$ algebraic over $F$.** Excluded by `transcendental` in `importedIsModel`.
  The fiber specification assumes transcendence as a hypothesis, so it does not apply to algebraic $t$.
* **Genus $<2$.** The ratio argument producing a transcendental $s_2/s_1$ needs two independent
  regular differentials, and the descended genus must still be $\ge2$ for both
  `P.M25834` estimates to apply over $E$.
  Descent preserves the genus exactly, so $2\le g$ propagates from $F$ to $E$.
* **$r<[E:\mathbb Q]$.** The predicate $Q(r,k)\equiv(k\le r)$ would fail.
  The unrestricted estimate is a separate hypothesis with error $G(r+k)(1+L_E)$,
  which gives no small coefficient on $L_E$.
  The definition $r=G(n+q+k)+\cdots$ is designed to prevent this.
* **`Small` empty or small.** If $\#\mathrm{Small}\le G(n+q+e)$, the proof does not invoke
  the small-model estimate at all; the $t_0$-image is bounded by the cardinality directly.
  The strict inequality in `SmallModelAndPointExistence` is therefore matched exactly.
* **All of $Q$ exceptional.** If $Q\subseteq B$, the bound is already $\le G(n)\le$ the group charge.
  No descended place is needed.
* **$\Lambda_0=0$.** The proof only uses $\Lambda_0\ge0$:
  it is recorded as `mul_nonneg` of the cast of $a$ and $1+h+m\ge0$ at `P.M20793 179`.
  In fact `Good G` gives $a=G(n)\ge(n+2)^{n+2}\ge1$, so $\Lambda_0\ge1+h+m$ in all cases that occur;
  the height comparison does not rely on the stronger statement, only on nonnegativity.

## The nine exceptional sets in the large-height proof

For reference, the complement of the good places in `assemble_large_height_point_count`
is covered by the following nine sets
([`P.M50494 125–141`](../Edition/P/Consequences/L/LargeHeightPointCountAssembly.lean#L130-L146)).

1. `badPlaces`: at least one of $t,y_1$ fails to be integral at $O$, or $D$ does not preserve $O$.
   Bounded by $G(g_4)$ from `FunctionArithmeticAndValueBounds`.
2. Places with `residueValue` zero for some basis element $\omega_l$, including poles.
   Union over $m+1\le g_1$ indices, each $\le G(g_4)$.
3. Zero residue values of the dual basis elements. Same bound as (2).
4. Roots of the determinant polynomial $p=\det(\mathrm{table})$ evaluated at $t_O$.
   At most $(m+1)(2g_1)$ values of $t_O$, each fiber $\le2(m+1)$ by the fiber bound,
   total $\le4g_1^3$.
5. Zero residue values of $s_0$. Bounded by $G(g_4)$, since $s_0\ne0$ is degree-compatible.
6. `heightBad`: $h(t_O)>G(g_4)(1+H_4+h(r_O))$.
   Bounded by $G(g_4)$ from the height-comparison clause, using $Dr\ne0$.
7. $C(y_1)$: $h(y_{1,O})>G(g_4)(1+H_4+h(t_O))$.
8. $C(t_0)$: the analogous set for the original generator $t_0$.
9. $C(y_0)$: the analogous set for the original generator $y_0$.

Sets (7)–(9) are bounded by the same height-comparison clause with $(a,b)=(t,y_1)$, $(t,t_0)$, $(t,y_0)$,
using $Dt=1\ne0$ and degree-compatibility of all three functions.
Summing the nine bounds and using $m+1\le g_1$ gives the stated
$\beta=G(g_4)(6+2g_1)+4g_1^3$ ([`P.M50494 151–161`](../Edition/P/Consequences/L/LargeHeightPointCountAssembly.lean#L156-L166)).

## What the fiber bound does not do

It is easy to over-read the step from values to places, so three non-claims are worth recording.

* It does **not** bound the possible $y_O$ for a fixed $t_O$ separately.
  The proof counts places with $t_O=c$ directly via the specification,
  without separating the possible $y_O$ values or specializing the equation $P(c,Y)=0$.
* It does **not** require $c$ to be attained.
  If the fiber is empty, its cardinality $0$ satisfies the bound trivially; the covering sum is over the attained values in $V$ only.
* It does **not** distinguish poles.
  A pole of $t$ has $t_O=0$ by convention and is counted in the fiber over $0$.
  The same convention is used in the definition of $s(O)$, so poles are never treated as places of infinite height in this argument.

## Dependency summary

In text form, the logical flow for one degree group is:

1. `finite_parameter_image_bound` chooses the group field $E$ and its minimizer height $\sigma$.
2. `parameter_image_bound_over_adjoin` descends $P_0$ and uses the supplied field $K_0/E$ to match coordinate values outside $B$.
3. `DiscriminantAndHeightCountBound` clause 1 bounds $L_E$ by $G(k)(1+h+\sigma)$.
4. `LargeHeightPointCountBound` bounds the descended places with $s_0(O')>\Lambda_0$.
5. `encard_bound_of_discriminant_estimate` bounds the rest:
   trivially by cardinality, or via `SmallModelAndPointExistence` plus clause 2.
6. `explicit_curve_point_bound_reduction` sums over $k$, transfers from finite sets to all places,
   multiplies by the fiber bound $2n$, and collapses the iterate count to $G^{[99]}(g+d)\le G'(g+d)$.

The deep estimates (`DiscriminantAndHeightCountBound`, `NumberFieldDescentModel`,
`LargeHeightPointCountBound`, `SmallModelAndPointExistence`, `BoundedDegreeDenseHeightBound`,
`PlaceResidueProperties`, `HasPlaneModelOfBoundedDegree`) are consumed as hypotheses of
`explicit_curve_point_bound_reduction`; `P.M20793` itself proves the grouping, model-height transfer, case split,
finite-to-all transfer, and fiber-covering assembly (`encard_bound_of_discriminant_estimate`,
`parameter_image_bound_over_adjoin`, `finite_parameter_image_bound`,
`explicit_curve_point_bound_reduction`) together with the height algebra
(`height_add_sigma_explicit_bound`, `scaled_ratio_mul_le`, `max_zero_div_add_le`,
`coordinate_height_le_of_sum_bound`) and the growth bookkeeping
(`subfield_count_le_iterate_twenty_eight`, `subfield_count_sum_mul_le_iterate`).
The arguments above trace the residue, discriminant, Northcott, descent,
large-height, small-model, Gaussian filtration and bounded-degree inputs.

To inspect the field grouping, locate [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) part 8 with the [source inventory](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-08 P.M20793
python3 scripts/inventory.py --read . project-08 P.M20793 | cat -n | sed -n '317,362p'
```
