# Effective Mordell and the two meanings of genus

Why can a height theorem stated using valuations be applied to a curve whose genus is defined by differentials? The key is to compute the dimension of **one space of functions in two ways**. That comparison is the geometric half of this theorem. The arithmetic half bounds the coordinates of a point on a plane equation.

This guide follows project 03 of the Alpöge–Anonymous–Claude source. The [reading edition](../EntryPoints/project-03/EffectiveMordell.lean#L34-L52) names the two inputs and the deduction from them. The references below trace their proofs in the source. They do not constitute a new Lean build or an independent verification.

## What is bounded

Fix a number field $K$ of degree $d$, an embedding into $k=\overline{\mathbb Q}$, and $G\in K[X,Y]$ of total degree at most $\delta$. Write $h(z)=\mathrm{logHeight}_1(z)/d$ and suppose $h(G_m)\le H$ for each coefficient. Under the genus condition below, for every $P\in K^2$ with $G(P)=0$ and each $j\in\{0,1\}$, the conclusion is

$$
h(P_j)\le (15\delta d)^{2\cdot10^9 d}
(1+H+\log|\operatorname{disc}K|)+(15\delta d)^{4\cdot10^{16}d}.
$$

See `Statements.EffectiveMordell 15` and `Statements.EffectiveMordell 47–52`. The theorem concerns points on the specified affine equation. It does not supply an algorithm for finding such an equation from an abstract curve.

The actual `Statement` is a conjunction (`Statements.EffectiveMordell 101–107`). Its first part assumes `HasLargeHeight`, which encodes the following function-field condition. Its second part, `PlaneGenus`, proves the equivalence with a geometric condition. The corollary `JointStatement` uses the geometric hypothesis directly (`Statements.EffectiveMordell 109–119`).

Both conditions require $G$ to be irreducible after mapping its coefficients into $k$. Both ask for $x,y$ in a function field $L=k(x,y)$ with $x$ transcendental over $k$ and $G(x,y)=0$. These generators are distinct in role from the coordinates of $P$.

* **Divisors.** A place is a surjective discrete valuation trivial on $k^\times$. For a divisor $D$, let $\mathcal L(D)$ be the span of the functions $f$ with $\operatorname{ord}_v(f)\ge-D_v$ at every place. The condition asks for $g\ge2$ such that for every $D$ of sufficiently large degree, $\dim_k\mathcal L(D)+g=\deg D+1$. Lean writes the bound in multiplicative notation as `v.1 f ≤ WithZero.exp (D v)` (`Statements.EffectiveMordell 29–37`).
* **Differentials.** Here $L=k(C)$ for a smooth, proper, geometrically integral curve over $k$. For each point $q$ take the subspace of $\Omega_{L/k}$ spanned by $c\,du$ for $c,u$ in the image of the local ring at $q$. The intersection over all $q$ must have dimension at least two (`Statements.EffectiveMordell 62–77` and `Statements.EffectiveMordell 83–91, 102`). Smoothness is required of $C$. The plane equation itself may have singularities.

## Obtaining a smooth model

Start with the divisor condition. If $y$ were transcendental over $k(x)$, then $x,y$ would be algebraically independent, contradicting the nonzero relation $G(x,y)=0$. Thus $L/k(x)$ is finite. Also every element algebraic over $k$ lies in $k$ because $k$ is algebraically closed. These are exactly the two requirements in `P.M78056 12–14`. See `P.M59770 16–32` and `P.M59770 34–40`.

The model existence theorem `w101694`, exported at `P.M38697 181–189`, returns a curve $C$ and a $k$-isomorphism $e:k(C)\simeq L$ (`P.M78056 38–39`). To see how the curve arises, read `P.M65584 9–17` with its two inputs.

1. For a transcendental parameter $\varphi$, take the integral closures of $k[\varphi]$ and $k[\varphi^{-1}]$ inside $L$ (`P.M12134 14`). Their spectra are the two open charts in `P.M89778 10–21`. The pullback condition describes their intersection.
2. The second input identifies the resulting scheme with a smooth curve and recovers its function field (`P.M89778 87–89`). The assembly of these inputs is visible at `P.M65371 265–282`, where `s.w238089` is the theorem assigned in `P.M38697 176`.

The new coordinates are $e^{-1}(x),e^{-1}(y)$. Mapping the generated subfield proves that they still generate. Composing evaluation with $e$ proves that they satisfy the same polynomial (`P.M59770 40–51`).

## Why the genus agrees

The intermediate statement about a curve in `P.M78056 26–28` includes `w782387`, defined in `P.M37681 13–18`. For a nonconstant $\varphi$ put $r=[L:k(\varphi)]$. Let $V_m$ be the span of $f$ such that

* $f$ is integral over $k[\varphi]$, and
* $f/\varphi^m$ is integral over $k[\varphi^{-1}]$.

The statement gives $\dim_k V_m+g_C=mr+1$ for all sufficiently large $m$, with $g_C$ the dimension of the space of regular differentials. This dimension formula is an input to the comparison.

The calculation in `P.M07611 14–46` explains why it suffices.

1. Take $D_m=m(\varphi)_\infty$, with $(\varphi)_\infty$ the pole divisor counted with multiplicity. Then $\deg D_m=mr$. Choose $m$ large enough for both formulas (`P.M07611 17–22`).
2. In multiplicative notation the bound at a place is $v(f)\le\max(1,v(\varphi))^m$. Where $\varphi$ is regular this requires $f$ to be regular. At a pole it requires $f/\varphi^m$ to be regular. Lines `P.M07611 23–33` translate the inequality, and `P.M07611 34–42` use the valuation criterion for the two integrality conditions to identify $V_m=\mathcal L(D_m)$.
3. The two dimensions are now identical, and the right sides both equal $mr+1$. Subtraction gives equality of the genera. The uniqueness lemma `P.M09545 154–164` also shows that two divisor definitions agree by testing one divisor above both thresholds.

In the forward direction the proof transports the dimension formula along $e$ and identifies the given $g$ with $g_C$. In reverse it takes the function field of $C$ itself and uses the divisor formula at its identified genus (`P.M59770 40–55`). The change from the public span definition to the internal submodule is in `P.M59770 10–14`. The final application of this equivalence is `P.M01366 11`.

### Why the proof uses the inverse map

<!-- passage-translation:start -->
In project-03 the two genus calculations meet in the **original field**
$\Omega=L$. In [the forward implication](../Edition/P/Curves/P/PlaneGenusViaSmoothModels.lean#L40-L50)
(`w246724`, `P.M59770 34–44`), the hypothesis `gen` already gives the
divisor formula on $\Omega$ at genus $g$. The curve $C$ comes with
$e:k(C)\simeq\Omega$ and [the two-chart dimension formula](../Edition/P/Curves/C/CurveFunctionFieldDictionary.lean#L32-L34)
on $k(C)$ at genus $g_C$ (`P.M78056 26–28`).

The [first clause of transport](../Edition/P/Curves/F/FunctionFieldValuationsAndGenusCriteria.lean#L156-L157)
(`v652689`, `P.M12134 150–151`) takes an isomorphism $K\to K'$ and a
formula on $K'$ and returns the formula on $K$. Hence line 41 uses
`e.symm` to obtain the chart formula on $\Omega$ at $g_C$. Line 42
extracts the one-variable function field hypothesis from it.

Write $g_{\rm div}(\Omega)$ for the genus chosen using divisors.
The last component at line 44 now reads

$$
2\le g=g_{\rm div}(\Omega)=g_C.
$$

* [`plane_model_genus_iff`](../Edition/P/Curves/P/PlaneGenusViaSmoothModels.lean#L16-L20)
  (`w141246`, `P.M59770 10–14`) rewrites the span in `gen` using
  `span_eq`. The functions satisfying the valuation bounds already form
  a submodule. [Uniqueness](../Edition/P/AdditionalResults/F/FunctionFieldGenusAndDivisorSpaces.lean#L163-L169)
  (`P.M09545 158–164`) then gives the first equality.
* [The chart comparison](../Edition/P/Curves/S/ShafarevichReductionToGeometricData.lean#L17-L52)
  (`w123913` and `w985665`, `P.M07611 11–46`) gives the second equality
  from the transported formula.

[Lines 45–55](../Edition/P/Curves/P/PlaneGenusViaSmoothModels.lean#L51-L61)
of `P.M59770` finish the coordinate check and the converse. Surjectivity
of $e^{-1}$ shows that $e^{-1}x,e^{-1}y$ generate $k(C)$. Applying $e$
to the polynomial evaluated there gives $G(x,y)=0$, so injectivity gives
the new relation. In reverse, take $\Omega=k(C)$ from the start and
rewrite the divisor genus by the same chart comparison.
<!-- passage-translation:end -->

### A genus-two example with one pole

To see why the pole **multiplicity** matters, take $y^2=x^5-1$ over
$k=\overline{\mathbb Q}$ and choose $\varphi=x$. Here $r=2$ since
$x^5-1$ has simple roots and cannot be a square in $k(x)$.
We can compute [`polePowerSpace`](../Edition/P/GeometricBounds/F/FunctionFieldDifferentialBounds.lean#L19-L20)
from its two integrality tests (`P.M37681 13–14`) and read the genus from
[the dimension formula](../Edition/P/GeometricBounds/F/FunctionFieldDifferentialBounds.lean#L22-L24)
(`P.M37681 16–18`).

On the second chart put $u=1/x$ and $w=y/x^3$, so $w^2=u-u^6$.
Both charts are smooth since the polynomials on the right are squarefree.
Their coordinate rings are therefore integrally closed, and each is finite
over its parameter ring. The first test says $f=A(x)+B(x)y$ for polynomials
$A,B$. The second asks that

$$
f/x^m=u^m A(1/u)+u^{m-3}B(1/u)w
$$

belong to $k[u]\oplus k[u]w$. For $m\ge3$ this gives exactly
$\deg A\le m$ and $\deg B\le m-3$. At $m=3$ a basis is
$1,x,x^2,x^3,y$.

Now read the same bounds from the divisor. Above $u=0$ there is a single
point $P$, with local parameter $w$. Since $w^2=u(1-u^5)$, the order of
$u$ is two. Thus $x$ and $y$ have pole orders two and five, respectively,
and $D_m=2mP$. The monomials $x^i$ and $x^j y$ have orders of pole
$2i$ and $2j+5$. Their different parities prevent cancellation, so the
cutoff $2m$ gives exactly the same basis as the two chart tests.

For every $m\ge3$ the dimension is $(m+1)+(m-2)=2m-1$. Comparing with
$2m+1-g$ gives $g=2$. This is why
[`genus_eq_of_has_genus`](../Edition/P/Curves/S/ShafarevichReductionToGeometricData.lean#L20-L52) (`P.M07611 14–46`)
can compare the genera using just the divisors $m(\varphi)_\infty$ once
both eventual dimension formulas are available. Its hypothesis covers every
nonconstant parameter, but the comparison needs only one.

## How the arithmetic bound uses the genus

The [plane curve guide](MordellPlaneCurves.md) develops the related project 11 argument. In project 03, `P.M12426 8–11` assembles the change of model. Its precise output is `P.M24014 118–123`. The key condition on a covering parameter $t$ of degree $N$ and a generator $s$ appears at `P.M24014 18–22` and `P.M24014 76–79`. The poles of $t$ are simple. At a finite ramification point of index $e$, $ds/dt$ has pole order $e-1$.

The divisor $\operatorname{div}(dt)+2(t)_\infty$ has degree $2g-2+2N>2N$ and is supported over finite branch values (`P.M02308 60–87`). Adding a suitable integer to $ds/dt$ prevents zeroes on other sheets from cancelling these poles in the norm (`P.M02308 128–146`). Summing the resulting divisibility bounds forces every denominator of the norm to have degree greater than $2N$ (`P.M02308 248–255`). This is the strict margin that enters the common-divisor condition of `P.M40876 26–32`.

### Why the added integer cannot cancel a ramified pole

Write $x=l+ds/dt$ for the [derivation taking $t$ to $1$](../Edition/P/Arithmetic/P/PlaneModelHeightReductionFramework.lean#L18-L19).
There are two operations at a place $Q$. Lean uses `Q.ev` to evaluate a function
at $Q$ and `Q.1` for its multiplicative valuation, written $|·|_Q$ below.
We need the first to choose $l$ and the second to measure poles.

For every $b\in S$ there are at most $N$ places over $b$.
[Exclude the values](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L134-L143)
$-\operatorname{ev}_Q(ds/dt)$ at these places. This removes at most $|S|N$
choices from $0,\ldots,|S|N$, so some integer $l$ remains. If $|x|_Q<1$
over $S$, then $\operatorname{ev}_Q(ds/dt)=-l$, which would exclude $l$.
Thus [$x$ has no zero over $S$](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L145-L154).

Now let $e=\operatorname{ord}_Q(t-b)\ge2$. The hypotheses give
[$b\in S$ and $|ds/dt|_Q=\exp(e-1)>1$](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L97-L106).
Every constant $l$ has $|l|_Q\le1$. Since the two sizes differ, the
ultrametric inequality gives $|x|_Q=|ds/dt|_Q$. In particular
[$x\ne0$ and $\operatorname{ord}_Q(x)=-(e-1)$](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L155-L166)
for **every** choice of $l$ at such a place.

[When summing the orders in a fiber](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L193-L203),
each ramified place contributes $-(e-1)$. At an unramified place over
$S$ the chosen $l$ guarantees an order at most zero. This is all the
degree bound needs, since no positive term can offset a ramified pole.

The transformed polynomial $F(U,V,Z)$ has degree $2\le N\le\delta$ in $Z$ and weight $a=28\delta^9$. Write $\Sigma$ for the sum of its coefficient heights and the heights of the auxiliary data in `P.M24014 121`. Set $C_0=(\delta d+2)^{200}(H+1)$. Then $\Sigma\le C_0$. For each original coordinate, either $h(P_j)\le C_0$ already or there are $s_0,t_0\in K$ with $F(1,t_0,s_0)=0$ and

$$
h(P_j)\le(\delta+2)^6(H+1+h(t_0)).
$$

The second case uses the estimate with $Y=15aNd$ from `P.M92723 8–9` and `P.M97649 7–11`,

$$
h(t_0)\le Y^{16\cdot10^7d}(1+\Sigma+\log|\operatorname{disc}K|)
+Y^{31\cdot10^{14}d}.
$$

Its proof at `P.M73700 83–105` uses the contradiction in `P.M73700 38–62`. A height above the threshold produces integral coordinates. A prime and $d$ maps into Witt vectors force vanishing on a specified polynomial space (`P.M56484 123–138`). The local witnesses yield an element contradicting this vanishing.

Finally `P.M87023 9–33` proves $Y\le(15\delta d)^{10}$ and reserves powers for both height transfers. In particular $10(16\cdot10^7d)+402\le2\cdot10^9d$. The two cases finish at `P.M87023 45–50`. The public proof in `Statements.EffectiveMordellProved 13–23` uses this version of `w284285` in namespace `w439130.w180618`. A second theorem of the same short name at `P.M12426 13–17` belongs to a different namespace.

The final step in `Statements.EffectiveMordellDefinitions 25–45` translates the smooth curve structures and applies the geometric-to-divisor implication to the hypothesis of `JointStatement`. The bound stays unchanged.

## Unpacking the final assembly: nine free identifications, then two theorems

The bridge to the public statement preserves the definitions. [`definitions_eq`](../Edition/Statements/EffectiveMordellDefinitions.lean#L18-L28)
is a nine-fold conjunction proved by nine `rfl`s: `absoluteLogHeight = ht`,
`AlgebraicNumbers = AlgNumbers`, `Place = FunctionFieldPlace`, `Genus = Genus2`,
`HasLargeHeight = IrreducibleWithGenusAtLeastTwo`, `Plane = GenusTwoOrMoreCoordinateBound`, and
`formsOn = formsOn2`, `constants = constants2`, `localRing = localRing2`. No height, place, or
genus changes meaning in transit. Only the structure carrying a smooth curve is renamed, by
[`toProofSmoothCurve`/`toStatementSmoothCurve`](../Edition/Statements/EffectiveMordellDefinitions.lean#L30-L39),
which rebuild `SmoothCurve` from the same `X`, `hom`, `smooth`, `proper`, `integral` fields with
`genus2 = genus` (`inverse`); [`model`](../Edition/Statements/EffectiveMordellDefinitions.lean#L42-L47)
then republishes the same `x, y` and the same four clauses under the renamed structure.

The two substantive inputs meet in [`target_matches`](../Edition/Statements/EffectiveMordellProved.lean#L20-L30):
`Statement` (= `Plane ∧ PlaneGenus`, [`Statements/EffectiveMordell`](../Edition/Statements/EffectiveMordell.lean#L106-L107))
is identified by `and_congr` with the conjunction of the *types* of
`EffectiveMordell2.plane_curve_coordinate_height_bound` and `SmoothCurveData.plane_genus_comparison`.
The fully qualified names select these theorems unambiguously. The expression
`type_of%` extracts each theorem's statement.
`published_result` supplies those two theorems, and `row` derives `JointStatement` in one step:
`((h.2 _).2 hG)` sends the geometric hypothesis backwards through `PlaneGenus` to
`HasLargeHeight`, and `h.1` applies the plane bound
([`row`](../Edition/Statements/EffectiveMordellDefinitions.lean#L49-L50)). The genus half is
discharged in one line in [`ShafarevichFinalCorollaries`](../Edition/P/Curves/S/ShafarevichFinalCorollaries.lean#L12-L16):
`plane_genus_comparison := plane_genus_of_curve_comparison effective_height_results`.

## From the plane equation to a one-variable function field

[`function_field_of_plane_equation`](../Edition/P/Curves/P/PlaneGenusViaSmoothModels.lean#L22-L38)
proves $\Omega$ is one-variable from the data clauses alone, by contradiction. If $y$ were not
algebraic over $k⟮x⟯$, algebraic independence of $[x]$ (from transcendence of $x$) would promote
via `option_iff_transcendental` to independence of $[x,y]$; then `algebraicIndependent_iff`
applied to $G$ and $G(x,y)=0$ gives $G=0$, contradicting `ne : G ≠ 0` (supplied upstream from
irreducibility). Finiteness is
`adjoin.finiteDimensional` from integrality, and $k⟮x⟯⟮y⟯ = \top$ (by
`adjoin_simple_adjoin_simple`, transported along `restrictScalars`) identifies $\Omega$ with
$k⟮x⟯(y)$. The algebraically-closed-constants clause of
[`IsFunctionField2`](../Edition/P/Curves/C/CurveFunctionFieldDictionary.lean#L18-L25) is proved
inline: the minimal polynomial of an algebraic $a$ has degree one over the algebraically closed
$k$, so `minpoly.mem_range_of_degree_eq_one` puts $a$ in the range of the algebra map
([lines 43–45](../Edition/P/Curves/P/PlaneGenusViaSmoothModels.lean#L43-L45)).

## The two-chart model: what is constructed, and what is bundled as an input

[`Auxiliary3`](../Edition/P/Curves/I/IntegralClosureModelsAndCurveGeometry.lean#L15-L26) is the
glued scheme made explicit: $X$ over $\operatorname{Spec}R$, open immersions $a,b$ from the spectra
of the integral closures of $R[\varphi]$ and $R[\varphi^{-1}]$ covering $X$ (`cover`), compatible
with the structure maps, with the spectrum of the join identified as their pullback over $X$ (`meet`).
[`IntegralClosureOverlap`](../Edition/P/Curves/I/IntegralClosureModelsAndCurveGeometry.lean#L73-L76)
says that for $\varphi\ne0$ the join is detected by clearing denominators — $f$ is in the join iff $\varphi^n f$ is in
the $\varphi$-chart for some $n$ — and the two maps from the spectrum of the join to the charts are open immersions.

The division of labour matters. [`ExistsPresentation`](../Edition/P/Curves/I/IntegralClosureModelsAndCurveGeometry.lean#L78-L84)
(nonemptiness of `Auxiliary3` for $\varphi\ne0$), separatedness, and
`ModelPropernessAndSmoothness` (proper under finiteness of the closures, smooth under smoothness
of the chart rings) are propositions defined here. In the assembly, separatedness is
an input. The presentation and model properties follow by applying
[`PresentationImplication` and `ModelPropertiesOfAuxiliaryBounds`](../Edition/P/Curves/C/CurveArithmeticDependencyAssembly.lean#L73-L74)
to the overlap and separatedness data.
The output [`SmoothCurveOfIntegralClosureModel`](../Edition/P/Curves/I/IntegralClosureModelsAndCurveGeometry.lean#L92-L94)
requires a perfect base $F$, `IsFunctionField2 F K`, a transcendental $\varphi$ and a
glued model over $F$. It produces a smooth proper geometrically
integral $C$ with $C.X \cong G.X$ over the base, $C.{\rm field}\simeq K$, and an affine pair cover.
[`CurveFromFunctionFieldStep`](../Edition/P/Curves/C/CurveArithmeticDependencyAssembly.lean#L81-L86)
chains `ExistsPresentation → SmoothCurveOfIntegralClosureModel → CurveFromFunctionField`, and the
bundled fields [`ExplicitBoundsAndTwoVarietyInputs`](../Edition/P/Curves/C/CurveArithmeticDependencyAssembly.lean#L177-L194)
export what is used later: `curveFieldComparison` (function field, regular differentials =
valuation-ring definition, Riemann–Roch genus formula, points $\simeq$ rational valuation rings),
`reduction_input`, `transport` (`AlgEquivInvariance`), and `standard`
(`IntegralClosureChartProperties`). The assembly's final tuple is built field by field from these
([lines 281–287](../Edition/P/Curves/C/CurveArithmeticDependencyAssembly.lean#L281-L287)). So
`T.reduction_input` in the comparison proof is a packaged hypothesis proved upstream, not a step
performed there.

The chart package [`IntegralClosureChartProperties`](../Edition/P/Curves/F/FunctionFieldValuationsAndGenusCriteria.lean#L72-L76)
applies to a perfect base field and transcendental $\varphi$. The two closures form a
covering affine pair. A valuation ring $W$ over $k$ contains the whole $\varphi$-chart
ring iff $\varphi\in W$. The join is the denominator-clearing union.
Membership in `polePowerSpace` $k\,\varphi\, m$ requires, for every such $W$, exactly the bound
$W.{\rm valuation}\,f \le \max(1, W.{\rm valuation}\,\varphi)^m$; and the quotient of the
$\varphi$-chart by multiplication by $\varphi$ has dimension $[K:k(\varphi)]$. The fourth clause
is the bridge in the genus comparison; the fifth gives the pole divisor its degree.

The assembly theorem
[`AuxiliaryParameterEstimates.top`](../Edition/P/Curves/C/CurveArithmeticDependencyAssembly.lean#L196-L287)
shows where three of these bundled inputs come from. Each is built from
named fields of the input record. The fields themselves stay hypotheses
at this level.

* The [curve and function field comparison](../Edition/P/Curves/C/CurveFunctionFieldDictionary.lean#L32-L34) is
  `words'`. It applies the field `semiabelianBasicExamples` to the genus
  and regular-forms data, the curve valuation properties, the statement
  that algebraic functions are constant, and the identification of points
  with places
  ([line 279](../Edition/P/Curves/C/CurveArithmeticDependencyAssembly.lean#L279)).
  The implication it uses is
  [`CurveFieldPropertiesOfSections`](../Edition/P/Curves/C/CurveArithmeticDependencyAssembly.lean#L79).
* The smooth model from a function field is `hModelInput6`. It applies
  `structureInput2` to the presentation of the glued model and to
  `hGroupInput`, the smooth curve built from the integral closure model
  ([line 281](../Edition/P/Curves/C/CurveArithmeticDependencyAssembly.lean#L281)).
  The presentation comes from the overlap field `matrixInput` through
  `globalMatrixApproximationBound`
  ([lines 271–272](../Edition/P/Curves/C/CurveArithmeticDependencyAssembly.lean#L271-L272)).
* Separatedness enters as the field `approximationInput`. It is read off
  directly and fed, with the overlap data, into `globalInput`, which
  supplies two [implications](../Edition/P/Curves/I/IntegralClosureModelsAndCurveGeometry.lean#L82-L84) for $\varphi\ne0$. Finiteness of both integral closures over their respective chart rings gives properness. Smoothness of both closures over the base gives smoothness of the glued model
  ([lines 273–274](../Edition/P/Curves/C/CurveArithmeticDependencyAssembly.lean#L273-L274)).
  That output is one of the inputs to `hGroupInput`
  ([line 277](../Edition/P/Curves/C/CurveArithmeticDependencyAssembly.lean#L277)).
  The separatedness statement itself asks that every glued model from the
  two integral closures be separated over the base
  ([`IntegralClosureModelSeparated`](../Edition/P/Curves/I/IntegralClosureModelsAndCurveGeometry.lean#L80)).

The final tuple places `words'` and `hModelInput6` in the `curveFieldComparison` and
`reduction_input` fields of the [exported record](../Edition/P/Curves/C/CurveArithmeticDependencyAssembly.lean#L177-L182). The distinct [genus comparison](../Edition/P/Arithmetic/A/ArithmeticCurveStatements.lean#L62-L63) is `hComparisonInput5`, [derived using `words'`](../Edition/P/Curves/C/CurveArithmeticDependencyAssembly.lean#L282) and passed to `pushout_input`. Separatedness does not appear
there because the proof uses it earlier to establish properness and smoothness
([lines 286–287](../Edition/P/Curves/C/CurveArithmeticDependencyAssembly.lean#L286-L287)).

## The genus comparison: a quantifier, a uniqueness lemma, and one large $m$

[`HasRiemannRochGenus`](../Edition/P/GeometricBounds/F/FunctionFieldDifferentialBounds.lean#L19-L24)
requires some $\varphi\notin k$ and, for every such $\varphi$, transcendence over $k$,
finiteness of $K/k(\varphi)$ and the eventual equality
$\dim_k V_m(\varphi) + g = m\,[K:k(\varphi)] + 1$, where
[`polePowerSpace`](../Edition/P/GeometricBounds/F/FunctionFieldDifferentialBounds.lean#L19-L20)
is the span of the $f$ integral over $k[\varphi]$ with $f/\varphi^m$ integral over
$k[\varphi^{-1}]$. The divisor-side genus is the chosen witness of
[`Genus2`](../Edition/P/AdditionalResults/F/FunctionFieldPlacesDivisorsAndMorphisms.lean#L57-L66),
packaged as `genus2` (or $0$ if none exists). Uniqueness needs no Riemann–Roch:
[`Genus2.eq`](../Edition/P/AdditionalResults/F/FunctionFieldGenusAndDivisorSpaces.lean#L163-L169)
tests both thresholds at the single divisor $P\cdot\max(N,N')$ for one place $P$ and subtracts.

[`genus_eq_of_has_genus`](../Edition/P/Curves/S/ShafarevichReductionToGeometricData.lean#L20-L52)
identifies the genera using only one $\varphi$ and one large $m$, despite the universal
quantifier: (1) take $\varphi$ from the existential clause, intersect the eventual formula with
$m \ge N$ (`eventually_ge_atTop`), and extract one $m$
([lines 23–28](../Edition/P/Curves/S/ShafarevichReductionToGeometricData.lean#L23-L28));
(2) writing $D=(\operatorname{div}\varphi)^-$ for the pole divisor,
`degree_pole_divisor_eq_finrank` gives $\deg(mD) = mr$,
above the divisor threshold since $r > 0$; (3) the key equivalence
([lines 29–39](../Edition/P/Curves/S/ShafarevichReductionToGeometricData.lean#L29-L39)) rewrites
$P.{\rm valuation}\,f \le \max(1, P.{\rm valuation}\,\varphi)^m$ as
$P.1\,f \le \exp\big((mD)(P)\big)$. The exponent is $m\max(0,-\operatorname{ord}_P\varphi)$.
At a regular place the bound is $\exp(0)=1$. At a pole it is $(P.1\,\varphi)^m$.
The chart clause and `mem_riemann_roch_iff_valuation_le` therefore give
$V_m=\mathcal L(mD)$ ([lines 40–48](../Edition/P/Curves/S/ShafarevichReductionToGeometricData.lean#L40-L48)),
the trivial valuation $W=\top$ being discharged separately; (4) both formulas have right side
$mr+1$ at this divisor, so `omega` concludes ([lines 49–52](../Edition/P/Curves/S/ShafarevichReductionToGeometricData.lean#L49-L52)).
Finally [`plane_model_genus_iff`](../Edition/P/Curves/P/PlaneGenusViaSmoothModels.lean#L16-L20)
is the `span_eq` rewrite: the valuation-bound set is already the submodule `combinedStageValue`,
so the public span and internal submodule have equal finrank for every $D$. And
[`function_field_of_has_genus`](../Edition/P/Curves/S/ShafarevichReductionToGeometricData.lean#L17-L18)
turns a Riemann–Roch hypothesis into the transcendental-plus-finite chart input the comparison feeds on.

## The arithmetic data before any height is estimated

The height half works with [`SaturatedFiltration`](../Edition/P/Arithmetic/P/PlaneModelHeightReductionFramework.lean#L14-L31):
transcendental $t$ with $L/k⟮t⟯$ finite, a derivation $d$ with $dt=1$, covering degree
$N=[L:k⟮t⟯]$, places `Over` $b$ of index $e$ ($v(t-b)=\exp(-e)$). `SimplePolesOfT` says every pole
of $t$ is simple ($\operatorname{ord}_v t = -1$). `IsGoodGenerator s` requires: $s$ integral over
$k[t]$; $k⟮t,s⟯=L$; and at ramified places ($e\ge2$), $v(ds)=\exp(e-1)$ — a pole of order exactly
$e-1$, no cancellation. The iterated twisted derivative folds the operators
$u \mapsto (e{+}1)\rho\,du + (M{-}i)\,d\rho\,u$. At a place over a simple root of
$R$ with ramification index at most $N$, the filter with $\rho=R(t)$ sends
$v(w)\le\exp(M)$ to a value at most $1$ and preserves $v(w)$ when $v(w)\le 1$.

[`ImportedModel`](../Edition/P/Arithmetic/P/PlaneModelHeightReductionFramework.lean#L44-L56)
carries the descent data: monic $g$ of degree $\le\delta$ with
$(g.{\rm coeff}\,i).\deg \le \delta(\deg g - i)$, $g \mid Bg' - C(\Delta)$
and $\Delta\ne0$. Over $K$, $R$ is separable and $\Delta\mid R^n$ for some $n$.
For $g,B,\Delta,R$, `Sized2` bounds both degrees by $2\delta^3$ and
$\log\max(1,\operatorname{house}(c))$ by $\Lambda$ for every coefficient $c$.
[`ForGenericSequence`](../Edition/P/Arithmetic/P/PlaneModelHeightReductionFramework.lean#L58-L60)
ties it to the covering: $g(t,y)=0$, $k⟮t,y⟯=L$, $\deg g = N$.

[`BoundedPlaneModelExists`](../Edition/P/Arithmetic/P/PlaneModelHeightReductionFramework.lean#L94-L99)
takes a plane equation of degree at most $\delta$ with coefficient heights at most $H$,
irreducible of genus at least two after base change to the algebraic numbers. It gives
one such model with $\Lambda=(\delta d+2)^{14}(H+1)$ and a generic presentation with
simple poles of $t$ and genus at least two. For each $K$-point $P$ and each $j$, either
$h(P_j) \le (\delta+2)^6(H+1)$, or there is a point $(t_0,y_0)$ on $g$ over $K$ with
$h(P_j) \le (\delta+2)^6\big(H+1+h(t_0)\big)$. The rest of the proof replaces $g$ by a weighted
equation whose parameter is height-bounded. [`BoundedAdaptedGeneratorExists`](../Edition/P/Arithmetic/P/PlaneModelHeightReductionFramework.lean#L101-L112)
gives a numerator $A$ with `Sized2` bounds $m=14\delta^8$ and $L=(\delta+2)^{12}(\Lambda+1)$, making
$s = {\rm ev}\,A/{\rm ev}\,\Delta^{2\delta^5+1}$ a good generator via the twisted-derivative
filter (`BoundedFilterNumerator`). [`BoundedIntegralGeneratorEquation`](../Edition/P/Arithmetic/P/PlaneModelHeightReductionFramework.lean#L114-L122)
then gives the weighted relation of $s$: weight $2\delta m$ ($m=14\delta^8$, hence eventually
$28\delta^9$), coefficient-height sum $\le (m+\delta+2)^{14}(L+\Lambda+1)$, and the alternative
$h(t_0) \le \Lambda+1$ or a $K$-point of the weighted equation over $t_0$; the first alternative is
absorbed since $\Lambda$ is polynomial in $H$.

## The weighted equation and the norm condition it must satisfy

[`WeightedMonicForm`](../Edition/P/Arithmetic/N/NumberFieldCurveHeightStatements.lean#L19-L23)
requires $G$ monic of degree $N$ with $i$-th coefficient homogeneous of degree $a(N-i)$.
[`WeightedCurveData`](../Edition/P/Arithmetic/N/NumberFieldCurveHeightStatements.lean#L32-L39)
adds $1\le a$, $2\le N$, $\lambda$ homogeneous of degree $a-1$, geometric irreducibility, and the
crucial `R`: any common divisor $h$ of ${\rm norm}(G')$ and
${\rm norm}(\alpha G_{X_0} + \beta G_{X_1} + \lambda G')$ satisfies
$h.{\rm totalDegree} + 2N < aN(N-1)$. Thus the gap in degrees must exceed $2N$.
[`DehomogenizedEquationBounds`](../Edition/P/Arithmetic/P/PlaneModelHeightReductionFramework.lean#L87-L92)
produces exactly this with $(\alpha,\beta,\lambda) = (0,-1,lX_0^{a-1})$ from the norm-denominator
bound $\deg B > 2N$. [`HomogeneousPlaneModelReduction`](../Edition/P/Arithmetic/P/PlaneModelHeightReductionFramework.lean#L124-L131)
takes six inputs to give the last conclusion in `BoundedPlaneModelExists → RamifiedPlaceUniformizerRepresentation →
BoundedAdaptedGeneratorExists → BoundedIntegralGeneratorEquation →
ShiftedDerivativeNormDenominatorBound → DehomogenizedEquationBounds →
BoundedHomogeneousPlaneModelExists`, with weight $28\delta^9$, $N\le\delta$, total
$\Sigma_{G'}+h(\alpha)+h(\beta)+\Sigma_\lambda\le(\delta d+2)^{200}(H+1)$. It is assembled in that order in
[`bounded_polynomial_data_reduction`](../Edition/P/Arithmetic/E/EffectiveMordellAssemblyPart2.lean#L14-L19),
`adapted_generator_reduction` receiving the finite-place bounds, local derivative estimate,
`pole_clearing_from_local_derivative`, ramified-place representation, and iterated-derivative bound.

## Finishing the norm-denominator estimate: from orders to a degree inequality

The divisor is $R = {\rm div}(dt) + 2(t)_\infty$
([`set R`](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L66-L76)), of degree
$2g-2+2N$ ([lines 91–96](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L91-L96)):
$2g-2$ from `degree_and_dimension_differentialDivisor`, $2N$ from
`degree_pole_divisor_eq_finrank`, with $g$ identified with `genus2` by `Genus2.eq`. Locally,
$R\,Q = 0$ at poles of $t$ (simplicity) and $R\,Q = e-1$ over finite $b$ with
$e=\operatorname{ord}_Q(t-b)>0$ ([`hOrderPosAux`](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L77-L90));
so $R$ is supported over the finite branch values $S$, with margin $2g-2\ge2$ over $2N$.

Push $R$ to $k⟮t⟯$: the pushforward is the fiber sum
([`push_apply_eq_sum_fiber`](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L18-L25)),
nonnegative, supported on $\{P'_b : b\in S\}$ — a support point has a preimage with $R\,Q\ne0$,
hence $\operatorname{ord}_Q t \ge 0$ and $b = Q.{\rm ev}\,t \in S$
([lines 240–253](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L240-L253)).
Choose an integer $0\le l\le |S|N$ avoiding the negatives of the residues of $d(s)$
over $S$. Set $x=l+d(s)$. The order of the norm is the fiber sum, with
$\operatorname{ord}_Q x = -(e-1)$ at
ramified places, $\le 0$ at unramified places over $S$; hence
$\operatorname{ord}_{P'_b}({\rm norm}\,x) \le -({\rm push}\,R)(P'_b)$
([`hOrderLeNegPush`](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L193-L203)).
For $B\ne0$ with ${\rm norm}(x)B(t)=A(t)$, `pow_dvd_of_valuation_le` at $P'_b$ (where $y-b$ has order $1$,
lines 171–180 there) gives $(X-Cb)^{({\rm push}\,R)(P'_b)} \mid B$ for $b\in S$
([lines 222–234](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L222-L234)).
Distinct $b$ give coprime factors; [`sum_le_nat_degree_of_pow_sub_dvd`](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L27-L34)
bounds their exponent sum by $\deg B$, and since $b\mapsto P'_b$ is injective on $S$ and the
pushforward is supported on its image, the sum equals $\deg({\rm push}\,R)=\deg R$
(`degree_push`). The closing `omega` ([lines 254–261](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L254-L261))
is $\deg B \ge 2g-2+2N > 2N$ — precisely the norm-denominator hypothesis $2N < \deg B$ required
by `DehomogenizedEquationBounds` to conclude `WeightedCurveData` (including its clause `R`), with
the genus margin $2g-2>0$ giving strictness.

Three inputs in this estimate deserve a closer look.

The degree $2g-2$ comes from a residue functional.
[`exists_differential_canonical`](../Edition/P/AdditionalResults/R/ResidueSumDifferential.lean#L59-L95)
builds a linear functional on adeles as a finite sum of local residues.
The sum is finite because a residue vanishes wherever the divisor bound
does not exceed the differential divisor.
The functional vanishes on constant adeles by the residue theorem.
It vanishes on the space of adeles bounded by $D$ precisely when $D$ is below the differential
divisor.
One direction tests a single place with a uniformizer term whose residue
is $1$.
The other direction uses the same local vanishing.
So the differential divisor carries a differential in the sense of
[`IsDifferentialWithDivisor.is_canonical_divisor`](../Edition/P/AdditionalResults/R/RiemannRochViaAdeleDuality.lean#L250-L275),
which identifies the annihilator of the sum of bounded and constant adeles and reads off the
Riemann–Roch dimension formula for every divisor.
[`IsCanonicalDivisor.indexWeight`](../Edition/P/AdditionalResults/R/RiemannRochViaAdeleDuality.lean#L277-L284)
then evaluates that formula at the zero divisor and at the divisor itself.
Write $W$ for the differential divisor. The first evaluation gives $\ell(W)=g$. Substitution into $\ell(W)+g=\deg W+2$ gives $\deg W=2g-2$.
[`degree_and_dimension_differentialDivisor`](../Edition/P/AdditionalResults/C/CanonicalDifferentialDimensions.lean#L24-L27)
is only this packaging.

The root multiplicity bound is
[`pow_dvd_of_valuation_le`](../Edition/P/AdditionalResults/F/FiberSeparatorsAndDerivativeBounds.lean#L22-L52).
Write a nonzero polynomial $p$ as a power of $X-c$ times a factor not vanishing at $c$.
At a place where $y-c$ has valuation $\exp(-1)$, the factor prime to $X-c$
evaluates to a unit.
Its value at $c$ is a nonzero constant, so it has valuation $1$.
The correction term carries the factor $y-c$ and has valuation below $1$.
The ultrametric inequality then fixes the valuation of the whole evaluation.
It is $\exp(-r)$, where $r$ is the multiplicity of the root $c$.
A bound $\exp(-e)$ on that valuation therefore forces $e \le r$.
That inequality is the divisibility $(X-c)^e \mid p$.

The exponent sum bound is
[`sum_le_nat_degree_of_pow_sub_dvd`](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L27-L34).
Distinct linear factors are coprime, and powers of coprime factors stay
coprime.
So the product of all the powers $(X-b)^{k_b}$ divides the polynomial.
That product is monic, with degree the sum of the exponents.
A divisor of a nonzero polynomial has degree at most the degree of the
polynomial.
Hence the exponent sum is at most $\deg B$.

The pole divisor degree, the pushforward degree, and the genus
identification above remain cited by statement.

## The weighted height bound is a prime-selection contradiction

[`WeightedParameterHeightBound`](../Edition/P/Arithmetic/E/ExplicitCurveHeightStatements.lean#L12-L17)
bounds $h(t)$ at a point $(s,t)$ on `WeightedCurveData a N G α β λ` by
$A\big(1 + \Sigma_G + h(\alpha) + h(\beta) + \Sigma_\lambda + \log|{\rm disc}\,F|\big) + B$,
where the $\Sigma$'s are the coefficient-height sums
([`NumberFieldCurveHeightStatements`](../Edition/P/Arithmetic/N/NumberFieldCurveHeightStatements.lean#L51-L53)).
The proved linear-in-$d$ version is
[`WeightedHeightLinearDegreeExponents`](../Edition/P/Arithmetic/E/ExplicitCurveHeightStatementsPart3.lean#L14-L15),
$A=(15aNd)^{16\cdot10^7 d}$, $B=(15aNd)^{31\cdot10^{14} d}$ — not the $10^{13}d^3$/$10^{38}d^3$
statement in `ExplicitCurveHeightBound` ([lines 19–20](../Edition/P/Arithmetic/E/ExplicitCurveHeightStatementsPart3.lean#L19-L20)) — proved by
[`weighted_parameter_height_bound`](../Edition/P/Arithmetic/E/ExplicitCurveHeightProofsPart2.lean#L89-L111).

The proof assumes $h(t)$ exceeds the threshold and derives a contradiction from prime
selection. The auxiliary construction yields integer data $z,M$ ($M\ne0$, $J_0\le J$,
$h(M)\le kJ$); [`NumberFieldPrimeSelectionBound`](../Edition/P/Arithmetic/E/ExposureRuleSystemsAndValuations.lean#L136-L151)
returns a prime $p\nmid M$, $k<p$, $d$ Witt embeddings $\sigma_i$ with product the norm, and
vanishing of every null-space polynomial at the Witt point of $z$. The call to `explicit_coordinate_vanishing` uses
variables `ExtendedIndex2 (Fin 5 × Fin d) Unit 1` (cardinality $5d+5$), relations
`RelationIndex (Fin 2 × Fin d) Unit 1` ($2d+2$), distinguished
coordinate `Unit`. The proof of [`prime_selection_bound_holds`](../Edition/P/Arithmetic/E/ExplicitCurveHeightProofsPart2.lean#L22-L42)
passes first to `Fin 5 × Fin d` and `Fin 2 × Fin d`, then to `Fin 5` and `Fin 2`
by `number_field_vanishing_reduction`. The growth and selection indices and
the complexity block size determine $J_0$ and $Q$.
In [`base_supplement_of_selection`](../Edition/P/Arithmetic/E/ExplicitCurveHeightProofsPart2.lean#L44-L68)
the local witnesses at the $\sigma_i$ are turned by `single_witt_witness` into a nonvanishing
product pairing (`embedding_product_nonvanishing_holds`), while `hpBound` — the prime-selection
vanishing — says the same product is zero: `exact hPairingNe (hpBound hEmbed hEmbedBound)`.
[`growth_and_scale_bounds_of_index_bound`](../Edition/P/Arithmetic/E/ExplicitCurveHeightProofsPart2.lean#L70-L87)
then converts index bounds into the exponent bounds above (with $X=15aNd\ge30d$,
`ImportedBelow X 36 complexityBlockSize` from `block_size_and_card_bounds`); no further geometry enters.

## The final exponent arithmetic, and the two cases

[`transfer`](../Edition/P/Arithmetic/E/ExplicitCurveHeightProofsPart2.lean#L113-L121) isolates the
bookkeeping. Assume $X\ge2$ and $H,L,Y\ge0$. From $Y\le X^e$, $B\le X^f$, $S\le X^k(1+H)$, $T\le Y(1+S+L)+B$, $h\le X^k(1+H+T)$,
$e+2k+2\le e'$, $f+k\le f'$, conclude $h \le X^{e'}(1+H+L) + X^{f'}$ (applied with $T-B$ and
$h-X^kB$ to peel off the additive term). In
[`ImportedPlaneCurveHeightTheoremPart2`](../Edition/P/Arithmetic/I/ImportedPlaneCurveHeightTheoremPart2.lean#L15-L56),
with $X=15\delta d$, $a=28\delta^9$, $N\le\delta$: `hsize` gives
$15\cdot28\delta^9\cdot N\cdot d \le 420\delta^{10}d \le X^{10}$; `he`/`hf` are
$10(16\cdot10^7d)+402 \le 2\cdot10^9d$ and $10(31\cdot10^{14}d)+200 \le 4\cdot10^{16}d$ (sanity:
$1.6\cdot10^9\le2\cdot10^9$, $3.1\cdot10^{16}\le4\cdot10^{16}$; the $402=2\cdot200+2$ is the
$C_0$-power absorbed in the two transfers). The `rcases` cases are the disjunction of
`BoundedHomogeneousPlaneModelExists`: directly,
$h(P_j)\le(\delta d+2)^{200}(H+1)$ is dominated via `hc` and `le_add_of_nonneg_right`; otherwise
`hT` and the $(\delta+2)^6$ factor feed `transfer` via `hY`/`hB` with underlying weighted
exponents $e_0=16\cdot10^7d$, $f_0=31\cdot10^{14}d$ (hence transfer exponents $10e_0$, $10f_0$),
$k=200$. The inputs $2\le\delta$ (from $2\le N\le\delta$) and $1\le d$ give $X\ge2$ and
$\delta\le\delta d$, legitimating every `pow_le_pow` step. The output is
[`GenusTwoOrMoreCoordinateBound`](../Edition/P/Arithmetic/E/ExplicitCurveHeightStatementsPart3.lean#L29-L34),
i.e. `Plane` after the identifications of the first section.

To inspect the genus comparison, locate [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) part 4 using the [source inventory](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-03 P.M07611
python3 scripts/inventory.py --read . project-03 P.M07611 | cat -n | sed -n '14,46p'
```
