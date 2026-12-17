# Bombieri–Lang heights, from logarithmic forms to a search procedure

There are three kinds of output here. A point can have bounded height or satisfy a small polynomial relation. A large point can force the existence of a positive-dimensional model failing a general-type condition. Under a hyperbolicity hypothesis, a search procedure can return a numerical height bound.

`Statements.BombieriLangHeights 412–424` joins the following parts in this order. The three original statement files are byte-identical.

| Part and reading edition | Public predicate | Original theorem |
| --- | --- | --- |
| [C, project-05](../EntryPoints/project-05/BombieriLangHeightsC.lean#L62-L75) | `WithForms` | `w193599.w765667` |
| [A, project-04](../EntryPoints/project-04/BombieriLangHeightsA.lean#L169-L185) | `FromEquations` | `w623813.w765667` |
| [D, project-09](../EntryPoints/project-09/BombieriLangHeightsD.lean#L59-L69) | `ExplicitlyComputed` | `w349047.w765667` |

This guide traces the Alpöge–Anonymous–Claude originals. It is a source reading with inventory checks. No new compilation, independent verification of the underlying geometric estimates or execution of the search is claimed.

## With forms in project-05

Write $d=[F:\mathbb Q]$, $L_F=1+\log|\operatorname{disc}F|$ and use $h_F(y)$ for `logHeight y`. At size $g$, an integer polynomial is `Bounded` if its total degree is at most $g$ and its sum of absolute coefficients is at most $2^g$. A tuple is `Exceptional` if a nonzero such polynomial vanishes there. `Specialises x y` means that every integer polynomial relation at $x$ holds at $y$ (`Statements.BombieriLangHeights 13–26`).

The `Pair` at lines 68–83 has a characteristic-zero field $K$ generated over $\mathbb Q$ by nonzero coordinates $x_i$, with $x_0=1$, a basis $D_j$ of derivations, and homogeneous integer boundary polynomials $B_j$ of degrees $e_j$ with some $B_j(x)\ne0$. For multiplicative valuations set

$$
N_B(y)=\sum_{v:\,\forall j\,\exists b,\;v(B_j(y))<v(y_b)^{e_j}}\log Nv.
$$

Each qualifying place counts once. Here $Nv$ denotes the absolute norm of the prime ideal. The pair’s `truncCount` is $N_B/d$ (lines 107–110).

### The exact bound

`Statements.BombieriLangHeights 122–144, 156–164` selects $n$ algebraically independent coordinates $x_T$, with $n$ the size of the derivation basis. Each $x_i$ satisfies a bounded algebraic relation with $x_T$. The $r$ boundary polynomials are bounded and $M+r\le g$. For a tuple $u$ put $J(u)=\det(D_j(u_i)/u_i)$. Supply $n+1$ divisorial forms $f_i$ of level $m$ and twist zero with $m+n+1\le g$. The ratios $f_{i+1}/f_0$ are algebraically independent, and each $f_i/J(x_T)^m$ is a quotient of bounded polynomials in $x$ with nonzero denominator.

For every specialization $y$ in a number field, with $G(u)=\operatorname{ack}(17,u+5)$, either $y_T$ is exceptional at size $G(g)$ or

$$
\frac{h_F(y)}{d}\le G(g)\frac{N_B(y)}d+G(g+d)L_F.
$$

The application to [non-density](BombieriLangConjecture.md) uses a boundary with zero count.

### What makes a logarithmic form divisorial?

The second clause applies to any twist $k$. In `Statements.BombieriLangHeights 91–105`, `IsLogForm` writes $f/x_b^k$ locally on each chart as a sum of regular coefficients times products of $m$ logarithmic Jacobians. Each argument $u$ is nonzero. For every boundary equation, multiplying $u$ and $u^{-1}$ by a suitable power of that equation makes both regular locally.

The divisorial test asks for a **single** tuple $u$ with $J(u)\ne0$ and $f/(x_b^kJ(u)^m)\in O$ at the given valuation ring $O$ and chart with all $x_i/x_b\in O$. When a boundary equation is a unit there, all entries of $u$ must be units.

1. `P.M98187 13–43` puts the arguments of a finite family of local expressions into one list, adding $x_i/x_b$ and $1+x_i/x_b$. `P.M06974 11–41` uses these extra choices to ensure at least one admissible tuple.
2. Among admissible tuples choose one maximizing the multiplicative valuation of its determinant $J$. Every determinant occurring in the local expression, divided by $J$, belongs to $O$. A zero determinant gives zero. For a nonzero one the unit condition ensures it participated in the comparison.
3. Divide each of the $m$ factors by $J$. The local coefficients and the resulting products lie in $O$ (`P.M06974 43–79`). `P.M67226 10–11` and `P.M25194 26–34` apply the construction to a family of one form.

### Why the maximum determinant works

Use the **multiplicative** valuation $v$ of $O$. We have $v(0)=0$,
$x\in O$ exactly when $v(x)\le 1$, and $x$ is a unit in $O$ exactly
when $v(x)=1$. Thus a nonzero determinant $J$ with the largest valuation
is a useful denominator. Whenever $v(D)\le v(J)$ we get $D/J\in O$.

**Where does the first candidate come from?** Before choosing a chart,
`P.M98187 19–27` puts every argument $\mathcal C.u\,p\,a\,l\,i$ of every
local expression into a finite list $u$ of length $t$. It also includes
$x_i/x_b$ and $1+x_i/x_b$ for every pair $i,b$. The two parts of this
list supply the two coverage hypotheses of `w674203`.

Fix $O,b$ satisfying the divisorial test's hypotheses. The proof chooses
one local expression $p$ over $b$ whose scalar $s$, evaluated on this
chart, has $v(s)=1$ (`P.M06974 16–19`). A candidate selects $n$ entries
of $u$ using $I:\mathrm{Fin}\,n\to\mathrm{Fin}\,t$, where $n$ is `P.n`.
Its determinant must be nonzero. If some boundary equation $g_j$
evaluates to a unit, every selected entry must also be a unit.
The initial tuple $I_0$ meets the stronger condition that every entry
is a unit regardless of $g_j$. For each position $l$, a switch $e_l$
chooses between $x_{S_l}/x_b$ and $1+x_{S_l}/x_b$. Both are available
in the list (`P.M06974 20–38`).

**Why does one denominator work for the whole family?** The admissible
tuples form a finite nonempty set. Choose a tuple $I$ whose determinant
$J$ maximizes $v(J)$ (`P.M06974 39–43`). Consider any determinant
$D_{a,l}$ in the chosen expression $p$. If it vanishes, it cannot compete
in the maximum, but its quotient by $J$ is zero. Otherwise the first
part of the list supplies a tuple $I'$ with this determinant. When a
boundary equation is a unit, `w584784` uses $v(s)=1$ to show that its
entries are units. Now $I'$ is admissible, so $v(D_{a,l})\le v(J)$
and $D_{a,l}/J\in O$ (`P.M06974 49–63`).

The identity `𝒞.expand` has a factor $s$ on the left. Since $v(s)=1$,
we can cancel it (`P.M06974 44–47, 64–68`). Each product has $m$
factors, so dividing by $J^m$ gives one copy of $J$ under each factor.

$$
\frac{f_i}{x_b^k J^m}
= s^{-1} \sum_a c_{i,a}\prod_{l=1}^m \frac{D_{a,l}}{J}.
$$

The evaluated coefficients $c_{i,a}$ belong to $O$ by `w492101`, and
$s^{-1}$ is a unit (`P.M06974 69–79`). Only the coefficients depend
on $i$ on the right, so the same tuple works for every form.
`P.M67226 10–11` packages the result and `P.M25194 26–34` recovers
a single form by setting $N=1$ and taking component $0$.

### Why the point height can be isolated

`P.M54371 33–57` chooses integer polynomials $p_i$ representing the $f_i$ up to a common multiplier. Write $X=h_F(y)/d$, $Y=h_F((p_i(y))_i)/d$, $t=N_B(y)/d$ and $A=G_0(2g)$ for the intermediate bound function. Outside an exceptional relation the comparison gives $X\le A(1+Y)$.

`P.M93061 14–38` chooses $g'+1=2A$ for the next estimate. Outside a second exceptional relation it gives $Y\le mt+X/(2A)+R$, where $R$ is the error term. Substitution leaves only $X/2$ on the right. Thus

$$
X\le 2Am\,t+2A(1+R).
$$

The arithmetic is isolated at `P.M54371 13–20`. `P.M15044 51–57` enlarges the exceptional size and both coefficients using `P.M25194 24`. `Statements.BombieriLangHeightsProvedC 21–35` converts the pair records and combines the bound with the implication about forms.

## From equations in project-04

The seven clauses below use **unnormalized** `logHeight` and boundary counts. For the stated function $G$ their numerical bound has the form
$h_F(y)\le G(g)N_B(y)+G(g+d)L_F$, with the first term omitted in the indicated rows.

| Namespace and clause | $G(u)$ | Boundary term | Alternative to the height bound |
| --- | --- | --- | --- |
| Projective `Level` | $\operatorname{ack}(19,u+5)$ | yes | bounded relation |
| Projective `General` | $\operatorname{ack}(19,u+5)$ | omitted | bounded relation |
| Projective `Special` | $\operatorname{ack}(21,u+5)$ | omitted | a model failing general type |
| Projective `Hyperbolic` | $\operatorname{ack}(21,u+6)$ | omitted | none |
| Logarithmic `General` | $\operatorname{ack}(19,u+5)$ | yes | bounded relation |
| Logarithmic `Special` | $\operatorname{ack}(21,u+5)$ | yes | a model failing log general type |
| Logarithmic `Hyperbolic` | $\operatorname{ack}(21,u+5)$ | yes | none |

`Statements.BombieriLangHeights 176–209, 311–337, 349–376` gives the precise hypotheses. A `Site` consists of generating coordinates $x$ with $x_0=1$, a selected transcendence basis $x_T$ and its dual derivations. Other coordinates may be zero. `Size g` supplies bounded algebraic relations for all coordinates over $x_T$. For the level and logarithmic general clauses, boundary data have $M+r\le g$ and bounded homogeneous equations with at least one nonzero at $x$.

### Level, general type and the exceptional model

`Level` takes a positive $m\le g$ and $n+1$ sections of twist zero with independent ratios. `General` replaces explicit sections with a general-type hypothesis. The logarithmic version uses boundary equations of one degree and the logarithmic forms of lines 257–267. In each case the conclusion is for specializations $y$ and the exceptional size for $y_T$ is $G(g)$.

`P.M03969 28–46` and `P.M97239 19–27` assemble the two families. For positive dimension the supplied level estimates use $n\operatorname{ack}(9,n+1)$ in the projective argument and $n\,2^{2^{n+12}}$ in the logarithmic one (`P.M28944 6–12`, `P.M71396 6–13`, `P.M72515 53–82` and `P.M59138 8–32`). The level conditions are spelled out in `P.M92743 16–20` and `P.M06414 31–34`. These are imported geometric inputs.

`P.M35194 59–81` supplies the constant boundary equation 1 of degree zero, whose count is zero, to derive the projective estimate. `P.M28670 26–46` keeps the boundary in the logarithmic case. In dimension zero both arguments use level one and an empty family of ratios.

`Special` starts with a point $y_0=1$, without a given site. In the log case require some $B_j(y)\ne0$. `P.M35194 83–99` and `P.M28670 48–66` obtain an auxiliary site specializing to $y$ such that a sufficiently small nonzero relation on the selected coordinates of $y$ is impossible. If the general estimate applies, this removes its exceptional branch. Otherwise the proof returns a site of positive dimension and size at most $G(g)$ failing the corresponding general-type condition. In addition to specialization, **every size-$g$ relation at $y$ holds at the generic tuple**. The last lines prove this reverse implication by turning any failure into a forbidden small relation.

### How hyperbolicity excludes that model

`Statements.BombieriLangHeights 223–224, 236–243` defines two analytic tests. `NoEntireCurve` requires projective constancy of every entire map into the set. `HyperbolicModulo` uses chains of holomorphic disks. Nonzero rescaling costs zero, and a disk step from 0 to $a$ costs $\log((1+|a|)/(1-|a|))$. Points connected at arbitrarily small cost must be proportional or both belong to the exceptional set.

Both versions use integer polynomials with a parameter $\theta$ of weight zero and projective coordinates of weight one. The parameter satisfies a nonzero size-$g$ integer relation. See lines 281–294, 306–308, 325–329 and 365–370.

* **Projective.** Use the nonzero solutions of the size-$g$ equations. Assume $M\le g$. Require either `NoEntireCurve` or hyperbolicity modulo an additional form $h$ with $h(y)\ne0$, after embedding the coefficient field in $\mathbb C$. `P.M89375 81–107` normalizes a nonzero coordinate and adds $\theta$ at size $g+1$. This explains the shift $+6$. In `P.M06151 9–33` the putative exceptional model lies in the original cone. Its homogeneous relations specialize to the point, so $h$ cannot vanish identically on it. The corresponding geometric input contradicts failure of general type.
* **Logarithmic.** Here $\theta$ is an algebraic integer, $M+r\le g$, and both the defining equations and the boundary equations have size at most $g$. The cone requires the given equations to vanish and some boundary equation to be nonzero. Require hyperbolicity modulo $h=0$ and $h(y)\ne0$. `P.M08862 339–366, 384–397` lifts the point and replaces $r$ boundary equations of degree $e$ by $r(M+1)$ of degree $e+1$. Hyperbolicity excludes the exceptional site. `P.M28292 235–260` states the crucial comparison that the lifted count is at most the original boundary count. The original height is at most the lifted height.

### How the logarithmic lift replaces the boundary

Fix a coordinate $b$ with $y_b\ne0$ (`P.M08862 342–343`). The [lifted tuple](../Edition/P/Arithmetic/W/WeightedConeLiftReduction.lean#L145-L152)
is indexed by pairs $(i,l)$, with $i$ ranging over the $M+1$
coordinates of $y$ and $0\le l\le g+1$, so there are
$(M+1)(g+2)$ coordinates in all (`P.M28292 50–58`). The $(i,l)$ coordinate is $\theta^l(y_b^{-1}y_i)$ (`P.M28292 139–146`). At $l=0$ this recovers the rescaled point $y_b^{-1}y$.

Each boundary equation $B_j$, weighted homogeneous of degree $e_j$
with $\theta$ of weight zero, is replaced by $M+1$ copies, one for
each index $c$. In a monomial the $y$-exponents move to the
$(i,0)$ coordinates, while a power $\theta^m$ is encoded by a
single [marker coordinate](../Edition/P/Arithmetic/W/WeightedConeLiftReduction.lean#L69-L75) $(c,\min(m,g+1))$ taken to the first power
(`P.M28292 63–69`). Hence every copy is homogeneous of degree
$e_j+1$ (`P.M28292 95–104`), its total degree rises by at most one
(`P.M28292 86–93`), and the sum of absolute values of its coefficients does not increase
(`P.M28292 71–73`). Evaluating a copy at the lifted point gives
$(y_b^{-1}y_c)\big((y_b^{-1})^{e_j}B_j(\theta,y)\big)$, where
$B_j(\theta,y)$ is the original weighted evaluation
(`P.M28292 217–220`). For $c=b$ the prefactor is $1$, so some copy
is nonzero exactly when some $B_j(\theta,y)$ is
(`P.M08862 356–362`).

The [lifted boundary count](../Edition/P/Arithmetic/W/WeightedConeLiftReduction.lean#L241-L296), over all $r(M+1)$ copies at degrees
$e_j+1$, is at most the original count (`P.M28292 235–242`). The
proof first shows that only finitely many places contribute to the
original count (`P.M28292 247–260`). It then shows that every place
counted after lifting was counted before. At such a place, choose $c$ maximizing the multiplicative valuation
$\nu(y_c)$ and use the copy indexed by $(j,c)$ (`P.M28292 261–266`).
Every lifted coordinate has valuation at most
$\nu(y_b^{-1}y_c)$, since $\nu(\theta)\le1$ and
$\nu(y_i)\le\nu(y_c)$ (`P.M28292 268–275`). The strict inequality forces
$\nu(y_b^{-1}y_c)$ to be nonzero. Cancel this common factor and
multiply by $\nu(y_b)^{e_j}$ to obtain the original inequality
$\nu(B_j(\theta,y)) < \nu(y_c)^{e_j}$
(`P.M28292 277–290`).

The [assembly](../Edition/P/Arithmetic/H/HyperbolicReductionByCoordinateLifts.lean#L345-L403) chooses the size $(g+2)^{g+3}$ for the
$r(M+1)$ copied equations (`P.M08862 345–353`). The lifted point
has zeroth coordinate $1$ because the [indexing](../Edition/P/Arithmetic/W/WeightedConeLiftReduction.lean#L63-L67) sends $(b,0)$ to $0$ (`P.M08862 354–355`), so the assumed
bound applies to it, and its exceptional alternative is excluded by hyperbolicity (`P.M08862 363–366`). Finally
$h_F(y)\le h_F(\mathrm{lift})$ by rescaling (`P.M28292 148–155`),
the lifted bound is transferred by `P.M08862 393–397`, and the count comparison at `P.M08862 384`
replaces the lifted count by the original one, using nonnegativity of the lifted count and of the logarithm of the absolute discriminant
(`P.M08862 385–392`).

The auxiliary form $h$ has its own size parameter in both clauses. `Statements.BombieriLangHeightsProvedA 39–58, 94–106` converts `Site` records, translates disk chains by induction in both directions and assembles the seven results.

## Explicit computation in project-09

`Statements.BombieriLangHeights 384–408` encodes a polynomial as a list of signed monomials. A monomial lists indices into $(t,y_0,\ldots,y_{N-1})$ with missing indices read as zero. For the special polynomial $w$ all indices are instead evaluated at the same argument.

The claim is existence of a **partial recursive** function on $((N,w,G,H),d)$. Assume the univariate $w$ is irreducible over $\mathbb Q$ with complex root $\theta$. The zero sets of the two lists $G,H$ at $\theta$ must be closed under complex scaling, and $Z_G(\theta)\setminus\{0\}$ must be hyperbolic modulo $Z_H(\theta)$. For each $d$ the function then returns a natural $C$ such that for every degree-$d$ number field, every root $t$ there and every $y\in Z_G(t)\setminus Z_H(t)$,

$$
h_F(y)\le C L_F.
$$

The procedure takes neither $\theta$ nor a proof of hyperbolicity as input. The theorem guarantees termination under the hypotheses. It gives no general decision procedure for hyperbolicity.

1. `P.M70967 11–25, 120–133` encodes each chart by $w(x_0)=0$, the equations in $G$, nonvanishing of some member of $H$ and $x_{b+1}=1$. Irreducibility lets the proof transfer the field condition between conjugate roots.
2. `P.M55803 10–25` specifies a recursively enumerable predicate on chart data and a witness $s$, with a computable bound $c(s,d)$. A witness gives a height estimate. A witness exists if each field generated by the chart coordinates satisfies `w206673`. This condition asks, for each positive-size basis of derivations, for functions with independent ratios lying in the valuation-ring spans of products of Jacobian determinants. `P.M80750 15–27` supplies this search result and the geometric comparison.
3. `P.M13578 27–65` searches for a list of witnesses, one for each $b<N$, and a common upper bound on all $c(s_b,d)$. Their sum proves existence. The partial function projects out the bound from a successful search.
4. Lines 66–121 handle $y=0$ directly. Otherwise choose $y_b\ne0$, embed the number field so $t$ maps to $\theta$, and apply the chart bound to $(t,y/y_b)$. Scalar closure preserves membership in the first cone and exclusion from the second. The height of $(1,t,y/y_b)$ dominates that of $y$.

`Statements.BombieriLangHeightsProvedD 13–38` transfers the chain condition and retains the same function and partial recursiveness proof. For the next step from a height alternative to one polynomial, see [the hypersurface guide](BombieriLangHypersurface.md).

## Three chains in detail: absorption, elimination, search

The sections above state the three conclusions. This section expands the three places where an exceptional alternative
is not merely quoted but processed: in `project-05` it is absorbed into the height bound, in `project-04` it is
eliminated by a genericity hypothesis or else turned into a model failing that hypothesis, and in `project-09` it is
searched for, chart by chart, by a partial procedure. Hypotheses named `hS`, `hV`, `field`, `sectionFamily_exists`, or
`hPG` below are inputs at the layer being traced; everything derived from them by the displayed lines is proved there.
Edition links are to the reading files.

### Project-05: absorbing half of the point height

Keep the notation $X=h_F(y)/d$, $Y=h_F((p_i(y))_i)/d$, $t=N_B(y)/d$ and $L=\log|\operatorname{disc}F|$. The two
imported estimates for a growth function $G$ are `PolynomialSectionHeightBound`, which produces polynomial
representatives $p_i$ and a first bound for $X$, and `ImportedPairHeightWith`, which bounds $Y$ for divisorial forms.
Their shapes are the definitions at
[EffectiveSpecializationHeightReductionsPart2:37-42](../Edition/P/Vojta/E/EffectiveSpecializationHeightReductionsPart2.lean#L37-L42)
and [LangVojtaExplicitInequalities:26-36](../Edition/P/Arithmetic/L/LangVojtaExplicitInequalities.lean#L26-L36). The
absorption itself, and all growth comparisons, are proved.

**1. Representatives at doubled size.** Set $n=P.n$. Assume $N=n+1$, algebraic independence over $\mathbb Q$ of $(f_{i+1}/f_0)_{i<n}$, and `FormsBounded2 g P T m 0 f`. The last condition requires `PairBounded2 g P T`,
bound $m+N\le g$, and quotients $f_i/J(x_T)^m$ of size $g$
([EffectiveHeightBoundFramework:27-28](../Edition/P/Arithmetic/E/EffectiveHeightBoundFramework.lean#L27-L28)), the
proof applies the section bound at $2g$, after transporting `PairBounded2` by monotonicity in size. The ratios it
needs are $f_i/f_0$, and these are obtained at size $2g$ by cross-multiplying the representations of $f_i/J^m$ and
$f_0/J^m$: numerators and denominators multiply, bounded sizes add, and the case $f_0=0$ is the zero quotient. This is
`quot_of_size_div_of_common_denominator`, with $J\ne0$ supplied from the pair-bounded hypothesis as recorded at the
call site
([LangVojtaSizeAndGrowthEstimatesPart2:40-55](../Edition/P/Arithmetic/L/LangVojtaSizeAndGrowthEstimatesPart2.lean#L40-L55),
[LangVojtaBoundsFromPairHeightsPart2:47-48](../Edition/P/Arithmetic/L/LangVojtaBoundsFromPairHeightsPart2.lean#L47-L48)).
The output is a common multiplier $q$ and polynomials $p_i$ with `Bounded2 (G (2*g)) (p i)` and $qf_i=p_i(x)$,
together with the dichotomy at every specialization: either $y_T$ is exceptional at size $G(2g)$, or, with $A=G(2g)$,
$$
X\le A(1+Y).
$$
Internally the section bound gives the unnormalized $h_F(y)\le A\,(d+h_F((p_i(y))_i))$; dividing by
$d>0$ gives the displayed form
([LangVojtaBoundsFromPairHeightsPart2:38-46](../Edition/P/Arithmetic/L/LangVojtaBoundsFromPairHeightsPart2.lean#L38-L46),
[LangVojtaBoundsFromPairHeightsPart2:52-56](../Edition/P/Arithmetic/L/LangVojtaBoundsFromPairHeightsPart2.lean#L52-L56)).

**2. The next size makes the $X$-coefficient $1/(2A)$.** Put $g'=2A-1$, so $g'+1=2A$. That $g\le g'$ and $A\le g'$
follow from the two growth facts for a `Good` function, $4x^2+4\le G(x)$ and $3x\le G(x)$, the second proved from the
first by `nlinarith`
([LangVojtaBoundsFromPairHeightsPart2:58-62](../Edition/P/Arithmetic/L/LangVojtaBoundsFromPairHeightsPart2.lean#L58-L62),
[LangVojtaSizeAndGrowthEstimatesPart2:57-65](../Edition/P/Arithmetic/L/LangVojtaSizeAndGrowthEstimatesPart2.lean#L57-L65)).
The lift comparisons used later are $A\le G'(g)$, $G(g')\le G'(g)$, $2Am\le G'(g)$ and $2A\,(1+G(g'+d))\le
G'(g+d)$, packaged as `lift_growth_bounds4`
([LangVojtaSizeAndGrowthEstimatesPart2:67-70](../Edition/P/Arithmetic/L/LangVojtaSizeAndGrowthEstimatesPart2.lean#L67-L70)).
Here $G$ is monotone by `hG.1`, $3x\le G(x)$ makes the iterates nondecreasing in the iteration count, and `Lift` gives $G^{[k]}\le G'$ for $k\le99$. The two product bounds come from
$4x^2+4\le G(x)$ at $x=A$ and $x=G^{[4]}(g+d)$ respectively, followed by monotonicity
([LangVojtaSizeAndGrowthEstimatesPart2:71-81](../Edition/P/Arithmetic/L/LangVojtaSizeAndGrowthEstimatesPart2.lean#L71-L81),
[LangVojtaSizeAndGrowthEstimatesPart2:98-109](../Edition/P/Arithmetic/L/LangVojtaSizeAndGrowthEstimatesPart2.lean#L98-L109)).

**3. The second estimate charges $X$ only $1/(2A)$.** Apply the pair height bound at size $g'$, twist $0$, with the
same $f$, the representatives $p$, and the multiplier $q$; the forms hypothesis is transported by $g\le g'$ and
`Bounded2 (G (2*g)) (p i)` by $A\le g'$. Outside exceptionality at size $G(g')$ on $y_T$, its conclusion is the
defining inequality of `ImportedPairHeightWith` with error $G(g'+d)(1+L)$; rewriting $(g':\mathbb R)+1=2A$ turns the
coefficient $k+1/(g'+1)$ at $k=0$ into $1/(2A)$:
$$
Y\le mt+\frac{X}{2A}+G(g'+d)(1+L).
$$
Call the last term $R$. The two exceptional alternatives are enlarged to size $G'(g)$ by the first two lift
comparisons ([LiftedLangVojtaBoundsPart2:26-34](../Edition/P/Arithmetic/L/LiftedLangVojtaBoundsPart2.lean#L26-L34)).

**4. Absorption.** This is a proved real-arithmetic lemma: from $X\le A(1+Y)$ and $h_2$ in the form $Y\le
mt+X/(2A)+R$, with $A>0$ and $t\ge0$, conclude $X\le Et+2A(1+R)$ whenever $2Am\le E$. The proof multiplies $h_2$ by
$A$; the identity $A\cdot X/(2A)=X/2$ is by `field_simp`, substitution then leaves $X/2$ on the right, and `nlinarith`
closes after using $2Amt\le Et$
([LangVojtaBoundsFromPairHeightsPart2:18-25](../Edition/P/Arithmetic/L/LangVojtaBoundsFromPairHeightsPart2.lean#L18-L25)).
Here $E=G'(g)$ by the third lift comparison, $A>0$ from $4(2g)^2+4\le G(2g)$, and $t=\mathtt{truncCount2}\ge0$ because
Lean’s `finsum_nonneg` applies twice to logarithms of natural numbers, and the denominator $d$ is positive
([LiftedLangVojtaBoundsPart2:35-38](../Edition/P/Arithmetic/L/LiftedLangVojtaBoundsPart2.lean#L35-L38),
[LangVojtaBoundsFromPairHeightsPart2:27-31](../Edition/P/Arithmetic/L/LangVojtaBoundsFromPairHeightsPart2.lean#L27-L31)).
The coefficient of $X$ in the bound for $Y$ is $1/(2A)$ and that of $Y$ in the bound for $X$ is $A$. Substitution therefore costs exactly $X/2$.

**5. Absorbing the error term.** It remains to replace $2A(1+R)$ by $G'(g+d)(1+L)$. The fourth lift comparison,
multiplied by $1+L\ge0$, gives $2A(1+G(g'+d))(1+L)\le G'(g+d)(1+L)$, and `nlinarith` with $AL\ge0$ finishes; $L\ge0$
because $|\operatorname{disc}F|\ge1$ for a nonzero integer discriminant
([LiftedLangVojtaBoundsPart2:39-44](../Edition/P/Arithmetic/L/LiftedLangVojtaBoundsPart2.lean#L39-L44),
[LangVojtaBoundsFromPairHeightsPart2:33-36](../Edition/P/Arithmetic/L/LangVojtaBoundsFromPairHeightsPart2.lean#L33-L36)).
The result $X\le G'(g)t+G'(g+d)(1+L)$ is precisely the error shape in the definition of `ImportedLangVojtaWith`,
exceptionality now at size $G'(g)$. So `imported_lang_vojta_of_lift` is proved *relative* to the two imported
estimates `hS` and `hV`: representatives, size doubling, growth comparisons, absorption and error enlargement are all
in the traced lines.

**6. Naming the bound $\operatorname{ack}(17,g+5)$.** The assembled inequality at the weak Ackermann bound is
enlarged by `importedQuantitativeLangVojtaProof`: it enlarges the exceptional size and both coefficients by
`effective_bound_le_ack` at $g$ for the exceptional size and truncation coefficient and at $g+d$ for the discriminant coefficient, using $t\ge0$ and $1+L\ge0$ again
([AssembledExplicitInequalitiesPart2:47-62](../Edition/P/Arithmetic/A/AssembledExplicitInequalitiesPart2.lean#L47-L62),
[ExplicitInequalitiesAssemblyPart4:30-30](../Edition/P/Arithmetic/E/ExplicitInequalitiesAssemblyPart4.lean#L30-L30)).
Finally the public statement is identified with the imported one by `rfl`-definitional equalities and the two-way
`Pair` conversions, and conjoined with logarithmic forms being divisorial
([BombieriLangHeightsProvedC:13-42](../Edition/Statements/BombieriLangHeightsProvedC.lean#L13-L42)).

### Project-04: eliminating the exceptional alternative in `Special`

Both `Special` conclusions have the same skeleton. Given $M\le g$ and $y$ in a number field with $y_0=1$ (projective
case), resp. also boundary data `Data2 g B e ![]` and some $B_j(y)\ne0$ (logarithmic case), one must either bound
$h_F(y)$ or produce a site of positive dimension, of size $G'(g)$, specializing to $y$, to which every
size-$g$ relation at $y$ lifts back to the generic tuple, and which fails the relevant general-type condition:
`ImportedGeneralCase` in the projective case, `HasVolumeControlledRatios` in the logarithmic case
([ProjectiveHeightReductionCriteria:30-32](../Edition/P/Arithmetic/P/ProjectiveHeightReductionCriteria.lean#L30-L32),
[ValuationControlledHeightReductions:42-46](../Edition/P/Arithmetic/V/ValuationControlledHeightReductions.lean#L42-L46)).
These two conditions are intermediate tests. The first asks, for every positive-size basis of derivations, for functions with independent ratios in the
span of products of Jacobian determinants over every valuation ring containing $\mathbb Q$
([ArithmeticSearchStatementInterfaces:19-22](../Edition/P/Arithmetic/A/ArithmeticSearchStatementInterfaces.lean#L19-L22));
the second fixes a common exponent $m$ and functions with independent ratios. For each $f_i$ and valuation chart it requires a tuple $u$ of nonzero entries with
$v(f_i)\le v(\det_X(u))^m$, with every $u_l$ a unit if some normalized boundary equation is a unit on that chart
([ValuationControlledHeightReductions:18-26](../Edition/P/Arithmetic/V/ValuationControlledHeightReductions.lean#L18-L26)).
The dichotomy argument is proved in both copies; apart from the growth hypotheses, the inputs are quantitative matrix
descent, one component of the box estimates, and the specialization height bound `field`, itself proved just above
from ordered levels and the level bound
([SectionToSpecializationHeightTransfer:88-104](../Edition/P/Arithmetic/S/SectionToSpecializationHeightTransfer.lean#L88-L104),
[ProjectiveHeightBoundsForSpecializations:53-71](../Edition/P/Arithmetic/P/ProjectiveHeightBoundsForSpecializations.lean#L53-L71),
[SectionToSpecializationHeightTransfer:64-86](../Edition/P/Arithmetic/S/SectionToSpecializationHeightTransfer.lean#L64-L86),
[ProjectiveHeightBoundsForSpecializations:31-51](../Edition/P/Arithmetic/P/ProjectiveHeightBoundsForSpecializations.lean#L31-L51)).

**The auxiliary site.** Matrix descent is applied at size $g+2$ to $y$ alone: $M+2\le g+2$ and $y_0=1$ are the only
hypotheses on the input point and dimension. It returns $s\ge g+2$, a site $X$, a comparison $G^{[9]}s\le G_1(g+2)$, the size statement `X.Size2 s`,
specialization `Specialises2 X.x y`, and the key genericity property $\neg\mathtt{Exceptional2}\,(G^{[9]}s)\,(y\circ
X.T)$ — no nonzero polynomial bounded by $G^{[9]}s$ vanishes on the selected coordinates of $y$
([HeightTransferStatements:38-40](../Edition/P/Arithmetic/H/HeightTransferStatements.lean#L38-L40),
[SectionToSpecializationHeightTransfer:91-91](../Edition/P/Arithmetic/S/SectionToSpecializationHeightTransfer.lean#L91-L91)).
Growth bookkeeping turns this into $s\le G_1^{[2]}g$ and $G(s)\le G^{[9]}s$
([SectionToSpecializationHeightTransfer:93-94](../Edition/P/Arithmetic/S/SectionToSpecializationHeightTransfer.lean#L93-L94),
[ProjectiveHeightBoundsForSpecializations:59-61](../Edition/P/Arithmetic/P/ProjectiveHeightBoundsForSpecializations.lean#L59-L61)).

**If the general condition holds, exceptionality disappears.** Split by cases on `gen : 0 < X.n → general condition on
X`. In the positive case, apply `field` at size $s$ to $X$ and $y$. Projectively `field` is the bound with no boundary
term
([SectionToSpecializationHeightTransfer:60-62](../Edition/P/Arithmetic/S/SectionToSpecializationHeightTransfer.lean#L60-L62));
logarithmically it also needs boundary data at size $s$, obtained by monotonicity of `Data2`, and a boundary equation
nonzero at $X.x$, obtained from the one nonzero at $y$ by contraposing specialization
([ProjectiveHeightBoundsForSpecializations:15-18](../Edition/P/Arithmetic/P/ProjectiveHeightBoundsForSpecializations.lean#L15-L18),
[ProjectiveHeightBoundsForSpecializations:27-29](../Edition/P/Arithmetic/P/ProjectiveHeightBoundsForSpecializations.lean#L27-L29),
[ProjectiveHeightBoundsForSpecializations:65-65](../Edition/P/Arithmetic/P/ProjectiveHeightBoundsForSpecializations.lean#L65-L65)).
The exceptional alternative of `field` is `Exceptional2 (G s) (y ∘ X.T)`; enlarging by $G(s)\le G^{[9]}s$ it
contradicts the genericity property, so it is resolved away and the height inequality survives, with coefficients
enlarged to $G'$ — projectively the discriminant coefficient, logarithmically also the boundary-count coefficient,
using nonnegativity of the count and of $1+L$
([SectionToSpecializationHeightTransfer:95-99](../Edition/P/Arithmetic/S/SectionToSpecializationHeightTransfer.lean#L95-L99),
[ProjectiveHeightBoundsForSpecializations:20-25](../Edition/P/Arithmetic/P/ProjectiveHeightBoundsForSpecializations.lean#L20-L25),
[ProjectiveHeightBoundsForSpecializations:63-66](../Edition/P/Arithmetic/P/ProjectiveHeightBoundsForSpecializations.lean#L63-L66)).

**If it fails, $X$ is the exceptional model.** Now `Classical.not_imp` gives $0<X.n$ and failure of the general
condition. The size is transported $s\to G'(g)$ through the growth comparison above, and specialization is unchanged.
The remaining clause is the reverse implication: every $\rho$ bounded by $g$ with $\rho(y)=0$ satisfies $\rho(X.x)=0$.
Suppose not. The relevant box component is `SpecialisationVanishingBound`: for a generic tuple $w$ over the selected
tuple (all coordinates of algebraic size $s$ over it), if $\rho$ is bounded by $s$ and nonzero at $w$, there is a nonzero
$H$ bounded by $G(s)$ such that at every specialization $w'$ still killing
$\rho$, $H$ kills $w'\circ T$
([EffectiveAlgebraicSizePredicates:80-84](../Edition/P/Vojta/E/EffectiveAlgebraicSizePredicates.lean#L80-L84)). It is
the ninth component of `BoxEstimates`, reached in the code by the long `.2.…2.1` projection
([EffectiveAlgebraicSizePredicates:105-108](../Edition/P/Vojta/E/EffectiveAlgebraicSizePredicates.lean#L105-L108)).
Apply it to $w=X.x$, $T=X.T$, $h=\rho$, with coordinate size from `X.Size2 s`, boundedness enlarged $g\le s$, and
$\rho(X.x)\ne0$ the supposition. At $w'=y$ specialization and $\rho(y)=0$ give $H(y\circ X.T)=0$; enlarging $H$ from
$G(s)$ to $G^{[9]}s$ produces exactly an exceptional relation for $y_T$, contradicting genericity. Hence no such
$\rho$ exists, and the returned site has the stated reverse property
([SectionToSpecializationHeightTransfer:100-104](../Edition/P/Arithmetic/S/SectionToSpecializationHeightTransfer.lean#L100-L104),
[ProjectiveHeightBoundsForSpecializations:67-71](../Edition/P/Arithmetic/P/ProjectiveHeightBoundsForSpecializations.lean#L67-L71)).
Note the direction of the argument: forward specialization $X.x\to y$ is `sp`; the converse for bounded $\rho$ is not
formal, and is bought precisely by genericity plus the vanishing bound.

### Project-09: a witness on every chart, then one bounded search

The target is a partial recursive function of $((N,w,G,H),d)$, returning $C$ with $h_F(y)\le C L_F$ on the cones,
under irreducibility of $w$, its root $\theta$, scale closure of both cone lists, and hyperbolicity modulo the second
cone. The search interface is `EffectiveHeightSearch`: a computable $c(s,d)$, a recursively enumerable predicate $P$,
soundness (a witness bounds every solution), and completeness (if every solution generates `ImportedGeneralCase`, a
witness exists)
([ArithmeticSearchStatementInterfaces:29-31](../Edition/P/Arithmetic/A/ArithmeticSearchStatementInterfaces.lean#L29-L31)).
Three derived steps are proved; the inputs are the closure hypotheses, `EffectiveHeightSearch`, and two
general-case inputs discussed at the end.

**Charts are definable.** A chart point is $x$ with $w(x_0)=0$, all $G$-equations vanishing at
$\operatorname{trunc}_N x$ (coordinates $x_0,\dots,x_N$, then $0$), some $H$-equation nonzero there, and $x_{b+1}=1$
([HyperbolicConeChartDefinability:16-22](../Edition/P/Arithmetic/H/HyperbolicConeChartDefinability.lean#L16-L22)).
`definable_cone_chart_rel` assembles this from the closures: the graph of truncation is definable by an `ite` on
$i<N+1$, evaluation of the coded polynomials is definable, and the four clauses are $w$-equation, a universal over the
list $G$, an existential over the list $H$, and the chart equation, conjoined
([HyperbolicConeChartDefinability:24-48](../Edition/P/Arithmetic/H/HyperbolicConeChartDefinability.lean#L24-L48)). The
resulting code $E$ and its specification are used in both directions below.

**Hyperbolicity gives the general case on a chart field.** Fix the chart ($b$, with $y_j=x_{j+1}$ and $y_b=1$) and a
root $\theta$ of $w$ with $x_0=\theta$. A coded polynomial $c$ becomes a polynomial over $\mathbb Q(\theta)$ by
substituting the generator for the first variable; evaluating at $z$ over $\mathbb C$ recovers $c(\theta,z)$, and
$c(\theta,z)$ is the sum of the evaluations of its homogeneous components
([HyperbolicConeChartDefinability:62-78](../Edition/P/Arithmetic/H/HyperbolicConeChartDefinability.lean#L62-L78)).
Scale closure of the $G$-cone forces every homogeneous component of every $G$-equation to vanish at $y$: scale $y$ by
arbitrary scalars and compare homogeneous degrees
([HyperbolicConeChartDefinability:80-82](../Edition/P/Arithmetic/H/HyperbolicConeChartDefinability.lean#L80-L82)).
Since some $H$-equation $c$ is nonzero at $y$, not all its components vanish there, else the sum would; choose $e$
with component $h_e(y)\ne0$. Now hyperbolicity is applied with $S=Z_G(\theta)\setminus\{0\}$, $\Delta=Z_H(\theta)$,
$h=h_e$: the cone clause holds because any $z\ne0$ agreeing with $y$ on all homogeneous vanishings kills every
$G$-equation componentwise; $h$ vanishes on $\Delta$ by the same component argument with $H$ in place of $G$; and
$h_e(y)\ne0$ by choice. The conclusion `ImportedGeneralCase` of $\mathbb Q(\theta,y)$ is then transported along the
equality of the $\mathbb Q$-field it generates, i.e. $\operatorname{adjoin}\mathbb{Q}(\{\theta\}\cup\operatorname{range}y)=\mathtt{prefixField}(N{+}1,x)$, and invariance of the general case under field isomorphism
([HyperbolicConeChartDefinability:84-125](../Edition/P/Arithmetic/H/HyperbolicConeChartDefinability.lean#L84-L125)).
For an arbitrary admissible $x$ whose $x_0$ is some other root, irreducibility of $w$ gives $\sigma$ with
$\sigma(x_0)=\theta$; definability transports admissibility to $\sigma\circ x$, the previous paragraph applies, and
`prefixField` commutes with $\sigma$ by `adjoin_map`, so the general case transports back
([HyperbolicConeChartDefinability:127-140](../Edition/P/Arithmetic/H/HyperbolicConeChartDefinability.lean#L127-L140)).

**One search for all charts.** Destructure the search interface as $c,P,hPs$. The combined predicate $Q$ on input
$((N,w,G,H),d)$ asks for a list of witnesses $(s_b)_{b<N}$ (missing entries default to zero) and a number $\bar c$ with $P$ on each chart code $E_b$ at
witness $s_b$, and $c(s_b,d)\le\bar c$ for all $b$
([NormalizedHeightComparison:36-38](../Edition/P/Arithmetic/N/NormalizedHeightComparison.lean#L36-L38)). $Q$ is
recursively enumerable by bounded search over $b<N$ together with computable comparisons, supplied by the closure
hypothesis; the partial function is obtained from $Q$ by the choice principle and projects out $\bar c$
([NormalizedHeightComparison:42-54](../Edition/P/Arithmetic/N/NormalizedHeightComparison.lean#L42-L54)). Termination
under the hypotheses is proved: completeness of $P$ plus the previous paragraph gives a witness $s_b$ for every chart
$b$, choice gives the family, and $\bar c=\sum_b c(s_b,d)$ dominates each $c(s_b,d)$ by `single_le_sum`; hence $Q$
holds at this pair, the partial search is defined there, and the extracted pair satisfies $Q$ with bound $C=p.2$
([NormalizedHeightComparison:55-71](../Edition/P/Arithmetic/N/NormalizedHeightComparison.lean#L55-L71)). Without
hyperbolicity this existence step is simply unavailable: the procedure may diverge, which is exactly partiality.

**Applying the bound.** Let now $F$ be degree $d$, $t\in F$ a root of $w$, and $y\in Z_G(t)\setminus Z_H(t)$. If $y=0$
the height is $0$ and the claim is nonnegativity of $C(1+L)$. Else choose $b$ with $y_b\ne0$, embed
$\sigma:F\to\mathbb C$ sending $t\mapsto\theta$ (again irreducibility), and normalize $y'=(t,y_b^{-1}y)$, $z_c=(\sigma
y_b)^{-1}\sigma y$. Conjugation of evaluations, plus scale closure of both cones, puts $z_c$ in $Z_G(\theta)$ with
some $H$-equation nonzero, and $z_{c,b}=1$; i.e. the extended tuple $x$ built from $\sigma y'$ is admissible on chart
$b$ ([NormalizedHeightComparison:72-120](../Edition/P/Arithmetic/N/NormalizedHeightComparison.lean#L72-L120)).
Soundness of $P$ at witness $s_b$ bounds $h_F(1,t,y_b^{-1}y)\le c(s_b,d)(1+L)$, and $h_F(y)=h_F(y_b^{-1}y)\le
h_F(1,t,y_b^{-1}y)$ because the normalized tuple is a subtuple of the extended one (`logHeight_comp_le`, after
rescaling invariance); finally $c(s_b,d)\le C$ from $Q$
([NormalizedHeightComparison:21-28](../Edition/P/Arithmetic/N/NormalizedHeightComparison.lean#L21-L28),
[NormalizedHeightComparison:121-127](../Edition/P/Arithmetic/N/NormalizedHeightComparison.lean#L121-L127)).

**Inputs at this layer.** The two general-case hypotheses are `GeneralCaseTransfer` (including isomorphism
invariance) and `HyperbolicGeneralCase`. The latter requires hyperbolicity modulo $\Delta$, $y_b=1$, the cone clause above, and a homogeneous $h$
vanishing on $\Delta$ but not at $y$ to the general case of $\operatorname{adjoin} k\,(\operatorname{range}y)$
([ArithmeticSearchStatementInterfaces:119-127](../Edition/P/Arithmetic/A/ArithmeticSearchStatementInterfaces.lean#L119-L127)).
They, and `EffectiveHeightSearch` itself, are supplied by named assembly theorems —
`basis_form_evaluation_consequence`, `general_case_transfer`, `combine_hyperbolic_left_conclusion` — and packed with
the chart reduction into `importedHyperbolicAlgorithmTheorem`
([BasisDataAndFormEvaluationAssembly:20-32](../Edition/P/Arithmetic/B/BasisDataAndFormEvaluationAssembly.lean#L20-L32)).
Each assembly is one line. The three passages below trace what each line feeds in.

**The search input.** `basis_form_evaluation_consequence`
([BasisDataAndFormEvaluationAssembly:23-24](../Edition/P/Arithmetic/B/BasisDataAndFormEvaluationAssembly.lean#L23-L24))
applies `height_bound_of_ackermann_pair_bound` to five inputs. The first is the pair height bound.
`extract_specialized_input` (lines 20-21 of the same module) takes one component of
`deriv_le_of_monomial_bound`, the computable height and count package, and repackages it as
`PairHeightBound EffectiveHeights.weakAckermannJump` by simplifying the height disjunct. Monotonicity in the growth function then replaces the weak Ackermann
jump by `ack 15 (g+5)`, using `height_constant_le_ack_fifteen`
([ComputableArithmeticHeightEstimates:24-38](../Edition/P/Arithmetic/C/ComputableArithmeticHeightEstimates.lean#L24-L38)).
The four remaining inputs start with `pair_log_form_criterion`. It turns local expansions in Jacobian determinants
into logarithmic ones by shifting regular coordinates to units with the same derivatives and factoring out the logarithmic Jacobian
([PairLogFormCriterionByUnitShifts:72-94](../Edition/P/Vojta/P/PairLogFormCriterionByUnitShifts.lean#L72-L94)).
`rational_derivation_basis` supplies the dual basis of derivations from a transcendence basis
([RationalDerivationsFromDifferentials:67-70](../Edition/P/Vojta/R/RationalDerivationsFromDifferentials.lean#L67-L70)).
`pluriform_evaluation_of_basis` constructs a linear equivalence to the field and supplies its injective linear map
([DerivationCoordinatesForPluriForms:157-168](../Edition/P/Vojta/D/DerivationCoordinatesForPluriForms.lean#L157-L168)).
`model_regular_forms` refines a model so a finite family of valuatively regular pluriforms is regular on every chart localization
([ValuativePluriformsOnOneModel:191-213](../Edition/P/Vojta/V/ValuativePluriformsOnOneModel.lean#L191-L213)).
The assembly behind it, `height_bound_of_ackermann_pair_bound`
([UnconditionalClosureInstances:46-58](../Edition/P/Arithmetic/U/UnconditionalClosureInstances.lean#L46-L58)),
first builds two side inputs. The derivation basis becomes a dual basis with algebraic relations, and
polynomial systems get a common denominator bound for their ideal witnesses. Both steps take signed
polynomial correctness as an input. The main step is `search_height_bound_assembly`. It receives the pair
height bound packaged with computability and monotonicity of the Ackermann growth function, the polynomial
bound properties, and closure of recursively enumerable predicates. It also receives a bounded polynomial
witness package, the single coordinate height proof, and an enumerable height or dependence criterion.
That criterion is the large argument. It combines a unimodular sector proof with recursive enumerability of
unsatisfiability, definable certificates, a certificate height bound, and certificate existence. The
certificate height bound is where the logarithmic form criterion and the dual basis enter. Certificate
existence is where pluriform evaluation and regular forms on a model enter, through a tower reduction.
Generic realizations and finite specialization classes close the criterion. The packages below this layer
are used at their statements.

**The transfer input.** `general_case_transfer`
([BasisDataAndFormEvaluationAssembly:26-27](../Edition/P/Arithmetic/B/BasisDataAndFormEvaluationAssembly.lean#L26-L27))
applies `general_case_transfer_proof` to three inputs. `trdeg_over_rational` says a transcendence basis
over a number field is one over $\mathbb Q$
([TranscendenceDegreeOverRationals:13-16](../Edition/P/Vojta/T/TranscendenceDegreeOverRationals.lean#L13-L16)).
The derivation basis and pluriform evaluation are the same two inputs as above. Together they give both
clauses of `GeneralCaseTransfer`: valuative forms of positive transcendence degree yield the general
case, and the general case moves along a field isomorphism
([ArithmeticSearchStatementInterfaces:119-121](../Edition/P/Arithmetic/A/ArithmeticSearchStatementInterfaces.lean#L119-L121)).
The transfer proof itself, `general_case_transfer_proof`
([GeneralCaseTransferAcrossEquivalences:146-152](../Edition/P/Arithmetic/G/GeneralCaseTransferAcrossEquivalences.lean#L146-L152)),
has one construction for each clause. For the first clause, the transcendence degree input turns a basis
over the number field into one over $\mathbb Q$, so the derivation basis input applies. Any derivation
basis then has the same size as that basis, by index equivalence. Valuative forms supply the form tuple,
its algebraically independent ratios, and a regularity statement. Pluriform evaluation maps the tuple into
the field. Injectivity keeps the first entry nonzero, and the ratios of the evaluated tuple equal the
original ratios. Regularity moves across because a valuation subring containing $\mathbb Q$ contains the
whole number field. Its elements are integral over $\mathbb Q$. The evaluated entries then lie in the subring-linear span
of products of Jacobian determinants evaluated on tuples in the valuation subring
([GeneralCaseTransferAcrossEquivalences:34-62](../Edition/P/Arithmetic/G/GeneralCaseTransferAcrossEquivalences.lean#L34-L62)).
For the second clause, derivations move along a ring isomorphism by conjugation. A derivation on the target
field becomes one on the source field by applying the isomorphism, differentiating, and applying its
inverse. Bases move entry by entry, and Jacobian determinants map to Jacobian determinants. The span
statement then follows by induction over the span, with the valuation subring pulled back along the
isomorphism
([GeneralCaseTransferAcrossEquivalences:67-142](../Edition/P/Arithmetic/G/GeneralCaseTransferAcrossEquivalences.lean#L67-L142)).

**The hyperbolic input.** `combine_hyperbolic_left_conclusion`
([BasisDataAndFormEvaluationAssembly:29](../Edition/P/Arithmetic/B/BasisDataAndFormEvaluationAssembly.lean#L29))
applies `hyperbolic_general_case_proof` to two inputs. The first is `Hyperbolic2.left_conclusion`, the
chain-separation form of valuative forms from hyperbolicity. It is the second component of
`conclusions_of_inputs_and_proofs` applied to the slope-one ingredients and the projective model
existence input
([ValuativeFormsFromHyperbolicity:188](../Edition/P/Hyperbolicity/V/ValuativeFormsFromHyperbolicity.lean#L188)).
The second input is `general_case_transfer` itself. The hyperbolic clause therefore reuses the transfer clause.
The combination proof, `hyperbolic_general_case_proof`
([ConeVarietyHyperbolicGeneralCase:167-182](../Edition/P/Arithmetic/C/ConeVarietyHyperbolicGeneralCase.lean#L167-L182)),
builds a projective variety from the point $y$. Its ideal is the kernel of the cone map sending a
polynomial $p$ to $p(yX)$. Homogeneous components of a kernel element stay in the kernel, because the
coefficient of each power of $X$ is the value of that component at $y$. The coordinate $X_b$ stays outside
the ideal because $y_b=1$
([ConeVarietyHyperbolicGeneralCase:36-90](../Edition/P/Arithmetic/C/ConeVarietyHyperbolicGeneralCase.lean#L36-L90)).
The function field of this variety is the field generated by the coordinates of $y$. Both embed in rational
functions in one variable. A coordinate ratio maps to the ratio of the corresponding coordinates of $y$,
with the $b$ coordinate giving the reverse inclusion
([ConeVarietyHyperbolicGeneralCase:97-149](../Edition/P/Arithmetic/C/ConeVarietyHyperbolicGeneralCase.lean#L97-L149)).
The generated field has finite transcendence degree because it comes from finitely many coordinates
([ConeVarietyHyperbolicGeneralCase:153-163](../Edition/P/Arithmetic/C/ConeVarietyHyperbolicGeneralCase.lean#L153-L163)).
Chain separation then applies to the cone variety. The homogeneous polynomial $h$ vanishes on the
exceptional set and is nonzero at $y$, so it is outside the cone ideal. Hyperbolicity restricts to points
of the cone by monotonicity in both sets. That gives valuative forms on the function field. The transfer
input turns them into the general case there, and moves it along the field identification to the field
generated by $y$.

Proved in the traced lines are definability of charts from the closures, homogeneous-component extraction, transport
between roots, the bounded-search packaging, and the final chart application. The public statement differs only by the
chain-induction identification of the two hyperbolicity predicates, the same partial function and its partial
recursiveness being retained
([BombieriLangHeightsProvedD:36-44](../Edition/Statements/BombieriLangHeightsProvedD.lean#L36-L44)).

## Reading the originals

Use parts 5, 6, 7, 9 and 10 of the [source archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and the [inventory command](../CONTRIBUTING.md#trace-the-mathematics) to inspect the height comparison, the construction of a special model and the search.

```sh
python3 scripts/inventory.py --read . project-05 P.M54371 | cat -n | sed -n '13,51p'
python3 scripts/inventory.py --read . project-04 P.M35194 | cat -n | sed -n '83,99p'
python3 scripts/inventory.py --read . project-09 P.M13578 | cat -n | sed -n '27,65p'
```
