# Effective Mordell Sharp and the four height estimates

There are **four conclusions in two projects**. Project 03 proves `Special` for two classes of equations. Project 06 proves `AllDegrees`, with separate estimates for ordinary points and $S$-integral points. The two copies of `Statements.EffectiveMordellSharp` are byte-identical. Lines `Statements.EffectiveMordellSharp 115–122` define `Statement` as the conjunction of the two pairs. The reading edition exposes a separate proof for each pair.

This guide traces the Alpöge–Anonymous–Claude source. It does not report a fresh Lean check or independent verification. In both projects write $d=[K:\mathbb Q]$, $D_K=|\operatorname{disc}K|$ and $h(z)=\mathrm{logHeight}_1(z)/d$ (`Statements.EffectiveMordellSharp 14`). The source references in each section belong to the project in its heading.

## Project 03 · Special

The [first entry point](../EntryPoints/project-03/EffectiveMordellSharpA.lean#L28-L38) pairs two results from `P.M73700`. Both use a **sum** of absolute logarithmic heights of nonzero coefficients, denoted here by $A$. This is `hP` or `hU` in `Statements.EffectiveMordellSharp 34–36`. Define

$$
B(b,A)=(15bd)^{2\cdot10^8d}(1+A+\log D_K)
      +(15bd)^{4\cdot10^{15}d}.
$$

| Case | Hypotheses | Conclusion |
|---|---|---|
| Smooth plane | $G$ homogeneous in three variables of degree $N\ge4$, smooth as below, $G(P)=0$, $P_i\ne0$ | $h(P_j/P_i)\le B(N,A)$ for every $j$ |
| Superelliptic | $s^N=f(t)$ with $s,t\in K$, $f$ squarefree of degree $m$, and the numerical conditions below | $h(t)\le B(m+1,A)$ |

In `Statements.EffectiveMordellSharp 22–26` smoothness asks that some partial derivative be nonzero at **every** nonzero vector over the algebraic closure. The superelliptic conditions are $N\ge2$ and the existence of a natural number $a$ with $a(N-1)\ge3$ and $m=aN$ or $m+1=aN$. For instance, $N=2$ admits degrees five and six with $a=3$. The superelliptic conclusion bounds the input $t$ alone (`Statements.EffectiveMordellSharp 73–83`).

### Why these two equations can share an estimate

The common input in `P.M40876 13–32` is a polynomial $F(U,V,Z)$, monic of degree $N$ in $Z$, irreducible over the algebraic closure, with the coefficient of $Z^i$ homogeneous of degree $a(N-i)$. Take norms in the algebra obtained by adjoining a root in $Z$. The two polynomials whose norms matter are

$$
F_Z,\qquad \alpha F_U+\beta F_V+\lambda F_Z,
$$

where $\lambda$ is homogeneous of degree $a-1$ in $U,V$. Every common divisor $H_0$ of the norms must satisfy

$$
\deg H_0 + 2N < aN(N-1).
$$

Both special cases arrange $\deg H_0=0$, so the strict inequality reduces to $2<a(N-1)$. This explains both numerical cutoffs.

**Smooth case.** Pick $u,v\in\{0,\ldots,N\}$ with $G(u,1,v)\ne0$ (`P.M35957 29–30`). The substitution in `P.M00464 9–14` is

$$
F(U,V,Z)=G(U+uZ,Z,V+vZ)/G(u,1,v).
$$

It makes the polynomial monic with $a=1$. The argument at `P.M63173 17–38` selects $0\le r\le2N^3$ with $(\alpha,\beta,\lambda)=(1,r,r^2)$. It uses smoothness to rule out a common divisor of positive degree. With $c=100(N+1)^6$, the reduction in `P.M95515 45–64` and `P.M95515 86–97` supplies the alternatives stated in `P.M60174 14–20`. Either the ratio height is at most $c(1+A)$, or there is a solution $F(1,t,s)=0$ giving the bound $c(1+A+h(t))$. Thus the argument does not need every original point to lie in a single affine chart.

**Superelliptic case.** Homogenize $f$ to degree $aN$ and order the variables so that $f^{\mathrm{hom}}(1,t)=f(t)$. Set $F=Z^N-f^{\mathrm{hom}}(U,V)$ (`P.M75171 10–13`). Choose $0\le r\le m$ with $f(r)\ne0$ and take $(\alpha,\beta,\lambda)=(1,r,0)$ (`P.M02763 9–10` and `P.M02763 27–36`). The degree-zero common-divisor lemma `P.M84093 137–140` uses squarefreeness and the restriction to the two possible degrees. Substitution gives the transformed solution with the original $s,t$. The coefficient cost is bounded by $(m+2)(1+A)$ (`P.M60174 7–12` and `P.M02763 37–51`).

**Arithmetic input.** With $Y=15aNd$ and $\Sigma$ the sum of heights of the transformed coefficients and auxiliary data, `P.M92723 8–9` and `P.M97649 7–11` give

$$
h(t)\le Y^{16\cdot10^7d}(1+\Sigma+\log D_K)+Y^{31\cdot10^{14}d}.
$$

In `P.M73700 38–62` a putative violation leads to a prime and $d$ maps into Witt vectors, with vanishing on the combined coordinates. The prescribed product of the maps is the norm (`P.M56484 132–138`). The local construction provides a contradictory nonvanishing witness. The explicit powers are obtained at `P.M73700 83–105`. For superelliptic equations $aN\le m+1$ and the coefficient cost contributes one power of the final base (`P.M73700 117–140`). In the smooth case $c\le(15Nd)^6$ pays for both the coefficient and ratio comparisons (`P.M73700 142–171`).

#### From $16\cdot10^7d$ to $2\cdot10^8d$

[`WeightedHeightLinearDegreeExponents`](../Edition/P/Arithmetic/E/ExplicitCurveHeightStatementsPart3.lean#L14-L15) (`v406768`, `P.M92723 8–9`) is the displayed bound above. In [`WeightedParameterHeightBound`](../Edition/P/Arithmetic/E/ExplicitCurveHeightStatements.lean#L12-L17) (`w371349`, `P.M97649 7–11`) the quantity $\Sigma$ is the sum

$$
S=\textstyle\sum h(\text{coefficients of }G\in K[U,V][Z])+h(\alpha)+h(\beta)+\sum h(\text{coefficients of }\lambda),
$$

so the bound reads $T\le M(1+S+L)+B$ with $T=h(t)$, $L=\log D_K$, $M=Y^e$, $B=Y^g$, $e=16\cdot10^7d$ and $g=31\cdot10^{14}d$. Both final statements are obtained from it by one real inequality, [`transfer`](../Edition/P/Arithmetic/E/ExplicitCurveHeightProofsPart2.lean#L113-L121) (`P.M73700 107–115`). Its hypotheses are $X\ge2$, $H,L,M\ge0$, $M\le X^e$, $B\le X^g$ and

$$
S\le X^k(1+H),\qquad T\le M(1+S+L)+B,\qquad h\le X^k(1+H+T).
$$

It concludes $h\le X^{e'}(1+H+L)+X^{g'}$ whenever $e+2k+2\le e'$ and $g+k\le g'$. Here $H$ is the coefficient sum $A$ of the original equation, $X$ is the final base, $e'=2\cdot10^8d$ and $g'=4\cdot10^{15}d$. The first inequality is the cost of the change of model and the third returns from the transformed solution to the original quantity $h$.

Put $T_0=T-B$ and $h_0=h-X^kB$. Now $T_0\le M(1+S+L)$ and $h_0\le X^k(1+H+T_0)$, so we can apply the version without the additive term, [`EffectiveMordell3.transfer`](../Edition/P/Arithmetic/E/EffectiveMordellHeightTransferPart2.lean#L104-L122) (`P.M34002 99–117`). Put $\Lambda=1+H+L$. Since $X\ge2$, every power of $X$ is at least 1, and

$$
1+S+L\le2X^k\Lambda,\qquad T_0\le2X^{e+k}\Lambda,\qquad 1+H\le X^{e+k}\Lambda.
$$

Adding the last two gives $1+H+T_0\le3X^{e+k}\Lambda\le X^{e+k+2}\Lambda$, because $X^2\ge4$. Thus

$$
h_0\le X^k(1+H+T_0)\le X^{e+2k+2}\Lambda\le X^{e'}\Lambda.
$$

Finally $X^kB\le X^{g+k}\le X^{g'}$, so adding this term back gives $h=h_0+X^kB\le X^{e'}\Lambda+X^{g'}$. The main exponent pays $k$ twice, once for the coefficient cost and once for the return to $h$, and pays $2$ for the constant $3$. The constant term pays $k$ once.

| | [Superelliptic](../Edition/P/Arithmetic/E/ExplicitCurveHeightProofsPart2.lean#L123-L146) (`P.M73700 117–140`) | [Smooth plane](../Edition/P/Arithmetic/E/ExplicitCurveHeightProofsPart2.lean#L148-L177) (`P.M73700 142–171`) |
|---|---|---|
| $X$ | $15(m+1)d$ | $15Nd$ |
| $Y\le X$, so $M\le X^e$, $B\le X^g$ | $aN\le m+1$, from $m=aN$ or $m+1=aN$ | $a=1$, so $Y=X$ |
| coefficient cost | $S\le(m+2)(1+A)$ and $m+2\le X$ | $S\le100(N+1)^6(1+A)$ and $100(N+1)^6\le X^6$ |
| $h$ | $h(t)\le X(1+A+h(t))$, the same $t$ | $h(P_j/P_i)\le100(N+1)^6(1+A+h(t))$ |
| $k$ | $1$ | $6$ |
| main exponent | $16\cdot10^7d+4\le2\cdot10^8d$ | $16\cdot10^7d+14\le2\cdot10^8d$ |
| constant exponent | $31\cdot10^{14}d+1\le4\cdot10^{15}d$ | $31\cdot10^{14}d+6\le4\cdot10^{15}d$ |

The coefficient costs are [`SuperellipticHeightReduction`](../Edition/P/Arithmetic/S/SuperellipticHeightReductionStatements.lean#L13-L19) with $c_S(N,m)=m+2$ and [`SmoothPlaneCurveHeightReduction`](../Edition/P/Arithmetic/S/SuperellipticHeightReductionStatements.lean#L21-L29) with $100(N+1)^6$ (`P.M60174 7–20`). In the smooth case $X\ge15N$ as $d\ge1$, and $N\ge4$ gives $15N\ge10(N+1)$, so $N+1\le X/10$ and $100(N+1)^6\le X^6/10^4$. The other smooth alternative, $h(P_j/P_i)\le100(N+1)^6(1+A)$, needs only $X^6\le X^{2\cdot10^8d}$. The gaps $e'-e=4\cdot10^7d$ and $g'-g=9\cdot10^{14}d$ are at least $4\cdot10^7$ and $9\cdot10^{14}$, far more than the $2k+2\le14$ and $k\le6$ the transfer uses.

## Project 06 · AllDegrees

The [second entry point](../EntryPoints/project-06/EffectiveMordellSharpB.lean#L27-L38) uses a different dependence on the field. For a bivariate $G\in K[X,Y]$ of total degree at most $\delta$, take $H$ bounding **each** coefficient height and choose an embedding into $\overline{\mathbb Q}$. Define

$$
T_K=\frac{\log D_K}{d}+(1+\log d)^{2^{55}},\qquad
L_S=\frac{1}{d}\sum_{\mathfrak p\in S}\log\operatorname{Norm}(\mathfrak p).
$$

Both conclusions hold for every coordinate of $P\in K^2$ satisfying $G(P)=0$ (`Statements.EffectiveMordellSharp 100–111`).

* **Mordell** gives $h(P_j)\le\delta^{2^{420}}(H+T_K)$ under `HasLargeHeight`. This is the irreducible function-field model with genus at least two from `Statements.EffectiveMordellSharp 53–66`. See [Effective Mordell](EffectiveMordell.md) for the interpretation of genus.
* **Siegel** gives $h(P_j)\le\delta^{2^{420}}(H+L_S+T_K)$. Here $S$ is a finite set of nonzero prime ideals of $\mathcal O_K$ and both coordinates must be integral outside $S$. The irreducible function-field model has genus $g$ and $n$ distinct places where either generator $x$ or $y$ has a pole (`Statements.EffectiveMordellSharp 90–93`). It requires $2g+n>2$. Thus a genus-zero model needs at least three such places, a genus-one model at least one. A pole shared by both functions counts once.

The distinction from project 03 is especially visible in the exponent of $\delta$. It is fixed as $K$ varies. This does not imply that the resulting numerical bound is smaller for every fixed equation and field.

### One vanishing rule for both proofs

The two assembly steps `P.M48073 6` and `P.M83497 8` both supply `w302021`. This is the uniform estimate `w091420` in `P.M65108 7–8`, proved at `P.M89969 56–59`. For $k\ge5$ there is a natural number $B\le k^{2^{406}}$ that works over every number field once the real parameter $J$ satisfies $J\ge B T_K$.

<!-- passage-translation:start -->
#### Where the exponent 406 comes from

The [uniform rule](../Edition/P/Arithmetic/U/UniformWittVanishingStatement.lean#L12-L18)
chooses $B$ **before** the number field $K$ and the real parameter $J$.
In project 06, [`uniform_witt_vanishing_holds`](../Edition/P/Arithmetic/W/WittVanishingTowerEstimate.lean#L61-L64) (`w302021`)
takes `w589510 2 5 k` for $B$ and discharges two different obligations.

**The size of $B$.** Write $U(z)=2^{2^z}$. Then $U(z+1)=U(z)^2$.
[The proof](../Edition/P/Arithmetic/W/WittVanishingTowerEstimate.lean#L45-L59)
uses this identity twice.

1. For $k\ge2$, take the least natural $z$ with $k\le U(z)$.
   If $z=0$, then $U(z)=2\le k^2$. Otherwise $U(z-1)<k$, so
   $U(z)<k^2$. This is `v607117` (`P.M89969:40–46`).
2. [The growth lemma](../Edition/P/Arithmetic/W/WittVanishingTowerEstimate.lean#L17-L43)
   `w810823` (lines 12–38) requires a starting index of at least 20
   and adds 385. Apply it at $z+20$, using $k\le U(z)\le U(z+20)$.
   This gives $B\le U(z+405)$.
3. Now use the upper bound on $U(z)$ in `w713612` (lines 48–54).

$$
B\le U(z+405)=U(z)^{2^{405}}\le(k^2)^{2^{405}}=k^{2^{406}}.
$$

The 20 and 385 come from the growth estimate. The final increment
comes from squaring $k$.

**The height threshold.** The field factor `w093581 K` is
[exactly $T_K$](../Edition/P/Arithmetic/E/ExplicitPlaneCurveHeightStatements.lean#L12-L13).
The comparison in `P.M65108:10–13` bounds the smaller expression
$1+\log d+(\log D_K)/d$ by $T_K$. In the final application
(`P.M89969:56–59`), [`level_two_constant_le_two_pow`](../Edition/P/Arithmetic/W/WittVanishingTowerEstimate.lean#L15) (`w469889`)
bounds the required exponent at level two by $2^{55}$. Since
$1+\log d\ge1$, replacing the exponent by $2^{55}$ can only increase
the required height. Thus $J\ge B T_K$ suffices for the
[nonzero vanishing rule](../Edition/P/NumberFields/N/NumberFieldWittVanishingReductions.lean#L37-L46)
with index sets of sizes five and two.
<!-- passage-translation:end -->

The rule applies to five integral coordinates and two polynomial relations, subject to degree, size and norm bounds. Given also a controlled nonzero $M\in\mathcal O_K$, it produces a prime $p>k$ and **one** map $\sigma:\mathcal O_K\to W_p$ into the Witt vector ring used by the proof. The image of $M$ is a unit, and a specified space of polynomials vanishes at the mapped coordinates (`P.M47063 10–15` and `P.M47063 23–38`). Both proofs use a local construction at that same map to obtain a polynomial in the space with nonzero value. Compare `P.M76642 67–77` with `P.M24416 79–96`.

### Mordell and the exponent of the degree

The change of model in `P.M40062 93–99` uses $a=28\delta^9$ and $2\le N\le\delta$. With $T_0=1+\log d+(\log D_K)/d\le T_K$ (`P.M57941 7`, `P.M88203 8` and `P.M65108 10–13`), its transformed height cost is at most $(\delta+2)^{210}(H+T_0)$. An original coordinate either satisfies this estimate already or has height at most $(\delta+2)^6(H+1+h(t))$ for a transformed solution.

The height lemma `P.M76642 79–84` multiplies the transformed cost plus $T_K$ by the explicit product in `P.M40062 104–105`. To see how $2^{406}$ from the selection rule enters, put $u=a+N+2$. The degree parameter satisfies $k\le u^8$, and $u\le\delta^{14}$ (`P.M55606 10–28` and `P.M55606 46–54`). For $B\le k^q$ the whole product is bounded by $\delta^{14(59+8q)}$. At $q=2^{406}$ the final transfer uses

$$
14(59+8\cdot 2^{406})+434\le2^{420}.
$$

The two cases and the use of the height lemma are at `P.M55606 99–123`.

### Why Siegel needs only $2g+n>2$

The model in `P.M41258 60–66` chooses $t=x-\kappa y$ with $0\le\kappa\le\delta$ and scales $y$ by a nonzero constant. If $x,y$ are regular at a place, so is $t$. Conversely the monic equation forces the scaled $y$ to be regular wherever $t$ is, and $x=t+\kappa y$ is then regular too. Thus $t$ has exactly $n$ distinct poles (`P.M49836 108–121`). The corresponding arithmetic coordinate $t_0=P_0-\kappa P_1$ is integral outside $S$ (`P.M49836 150–153`).

Let $N$ be the degree of $t$, let $D_\infty$ count its poles with multiplicity, and let $I$ count them once each. The divisor used here is

$$
R=\operatorname{div}(dt)+D_\infty+I,\qquad
\deg R=2g-2+N+n>N.
$$

At a pole of order $e$, the coefficient $-e-1$ of $\operatorname{div}(dt)$ cancels against $e+1$. Over a finite value the coefficient of $R$ is the ramification index minus one. See `P.M60444 47–71` and `P.M60444 87–111`. This calculation accommodates multiple poles. The [plane curve argument](MordellPlaneCurves.md) with simple poles instead obtains a degree greater than $2N$ using $g\ge2$.

For a suitable generator $s$, choose an integer $\ell$ avoiding the negative residues of $ds/dt$ above a finite set containing the finite branch values. This prevents cancellation when taking the norm of $\ell+ds/dt$ (`P.M60444 150–166`). Its denominator must have degree at least $\deg R$, hence greater than $N$ (`P.M60444 270–277` and `P.M04125 23–27`). The corresponding polynomial condition in `P.M79584 26–32` requires $\deg H_0+N<\deg D_0$ for every common divisor of the norms of $F_Z$ and $\ell F_Z-F_T$, where $D_0$ is the first norm. Here $F_T$ differentiates the coefficients of $F$ in $K[T]$ (`P.M67629 10`). The conversion is applied in `P.M49836 136–146`.

To see where $S$ enters the arithmetic argument, read `P.M41258 17–29`. After a shift $0\le j\le d$ ensuring $|\phi(t_0+j)|\ge1/2$ at every complex embedding, the proof writes

$$
t_0+j=x_0/w^{2N},\qquad m_0=u_1x_0+u_2w
$$

with integral entries and $x_0,w,m_0$ nonzero. The size bounds include $L_S$. A fifth coordinate supplies the transformed curve equation. These two relations are the inputs to the vanishing rule (`P.M79584 21–23`, `P.M24416 117–122` and `P.M24416 155–163`). The resulting height estimate is stated in `P.M41258 53–58`. The final transfer in `P.M49836 154–183` uses $2+1000+1000+379+41\cdot2^{406}\le2^{420}$, leaving the $L_S$ term visible in the conclusion.

## Three proof chains, unpacked

The sections above compress three substantial arguments into a few displays. This section expands them in the order the files prove them. *Proved* below means proved in the cited reading file. *Imported* means a named lemma or `Prop` used there but proved elsewhere. Line links are to the reading edition of the project named in the heading.

### A. Project 03: both cases discharge the same `R` obligation

#### A.1 The common obligation

The target is not a theorem but a structure field. [`WeightedMonicForm`](../Edition/P/Arithmetic/N/NumberFieldCurveHeightStatements.lean#L19-L24) records that $F$ is monic of degree $N$ in the root variable $Z$ and that the $Z^i$ coefficient is homogeneous of degree $a(N-i)$ in the binary variables. [`normInAdjoinRoot`](../Edition/P/Arithmetic/N/NumberFieldCurveHeightStatements.lean#L24-L30) is the norm from the algebra obtained by adjoining a root of $F$. The directional derivative is **coefficientwise** in $U,V$: $\alpha,\beta$ differentiate the coefficients of $F$, while only $\lambda F_Z$ differentiates in $Z$. [`WeightedCurveData.R`](../Edition/P/Arithmetic/N/NumberFieldCurveHeightStatements.lean#L32-L39) is the obligation both packagings must supply:

$$
h\mid \operatorname{Norm}(F_Z),\quad
h\mid \operatorname{Norm}(\alpha F_U^{\mathrm{coef}}+\beta F_V^{\mathrm{coef}}+\lambda F_Z)
\ \Longrightarrow\
\deg h+2N<aN(N-1).
$$

Geometric irreducibility over $\overline F$ is a second field of the same structure, alongside $1\le a$ and $2\le N$. Neither packaging proves the height bound itself; each only builds this data and a coefficient-cost estimate, after which the arithmetic theorem applies.

#### A.2 Smooth plane case: shear, then choose the direction

**Step 1: a small nonvanishing chart point.** [`exists_bounded_nat_pair_eval_ne_zero`](../Edition/P/Arithmetic/N/NonvanishingIntegerChartPoint.lean#L34-L35) gives naturals $u,v\le N$ with $G(u,1,v)\ne0$. The proof is by contradiction on the grid $\{0,\dots,N\}^2$: substituting $(X_0,1,X_1)$ gives $Q$ of degree at most $N$ in each variable ([lines 51–58](../Edition/P/Arithmetic/N/NonvanishingIntegerChartPoint.lean#L51-L58)), so vanishing on the $(N+1)\times(N+1)$ grid forces $Q=0$; homogeneity gives vanishing wherever $r_1\ne0$. Hence $X_1G$ vanishes
everywhere. Over the infinite field this gives $X_1G=0$ as a polynomial, so $G=0$ ([lines 64–79](../Edition/P/Arithmetic/N/NonvanishingIntegerChartPoint.lean#L64-L79)).

**Step 2: shear and normalize.** [`chart2` and `normalizedSpecialization`](../Edition/P/Arithmetic/P/PlaneCurveShearChart.lean#L15-L20) send $G$ to $G(U+uZ,Z,V+vZ)$ and divide by $G(u,1,v)$, exactly the substitution displayed above. That the result is `WeightedMonicForm 1 N` is **imported** (`coord_dual_masked_pushforward`, traced in A.4), used at ([`PlaneCurveChartCommonDivisorDegree` lines 27–30](../Edition/P/Arithmetic/P/PlaneCurveChartCommonDivisorDegree.lean#L27-L30)).

**Step 3: choose $j\le 2N^3$.** [`exists_direction_common_divisor_degree_lt`](../Edition/P/Arithmetic/P/PlaneCurveChartCommonDivisorDegree.lean#L22-L26) states the conclusion with $(\alpha,\beta,\lambda)=(1,j,j^2)$: every common divisor $h$ of the two norms has $\deg h+2N<1\cdot N(N-1)$. The proof has three inputs, all imported by name; A.4 follows their proofs:

| Input | Role |
|---|---|
| `resultant_derivative_ne_zero` | $\operatorname{Norm}(F_Z)\ne0$, from monic $F$ and geometric irreducibility |
| `masked_pushforward_gradient_ne_zero` | smoothness of $G$ transported to the chart |
| `exists_direction_nonzero_over_discriminant` | some $j\le2N^3$ with no common zero of the combined system over the discriminant locus |

Given such a $j$, suppose $h$ divides both norms. The first norm is homogeneous ([line 32](../Edition/P/Arithmetic/P/PlaneCurveChartCommonDivisorDegree.lean#L32-L32)), so the imported `common_divisor_degree_zero_of_no_common_zero` (also traced in A.4) reduces the proof to excluding a simultaneous zero of both binary norms at a
nonzero pair over the algebraic closure. Vanishing of the second norm there gives
a root of the specialized polynomial where its directional derivative vanishes.
This ([lines 36–39](../Edition/P/Arithmetic/P/PlaneCurveChartCommonDivisorDegree.lean#L36-L39)) contradicts the choice of $j$. Hence $\deg h=0$, and the strict inequality is pure arithmetic: writing $N=k+4$ (using $N\ge4$), $2N<N(N-1)$ by `nlinarith` ([lines 40–43](../Edition/P/Arithmetic/P/PlaneCurveChartCommonDivisorDegree.lean#L40-L43)). This explains the cutoff $N\ge4$ in the degree inequality: with $a=1$ and $\deg h=0$ it is exactly $2<N-1$.

**Step 4: packaging and cost.** [`plane_curve_packaging_sixth_power`](../Edition/P/Arithmetic/S/SmoothPlaneCurveReduction.lean#L50-L57) obtains $u,v$ from Step 1 and $j$ from Step 3, then assembles the data ([lines 67–69](../Edition/P/Arithmetic/S/SmoothPlaneCurveReduction.lean#L67-L69)): $a=1$, $\alpha=1$, $\beta=j$, $\lambda=C(j^2)$ (constant, hence homogeneous of degree $a-1=0$), with `R` discharged by Step 3. The transformed coefficient sum is **imported** (`nested_coeff_height_sum_masked_pushforward_le`, line 58). Locally proved is only the cost of the auxiliary data: $j\le2N^3\le2(N+1)^6$ and $j^2\le4(N+1)^6$ against $Q=(N+1)^6$ ([lines 70–82](../Edition/P/Arithmetic/S/SmoothPlaneCurveReduction.lean#L70-L82)), $\operatorname{ht}(j)\le j$ and $\operatorname{ht}(j^2)\le j^2$ ([lines 83–87](../Edition/P/Arithmetic/S/SmoothPlaneCurveReduction.lean#L83-L87), from $\operatorname{ht}(n)\le n$, proved at lines 28–35 via $\log2\le1$), and $\operatorname{ht}(1)=0$. The two alternatives for an original point — direct ratio bound, or a transformed solution $F(1,t,s)=0$ — come from the imported `height_ratio_bound_or_affine_chart` ([lines 91–102](../Edition/P/Arithmetic/S/SmoothPlaneCurveReduction.lean#L91-L102)).

#### A.3 Superelliptic case: the norms are explicit powers

**Step 1: homogenize.** [`superellipticPolynomial`](../Edition/P/Arithmetic/P/PureRootCoverPolynomial.lean#L16-L19) is $Z^N-C(\mathrm{swappedHomogenize}\ f\ n)$ with $n=aN$. The homogenization is homogeneous of degree $n$ and satisfies $\mathrm{swappedHomogenize}\ f\ n\ (1,t)=f(t)$ ([lines 21–31](../Edition/P/Arithmetic/P/PureRootCoverPolynomial.lean#L21-L31)); $F$ is monic of degree $N$ and `WeightedMonicForm a N` ([lines 40–60](../Edition/P/Arithmetic/P/PureRootCoverPolynomial.lean#L40-L60)), and evaluation at $(1,t)$ gives $s^N-f(t)$ ([lines 62–64](../Edition/P/Arithmetic/P/PureRootCoverPolynomial.lean#L62-L64)).

**Step 2: choose $\beta$.** [`exists_nat_le_degree_eval_ne_zero`](../Edition/P/Arithmetic/S/SuperellipticPackaging.lean#L14-L21) gives $j\le m$ with $f(j)\ne0$: otherwise $f$ vanishes at $m+1$ distinct points, more than its degree, so $f=0$. Take $(\alpha,\beta,\lambda)=(1,j,0)$; $\lambda=0$ is homogeneous of degree $a-1$, as it is homogeneous of every degree.

**Step 3: compute both norms.** Here everything is proved in [`SuperellipticCommonDivisorDegree`](../Edition/P/Arithmetic/S/SuperellipticCommonDivisorDegree.lean#L158-L171):

$$
F_Z=NZ^{N-1},\qquad
\operatorname{Norm}(F_Z)=N^N\operatorname{Norm}(\zeta)^{N-1},
$$

$$
\alpha F_U^{\mathrm{coef}}+\beta F_V^{\mathrm{coef}}+\lambda F_Z
=-C\bigl(\partial_0\tilde f+j\,\partial_1\tilde f\,\bigr),
\qquad
\operatorname{Norm}(\cdots)=\bigl(-(\partial_0\tilde f+j\,\partial_1\tilde f)\bigr)^N,
$$

where $\zeta$ is the root in the adjoin-root algebra and $\tilde f=\mathrm{swappedHomogenize}\ f\ n$. The second line uses that the coefficient partials of $F$ are just $-\partial_i\tilde f$ (only the constant coefficient is nonconstant in $U,V$), and that the norm of a constant $u$ is $u^N$ ([lines 149–152](../Edition/P/Arithmetic/S/SuperellipticCommonDivisorDegree.lean#L149-L152)).

**Step 4: no prime divides both.** It suffices to show any common divisor $h$ is a unit, for then $\deg h=0$ ([lines 187–195](../Edition/P/Arithmetic/S/SuperellipticCommonDivisorDegree.lean#L187-L195)). Otherwise take a prime $\pi\mid h$ ([lines 196–198](../Edition/P/Arithmetic/S/SuperellipticCommonDivisorDegree.lean#L196-L198)). From $\pi\mid\operatorname{Norm}(F_Z)$ and $N^N$ a unit, $\pi\mid\operatorname{Norm}(\zeta)$, hence $\pi\mid\tilde f$ since $\operatorname{Norm}(\zeta)^N=\tilde f^{\,N}$ ([lines 153–157](../Edition/P/Arithmetic/S/SuperellipticCommonDivisorDegree.lean#L153-L157) and [lines 199–206](../Edition/P/Arithmetic/S/SuperellipticCommonDivisorDegree.lean#L199-L206)). From $\pi\mid\operatorname{Norm}(\text{directional})$, $\pi$ divides the directional derivative itself (line 207). The contradiction is [`no_common_prime_dvd_form_and_directional`](../Edition/P/Arithmetic/S/SuperellipticCommonDivisorDegree.lean#L72-L139), proved in five moves:

1. Dehomogenize ($X_0\mapsto1$, $X_1\mapsto X$; $\tilde f\mapsto f$).
Euler's identity $X_0\partial_0\tilde f+X_1\partial_1\tilde f=n\tilde f$ dehomogenizes to the identity the file computes by `ring`:

   $$
   \mathrm{dehom}(\partial_0\tilde f+C(\beta)\partial_1\tilde f)
   =n\,f+(C(\beta)-X)f'.
   $$

2. Squarefreeness makes $f$ coprime to $f'$ (separability over a perfect field).
3. $f(\beta)\ne0$ makes $f$ coprime to $C(\beta)-X$, since $X-C(\beta)$ is
irreducible and would divide $f$ exactly when $\beta$ is a root.
4. Hence $\mathrm{dehom}(\pi)$, dividing both $f$ and
$nf+(C(\beta)-X)f'$, divides $(C(\beta)-X)f'$ and is a unit.
5. But $\tilde f_n=X_0^{\,n-\deg f}\tilde f_{\deg f}$ and primality force
$X_0\mid\pi$ ([lines 111–128](../Edition/P/Arithmetic/S/SuperellipticCommonDivisorDegree.lean#L111-L128)): the alternative $\pi\mid\tilde f_{\deg f}$ would, after dehomogenizing and using $\tilde f_{\deg f}(0,1)=\text{leading coefficient}\ne0$ (lines 62–65), force $\pi$ to be a unit, contradicting its primality.

Finally the two degree cases are separated by evaluation at $(0,1)$: if $n=\deg f$ then $X_0\mid\pi\mid\tilde f_n$ evaluates to $0$, contradiction; if $n=\deg f+1$ then $X_0\mid\pi\mid\partial_0\tilde f+j\partial_1\tilde f$, and $\partial_0(X_0\tilde f_{\deg f})$ still evaluates to $\tilde f_{\deg f}(0,1)\ne0$, contradiction ([lines 132–139](../Edition/P/Arithmetic/S/SuperellipticCommonDivisorDegree.lean#L132-L139)). This uses the full restriction $m=aN$ or $m+1=aN$. The irreducibility lemma
in Step 5 also takes this disjunction.

**Step 5: packaging.** [`superelliptic_packaging_add_two`](../Edition/P/Arithmetic/S/SuperellipticPackaging.lean#L23-L41) assembles the data with `R` from Step 4: $\deg h=0$, and $2N<3N\le a(N-1)N=aN(N-1)$ by multiplying $3\le a(N-1)$ by $N$. Geometric irreducibility is **imported** (`irreducible_superelliptic_over_alg_closure`, line 36). The coefficient cost is proved: the nested coefficient-height sum of the transformed polynomial is at most the coefficient-height sum of $f$ ([`PureRootCoverPolynomial` lines 107–134](../Edition/P/Arithmetic/P/PureRootCoverPolynomial.lean#L107-L134)), $\operatorname{ht}(j)\le m$ ([`SuperellipticPackaging` lines 47–52](../Edition/P/Arithmetic/S/SuperellipticPackaging.lean#L47-L52)), giving $c=m+2$; and the solution is preserved, $s^N-f(t)=0$ (line 56).

So the two numerical hypotheses are the same inequality read twice: $\deg h=0$ reduces `R` to $2<a(N-1)$; the smooth chart uses $a=1$, hence $N\ge4$; superellipticity allows general $a$, hence $a(N-1)\ge3$.

| | Smooth plane | Superelliptic |
|---|---|---|
| $(\alpha,\beta,\lambda)$ | $(1,j,j^2)$, $j\le2N^3$ | $(1,j,0)$, $j\le m$, $f(j)\ne0$ |
| Why no nonconstant common divisor | imported selection lemma + smoothness | explicit norms + Euler + coprimality |
| $\deg h$ | $0$, then $N\ge4$ | $0$, then $a(N-1)\ge3$ |
| Cost $c$ | $100(N+1)^6$ | $m+2$ |

#### A.4 The four lemmas behind Step 3 of A.2

Step 3 of A.2 rests on four lemmas proved in other files of project 03: the three in its table and the divisor criterion. This subsection follows each proof. Notation: $k$ is the base field (`F` in Lean) and $\bar k$ its algebraic closure. As in A.1, $F$ is a polynomial in the root variable $Z$ with coefficients in $k[U,V]$; in the application it is the normalized chart polynomial of Step 2, with $a=1$. Write $\Delta=\operatorname{Norm}(F_Z)$. For $x,y,z\in\bar k$, $F(x,y,z)$ means: set $(U,V)=(x,z)$ and $Z=y$. In Lean this is [`value2`](../Edition/P/Arithmetic/P/PlaneCurveShearChart.lean#L22) applied to the base change [`lift`](../Edition/P/Arithmetic/P/PlaneCurveShearChart.lean#L24-L25); the root variable is the middle argument.

**Why $\Delta\ne0$.** [`resultant_derivative_ne_zero`](../Edition/P/Arithmetic/R/ResultantWithDerivativeNonzero.lean#L14-L15) assumes characteristic zero, $F$ monic, and $F$ irreducible in $\bar k[U,V][Z]$. It never computes the norm. It compares it with a resultant.

1. Let $K$ be the fraction field of $\bar k[U,V]$. A monic polynomial that is irreducible over $\bar k[U,V]$ stays irreducible over $K$, so $F$ is irreducible in $K[Z]$ ([lines 24–28](../Edition/P/Arithmetic/R/ResultantWithDerivativeNonzero.lean#L24-L28)).
2. $K$ has characteristic zero ([lines 22–23](../Edition/P/Arithmetic/R/ResultantWithDerivativeNonzero.lean#L22-L23)), so it is perfect and the irreducible $F$ is separable: $F$ and $F_Z$ are coprime in $K[Z]$ ([lines 29–31](../Edition/P/Arithmetic/R/ResultantWithDerivativeNonzero.lean#L29-L31)).
3. The map $k[U,V]\to K$ is injective, so it preserves the degrees of $F$ and $F_Z$ and carries $\operatorname{Res}(F,F_Z)$ to the resultant of the two images. Over a field, a zero resultant excludes coprimality. Hence $\operatorname{Res}(F,F_Z)\ne0$ in $k[U,V]$ ([lines 32–38](../Edition/P/Arithmetic/R/ResultantWithDerivativeNonzero.lean#L32-L38)).
4. $F$ has positive degree, since a monic polynomial of degree zero is $1$, and a unit is not irreducible ([lines 39–43](../Edition/P/Arithmetic/R/ResultantWithDerivativeNonzero.lean#L39-L43)). So there are $p,q$ with $Fp+F_Zq=\operatorname{Res}(F,F_Z)$ ([lines 44–45](../Edition/P/Arithmetic/R/ResultantWithDerivativeNonzero.lean#L44-L45)). Modulo $F$ this reads $\overline{F_Z}\cdot\bar q=\operatorname{Res}(F,F_Z)$ in $k[U,V][Z]/(F)$ ([lines 46–49](../Edition/P/Arithmetic/R/ResultantWithDerivativeNonzero.lean#L46-L49)).
5. The quotient is free over $k[U,V]$, with the power basis ([line 50](../Edition/P/Arithmetic/R/ResultantWithDerivativeNonzero.lean#L50)), and the norm of a scalar $r$ is $r^m$, where $m$ is the rank. Taking norms gives $\Delta\cdot\operatorname{Norm}(\bar q)=\operatorname{Res}(F,F_Z)^m\ne0$. So $\Delta\ne0$ ([lines 51–56](../Edition/P/Arithmetic/R/ResultantWithDerivativeNonzero.lean#L51-L56)).

At the call site the irreducibility hypothesis comes from [`irreducible_lift_masked_pushforward`](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L215-L216) ([line 29 of the chart argument](../Edition/P/Arithmetic/P/PlaneCurveChartCommonDivisorDegree.lean#L29)). Its proof has three parts.

**Why smoothness makes a homogeneous polynomial irreducible.** [`irreducible_of_gradient_ne_zero`](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L143-L145) works over an algebraically closed field. It assumes $G$ homogeneous and some partial derivative nonzero at every nonzero point.

1. A constant polynomial has all derivatives zero. So $G$ is not constant and not a unit ([lines 146–155](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L146-L155)).
2. Suppose $G=ab$ with neither factor a unit. Both factors are nonzero. Each has positive total degree ([lines 130–136](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L130-L136) and [lines 159–164](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L159-L164)).
3. The top homogeneous component of a product is the product of the top components ([lines 101–103](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L101-L103)). Since $G$ is homogeneous, $G$ equals that product ([lines 165–169](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L165-L169)).
4. The next paragraph gives a nonzero point where both top components vanish. At that point every partial derivative of the product vanishes by the product rule ([lines 173–179](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L173-L179)).

That contradicts smoothness. So one factor is a unit, and $G$ is irreducible.

**Why the two top components have a common nonzero zero.** [`exists_nonzero_common_zero2`](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L54-L57) is a dimension count. It takes two polynomials in at least three variables. Both vanish at the origin. The field is an algebraically closed extension.

1. Suppose their only common zero is the origin. The ideal they generate then has radical equal to the maximal ideal of the origin ([lines 59–80](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L59-L80)).
2. So that maximal ideal is the only minimal prime over the generated ideal ([lines 81–83](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L81-L83)).
3. A height bound for minimal primes bounds its height by the number of generators. That number is two ([lines 84–90](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L84-L90)).
4. Killing the first three variables one at a time gives a strict chain of prime ideals inside it ([lines 16–18](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L16-L18) and [lines 28–36](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L28-L36)).
5. So the height is at least three ([lines 38–52](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L38-L52) and [lines 91–99](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L91-L99)).

The two bounds clash. A positive-degree homogeneous component vanishes at the origin ([lines 138–141](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L138-L141)). So the count applies to both top components ([lines 170–172](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L170-L172)).

**Why irreducibility passes to the normalized chart.** The chart substitution is a ring isomorphism. Its inverse sends the coefficient variables to $X_0-uX_1$ and $X_2-vX_1$. It sends the root variable to $X_1$ ([lines 198–213](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L198-L213)).

1. Base change commutes with the chart substitution. The proof is by induction on the polynomial ([lines 187–196](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L187-L196)).
2. So the lifted normalized chart polynomial is a constant times the image of the base-changed $G$ ([lines 217–223](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L217-L223)).
3. The constant is the inverse of $G(u,1,v)$. It is nonzero by the choice of chart point, hence a unit ([lines 224–226](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L224-L226)).
4. Units and ring isomorphisms preserve irreducibility. Homogeneity and smoothness pass to the algebraic closure with $G$ ([lines 227–228](../Edition/P/Arithmetic/P/PlaneCurveChartIrreducibility.lean#L227-L228)).

The previous parts then finish the proof.

**Why the three derivatives have no common zero on the chart.** [`ProjectiveSmoothnessCondition`](../Edition/P/Arithmetic/N/NumberFieldCurveHeightStatements.lean#L41-L43) says that $G$ is homogeneous of degree $N$ and that at every nonzero $P\in\bar k^3$ some partial derivative $\partial_iG(P)$ is nonzero. [`masked_pushforward_gradient_ne_zero`](../Edition/P/Arithmetic/C/ChartDerivativeChainRule.lean#L106-L109) carries this to the chart: at every nonzero $(x,y,z)\in\bar k^3$, one of $F_U^{\mathrm{coef}}$, $F_V^{\mathrm{coef}}$, $F_Z$ is nonzero.

1. The chart map $\chi$ substitutes $X_0\mapsto U+uZ$, $X_1\mapsto Z$, $X_2\mapsto V+vZ$ ([`chart2`](../Edition/P/Arithmetic/P/PlaneCurveShearChart.lean#L15-L17)). A chain rule holds for every additive map $\delta$ that satisfies the Leibniz rule and kills constants: $\delta(\chi Q)=\sum_j\chi(\partial_jQ)\,\delta(\chi X_j)$, by induction on $Q$ ([lines 37–48](../Edition/P/Arithmetic/C/ChartDerivativeChainRule.lean#L37-L48)).
2. For the two coefficientwise derivatives and for $\partial_Z$ it gives ([lines 63–81](../Edition/P/Arithmetic/C/ChartDerivativeChainRule.lean#L63-L81))

   $$
   (\chi Q)_U^{\mathrm{coef}}=\chi(\partial_0Q),\qquad
   (\chi Q)_V^{\mathrm{coef}}=\chi(\partial_2Q),\qquad
   (\chi Q)_Z=u\,\chi(\partial_0Q)+\chi(\partial_1Q)+v\,\chi(\partial_2Q).
   $$

3. Evaluating $\chi Q$ at $(x,y,z)$ is evaluating $Q$ at $P=(x+uy, y, z+vy)$ ([lines 83–94](../Edition/P/Arithmetic/C/ChartDerivativeChainRule.lean#L83-L94)). If $P=0$ then $y=0$, and then $x=z=0$. So $P\ne0$ ([lines 120–126](../Edition/P/Arithmetic/C/ChartDerivativeChainRule.lean#L120-L126)).
4. $F=c_0\,\chi G$ with $c_0=G(u,1,v)^{-1}\ne0$ ([lines 112–119](../Edition/P/Arithmetic/C/ChartDerivativeChainRule.lean#L112-L119)). Suppose all three values vanish at $(x,y,z)$. The first two identities give $\partial_0G(P)=0$ and $\partial_2G(P)=0$, and then the third leaves $\partial_1G(P)=0$ ([lines 129–141](../Edition/P/Arithmetic/C/ChartDerivativeChainRule.lean#L129-L141)). This contradicts smoothness at $P$ ([lines 127–128](../Edition/P/Arithmetic/C/ChartDerivativeChainRule.lean#L127-L128) and [line 142](../Edition/P/Arithmetic/C/ChartDerivativeChainRule.lean#L142)).

**Why some $j\le2N^3$ works.** [`exists_direction_nonzero_over_discriminant`](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L66-L72) takes $F$ with `WeightedMonicForm 1 N`, $\Delta\ne0$, and the conclusion of the previous lemma. It produces $j\le2N^3$ such that the directional derivative with $(\alpha,\beta,\lambda)=(1,j,j^2)$ is nonzero at every $(x,y,z)$ with $(x,z)\ne(0,0)$, $\Delta(x,z)=0$ and $F(x,y,z)=0$. The proof counts the values of $j$ that can fail.

1. **Base points.** $\Delta$ is homogeneous of degree $N(N-1)$ ([`resultant_isHomogeneous`](../Edition/P/Arithmetic/V/VectorFieldDerivativeHeights.lean#L117-L120), used at [lines 75–76](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L75-L76)) and stays nonzero over $\bar k$ ([lines 77–82](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L77-L82)). Put $p(t)=\Delta(1,t)$. Dehomogenizing is injective on forms of one fixed degree ([`dehomogenize_injective_of_hom`](../Edition/P/Arithmetic/B/BinaryFormsAndSylvesterRank.lean#L73-L84)), so $p\ne0$ ([lines 83–89](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L83-L89)). Also $\deg p\le N(N-1)$, so $p$ has at most $N(N-1)$ distinct roots ([lines 90–92](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L90-L92)). Let $B$ consist of $(0,1)$ and the pairs $(1,t)$ with $p(t)=0$. Then $|B|\le N(N-1)+1$ ([lines 93–97](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L93-L97)).
2. **Points over a base point.** For $b=(b_1,b_2)\in B$ the polynomial $F(b_1,Y,b_2)$ is monic of degree $N$, so it has at most $N$ roots ([lines 98–105](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L98-L105)).
3. **A quadratic in the direction.** For $b\in B$ and $y\in\bar k$ define ([lines 106–109](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L106-L109))

   $$
   Q_{b,y}(T)=F_Z(b_1,y,b_2)\,T^2+F_V^{\mathrm{coef}}(b_1,y,b_2)\,T+F_U^{\mathrm{coef}}(b_1,y,b_2).
   $$

   The value of the directional derivative is $\alpha F_U^{\mathrm{coef}}+\beta F_V^{\mathrm{coef}}+\lambda F_Z$ evaluated at the point ([lines 42–48](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L42-L48)). With $(\alpha,\beta,\lambda)=(1,j,j^2)$ its value at $(b_1,y,b_2)$ is $Q_{b,y}(j)$. This explains the shape $(1,j,j^2)$: a quadratic that is not identically zero has at most two roots $j$.
4. **The count.** Let $J$ be the set of all roots of all $Q_{b,y}$, for $b\in B$ and $y$ a root of $F(b_1,Y,b_2)$ ([lines 110–111](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L110-L111)). Then $|J|\le|B|\cdot N\cdot2\le(N(N-1)+1)\cdot2N$ ([lines 112–121](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L112-L121)). Further $(N(N-1)+1)\cdot2N\le2N^3$, because $N(N-1)+1\le N^2$ for $N\ge1$ and both sides vanish for $N=0$ ([lines 60–64](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L60-L64)). The numbers $0,1,\dots,2N^3$ are $2N^3+1$ distinct elements of $\bar k$, by characteristic zero. One of them, $j$, lies outside $J$ ([lines 122–126](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L122-L126)).
5. **Every zero of $\Delta$ is a multiple of a base point.** Let $(x,z)\ne(0,0)$ with $\Delta(x,z)=0$. If $x=0$, take $c=z^{-1}$, so $(cx,cz)=(0,1)$. Otherwise take $c=x^{-1}$, so $(cx,cz)=(1,z/x)$, and $p(z/x)=x^{-N(N-1)}\Delta(x,z)=0$ by homogeneity ([lines 128–141](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L128-L141); the scaling rule is [lines 15–22](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L15-L22)). In both cases $c\ne0$ and $(cx,cz)\in B$.
6. **Both equations scale.** The $Z^i$ coefficient of $F$ is homogeneous of degree $N-i$, so $F(cx,cy,cz)=c^NF(x,y,z)$ ([lines 24–40](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L24-L40), [lines 142–149](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L142-L149) and [lines 159–160](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L159-L160)). The $Z^i$ coefficient of the directional derivative is homogeneous of degree $N-1-i$ ([lines 150–158](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L150-L158), from [`vector_field_deriv_coeff_homogeneous`](../Edition/P/Arithmetic/V/VectorFieldDerivativeHeights.lean#L84-L86), used as a statement), so its value scales by $c^{N-1}$ ([line 161](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L161)). Now suppose $F(x,y,z)=0$ and the directional derivative also vanishes at $(x,y,z)$. Then $cy$ is a root of $F(cx,Y,cz)$ ([lines 178–180](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L178-L180)), and $Q_{b,cy}(j)=0$ for $b=(cx,cz)$ ([lines 162–163](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L162-L163) and [lines 181–184](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L181-L184)).
7. **The quadratic is not zero.** $(cx,cy,cz)\ne0$ because $cx\ne0$ or $cz\ne0$ ([lines 164–167](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L164-L167)). By the previous lemma, one of the three coefficients of $Q_{b,cy}$ is nonzero ([lines 168–177](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L168-L177)). So $j$ is a root of a nonzero $Q_{b,cy}$, with $b\in B$ and $cy$ a root over $b$. That is, $j\in J$ ([lines 185–186](../Edition/P/Arithmetic/S/ShearCoefficientAvoidsSingularities.lean#L185-L186)). This contradicts the choice of $j$.

So the bound $2N^3$ is a product of three counts: base points, roots over each base point, and roots of a quadratic, with $N(N-1)+1$ rounded up to $N^2$.

**Why no common zero means no nonconstant common divisor.** [`common_divisor_degree_zero_of_no_common_zero`](../Edition/P/Arithmetic/C/CoprimeResultantCriterion.lean#L32-L36) takes a nonzero form $\Delta$ of degree $D$ and any $\Phi\in k[U,V]$ such that $\Phi(x,z)\ne0$ at every $(x,z)\ne(0,0)$ in $\bar k^2$ with $\Delta(x,z)=0$. Then every common divisor $h$ of $\Delta$ and $\Phi$ has total degree $0$. Suppose some $h$ does not. Everything is base-changed to $\bar k$, which is injective on polynomials ([lines 38–43](../Edition/P/Arithmetic/C/CoprimeResultantCriterion.lean#L38-L43)).

1. **Move a non-root to infinity.** $\Delta(1,t)$ is a nonzero polynomial ([lines 44–46](../Edition/P/Arithmetic/C/CoprimeResultantCriterion.lean#L44-L46)), so $\Delta(1,c)\ne0$ for some $c\in\bar k$ ([lines 47–51](../Edition/P/Arithmetic/C/CoprimeResultantCriterion.lean#L47-L51)). Let $\sigma$ substitute $(X_0,X_1)\mapsto(X_1, X_0+cX_1)$ ([lines 52–53](../Edition/P/Arithmetic/C/CoprimeResultantCriterion.lean#L52-L53)). It is undone by $(X_0,X_1)\mapsto(X_1-cX_0, X_0)$ ([lines 54–62](../Edition/P/Arithmetic/C/CoprimeResultantCriterion.lean#L54-L62)). It is linear, so $\sigma\Delta$ is again a form of degree $D$ ([lines 63–68](../Edition/P/Arithmetic/C/CoprimeResultantCriterion.lean#L63-L68)), and $(\sigma\Delta)(0,1)=\Delta(1,c)\ne0$ ([lines 69–74](../Edition/P/Arithmetic/C/CoprimeResultantCriterion.lean#L69-L74)).
2. **The divisor keeps its degree.** $\sigma h$ divides $\sigma\Delta$ ([lines 75–76](../Edition/P/Arithmetic/C/CoprimeResultantCriterion.lean#L75-L76)). It is not constant: otherwise, undoing $\sigma$, $h$ would be constant ([lines 77–87](../Edition/P/Arithmetic/C/CoprimeResultantCriterion.lean#L77-L87)). By [`dehomogenize_degree_of_dvd`](../Edition/P/Arithmetic/B/BinaryFormsAndSylvesterRank.lean#L121-L137), a divisor $h'$ of a form $\Delta'$ of degree $D$ with $\Delta'(0,1)\ne0$ satisfies $\deg_{\mathrm{tot}}h'\le\deg h'(1,t)$. The reason: $\Delta'(0,1)$ is the coefficient of $t^D$ in $\Delta'(1,t)$ ([`eval_zero_one_eq_dehom_coeff`](../Edition/P/Arithmetic/B/BinaryFormsAndSylvesterRank.lean#L86-L94)), so $\Delta'(1,t)$ has degree exactly $D$. Write $\Delta'=h'q$. The total degrees of $h'$ and $q$ add up to $D$, the degrees of $h'(1,t)$ and $q(1,t)$ add up to $D$, and neither one-variable degree exceeds the total degree ([`natDegree_dehomogenize_le`](../Edition/P/Arithmetic/B/BinaryFormsAndSylvesterRank.lean#L96-L104)). So both are equalities. Without step 1 this can fail: $h'=X_0$ divides the form $X_0X_1$, and $h'(1,t)=1$.
3. **A root gives a common zero.** So $(\sigma h)(1,t)$ has positive degree, and it has a root $t\in\bar k$ ([lines 88–91](../Edition/P/Arithmetic/C/CoprimeResultantCriterion.lean#L88-L91)). Unwinding $\sigma$ gives $h(t, 1+ct)=0$ ([lines 92–97](../Edition/P/Arithmetic/C/CoprimeResultantCriterion.lean#L92-L97)). The pair $(t,1+ct)$ is not $(0,0)$, since $t=0$ makes the second entry $1$ ([lines 98–102](../Edition/P/Arithmetic/C/CoprimeResultantCriterion.lean#L98-L102)). As $h$ divides both, $\Delta$ and $\Phi$ vanish at $(t,1+ct)$ ([lines 103–107](../Edition/P/Arithmetic/C/CoprimeResultantCriterion.lean#L103-L107)). This contradicts the hypothesis on $\Phi$.

**Back at the call site.** In [`exists_direction_common_divisor_degree_lt`](../Edition/P/Arithmetic/P/PlaneCurveChartCommonDivisorDegree.lean#L22-L26) the criterion is applied with $\Phi=\operatorname{Norm}(\alpha F_U^{\mathrm{coef}}+\beta F_V^{\mathrm{coef}}+\lambda F_Z)$ ([line 34](../Edition/P/Arithmetic/P/PlaneCurveChartCommonDivisorDegree.lean#L34)). Two further statements connect a zero of $\Phi$ to a point of the chart. Base change commutes with the norm for monic $F$ ([`map_upper_companion`](../Edition/P/Arithmetic/R/ResultantBaseChange.lean#L15-L17)). Over an algebraically closed field, $\operatorname{Norm}(H)$ vanishes at $(x,z)$ exactly when some $y$ has $F(x,y,z)=0$ and $H(x,y,z)=0$ ([`eval_upper_companion_eq_zero_iff`](../Edition/P/Arithmetic/R/ResultantVanishesIffCommonRoot.lean#L73-L74)). Both proofs are traced below. Together they turn a common zero of $\Delta$ and $\Phi$ into a point excluded by the choice of $j$ ([lines 35–39](../Edition/P/Arithmetic/P/PlaneCurveChartCommonDivisorDegree.lean#L35-L39)).

Three coefficient and homogeneity facts come from `P.M17239`. The coefficient formula behind two of them is [`coeff_vector_field_deriv`](../Edition/P/Arithmetic/V/VectorFieldDerivativeHeights.lean#L39-L42): the $Z^i$ coefficient of the directional derivative is $\alpha (F_i)_U+\beta (F_i)_V+\lambda (i+1)F_{i+1}$, where $F_i$ is the $Z^i$ coefficient of $F$.

**Why the coefficient formula holds.** The directional derivative is defined as $\alpha$ times the coefficientwise $U$ derivative, plus $\beta$ times the coefficientwise $V$ derivative, plus $\lambda$ times the $Z$ derivative ([lines 20–25](../Edition/P/Arithmetic/V/VectorFieldDerivativeHeights.lean#L20-L25)).

The $Z^j$ coefficient of a coefficientwise derivative is the partial derivative of the $Z^j$ coefficient, since the defining sum has one term at each index ([lines 30–37](../Edition/P/Arithmetic/V/VectorFieldDerivativeHeights.lean#L30-L37)). The $Z^j$ coefficient of the $Z$ derivative is $(j+1)F_{j+1}$.

Adding the three pieces gives the formula ([lines 39–42](../Edition/P/Arithmetic/V/VectorFieldDerivativeHeights.lean#L39-L42)).

**Why the directional derivative has no terms of degree $N$ or higher.** [`vector_field_deriv_coeff_eq_zero_of_ge`](../Edition/P/Arithmetic/V/VectorFieldDerivativeHeights.lean#L68-L79) says the $Z^i$ coefficient is zero for $i\ge N$. The term $(i+1)F_{i+1}$ vanishes because $F$ has degree $N$. At $i=N$, $F_i$ is the leading coefficient $1$, so both partial derivatives vanish. Above $N$, $F_i$ itself is zero.

**Why each directional derivative coefficient is homogeneous.** [`vector_field_deriv_coeff_homogeneous`](../Edition/P/Arithmetic/V/VectorFieldDerivativeHeights.lean#L84-L113) assumes $a\ge1$ and $\lambda$ homogeneous of degree $a-1$. It gives degree $aN-1-ai$ for the $Z^i$ coefficient. For $i<N$, $F_i$ has degree $a(N-i)$, so each partial derivative has degree $a(N-i)-1$. The last term has degree $(a-1)+a(N-i-1)$, the same number.

For $i\ge N$ the coefficient is zero by the previous paragraph, and zero is homogeneous of every degree. At $a=1$ and $\lambda=j^2$, the degree is $N-1-i$.

**Why the discriminant is homogeneous.** [`resultant_isHomogeneous`](../Edition/P/Arithmetic/V/VectorFieldDerivativeHeights.lean#L117-L120) says $\Delta$, the norm of $F_Z$ in the quotient by $F$, is homogeneous of degree $N(a(N-1))$. The proof feeds two facts about $F_Z$ into [`adjoin_root_norm_is_homogeneous`](../Edition/P/Arithmetic/W/WeightedHomogeneityOfAdjoinRootNorm.lean#L146-L148) with weight $w=a(N-1)$. The lemma multiplies the weight by the degree $N$ of the monic form.

Its $Z^i$ coefficient is homogeneous of degree $a(N-1)-ai$ ([lines 52–62](../Edition/P/Arithmetic/V/VectorFieldDerivativeHeights.lean#L52-L62)). It vanishes for $i\ge N$ ([lines 64–66](../Edition/P/Arithmetic/V/VectorFieldDerivativeHeights.lean#L64-L66)). At $a=1$ the degree is $N(N-1)$, the degree used for the base point count above.

**Why the norm degree is the weight times $N$.** [`adjoin_root_norm_is_homogeneous`](../Edition/P/Arithmetic/W/WeightedHomogeneityOfAdjoinRootNorm.lean#L146-L148) assumes $G$ has weighted monic form of degree $N$ and each $Z^i$ coefficient of $H$ is homogeneous of degree $w-ai$, or zero when $ai>w$. It concludes that the norm of $H$ modulo $G$ is homogeneous of degree $Nw$.

The proof gives $Z$ weight $a$. Then $G$ has total weight $aN$ and $H$ has total weight $w$ ([lines 28–29](../Edition/P/Arithmetic/W/WeightedHomogeneityOfAdjoinRootNorm.lean#L28-L29), [lines 135–144](../Edition/P/Arithmetic/W/WeightedHomogeneityOfAdjoinRootNorm.lean#L135-L144) and [lines 149–159](../Edition/P/Arithmetic/W/WeightedHomogeneityOfAdjoinRootNorm.lean#L149-L159)).

The remainder on division by the monic $G$ preserves weight. Subtracting a multiple of $G$ chosen to kill the top term keeps the same total weight, and induction on degree finishes ([lines 76–131](../Edition/P/Arithmetic/W/WeightedHomogeneityOfAdjoinRootNorm.lean#L76-L131)). Since [weights add under multiplication](../Edition/P/Arithmetic/W/WeightedHomogeneityOfAdjoinRootNorm.lean#L43-L52) and [$Z^j$ has weight $aj$](../Edition/P/Arithmetic/W/WeightedHomogeneityOfAdjoinRootNorm.lean#L66-L74), the remainder of $HZ^j$ modulo $G$ has weight $w+aj$.

Its $Z^i$ coefficient has integer weight $w+aj-ai$ and vanishes if $w+aj<ai$ ([lines 163–168](../Edition/P/Arithmetic/W/WeightedHomogeneityOfAdjoinRootNorm.lean#L163-L168)). These coefficients are the entries of the multiplication matrix in the power basis. In each term of the determinant, the $aj$ and $-ai$ parts cancel over a permutation.

Every term has degree $Nw$, and so does the determinant ([lines 169–184](../Edition/P/Arithmetic/W/WeightedHomogeneityOfAdjoinRootNorm.lean#L169-L184)).

**Why the normalized chart polynomial has weighted form.** [`coord_dual_masked_pushforward`](../Edition/P/Arithmetic/P/PlaneCurveChartHomogeneity.lean#L108-L109) assumes $G$ homogeneous of degree $N$ and $G(u,1,v)\ne0$. It concludes `WeightedMonicForm 1 N` for the normalized specialization.

The proof works with a graded notion for chart polynomials. `HasHomogeneousCoeffs n P` says $\deg P\le n$ and the $Z^i$ coefficient is homogeneous of degree $n-i$ ([lines 15–16](../Edition/P/Arithmetic/P/PlaneCurveChartHomogeneity.lean#L15-L16)).

1. The three chart factors $U+uZ$, $Z$ and $V+vZ$ have this property at $n=1$ ([lines 57–74](../Edition/P/Arithmetic/P/PlaneCurveChartHomogeneity.lean#L57-L74)). It is closed under sums, products, powers and constant multiples ([lines 18–55](../Edition/P/Arithmetic/P/PlaneCurveChartHomogeneity.lean#L18-L55)).
2. A monomial $cX_0^{s_0}X_1^{s_1}X_2^{s_2}$ maps to a constant times $(U+uZ)^{s_0}Z^{s_1}(V+vZ)^{s_2}$ ([lines 76–83](../Edition/P/Arithmetic/P/PlaneCurveChartHomogeneity.lean#L76-L83)). So its image has graded coefficients at $n=s_0+s_1+s_2$ ([lines 84–90](../Edition/P/Arithmetic/P/PlaneCurveChartHomogeneity.lean#L84-L90)).
3. Every monomial in $G$ has $s_0+s_1+s_2=N$, by homogeneity. Summing over the support gives graded coefficients at $n=N$ for the whole chart polynomial ([lines 111–121](../Edition/P/Arithmetic/P/PlaneCurveChartHomogeneity.lean#L111-L121)).
4. The top coefficient is computed monomial by monomial. It equals the constant $G(u,1,v)$ ([lines 92–106](../Edition/P/Arithmetic/P/PlaneCurveChartHomogeneity.lean#L92-L106) and [lines 122–126](../Edition/P/Arithmetic/P/PlaneCurveChartHomogeneity.lean#L122-L126)).
5. Normalizing divides by that nonzero constant. The top coefficient becomes $1$, the degree is exactly $N$, and the graded coefficients are the weighted form at $a=1$ ([lines 127–136](../Edition/P/Arithmetic/P/PlaneCurveChartHomogeneity.lean#L127-L136)).

**Why base change commutes with the norm.** [`map_upper_companion`](../Edition/P/Arithmetic/R/ResultantBaseChange.lean#L15-L17) says mapping the coefficients of $\operatorname{Norm}(H)$ along $k\to L$ gives the norm of the base-changed pair.

Here `lift` maps every coefficient along the algebra map ([`PlaneCurveShearChart` lines 24–25](../Edition/P/Arithmetic/P/PlaneCurveShearChart.lean#L24-L25)). The proof is one line. It applies [`map_adjoin_root_norm_mk`](../Edition/P/Arithmetic/A/AdjoinRootNormBaseChange.lean#L22-L24), which is the same statement for a general ring map $f$.

1. On both sides the norm is the determinant of multiplication by the class of $H$ in the power basis. A ring map commutes with determinants ([lines 25–29](../Edition/P/Arithmetic/A/AdjoinRootNormBaseChange.lean#L25-L29)).
2. The matrix entries are explicit. The $(i,j)$ entry is the $Z^i$ coefficient of $HZ^j$ reduced modulo $G$ ([lines 11–20](../Edition/P/Arithmetic/A/AdjoinRootNormBaseChange.lean#L11-L20)).
3. Mapping coefficients commutes with that reduction, since $G$ is monic. So the two matrices agree entry by entry, after reindexing by the preserved degree ([lines 30–37](../Edition/P/Arithmetic/A/AdjoinRootNormBaseChange.lean#L30-L37)).

**Why the norm vanishes exactly at a common root.** [`eval_upper_companion_eq_zero_iff`](../Edition/P/Arithmetic/R/ResultantVanishesIffCommonRoot.lean#L73-L74) works over an algebraically closed field.

It says $\operatorname{Norm}(H)$ vanishes at $(x,z)$ exactly when some $y$ has $F(x,y,z)=0$ and $H(x,y,z)=0$.

1. Evaluating the norm at $(x,z)$ gives the algebra norm of the class of the specialized $H$ modulo the specialized $F$. Both are determinants of the same multiplication matrix. The entries are coefficients of reductions modulo $F$, and evaluation commutes with reduction since $F$ is monic ([lines 35–48](../Edition/P/Arithmetic/R/ResultantVanishesIffCommonRoot.lean#L35-L48)).
2. In a finite free algebra over a field, the norm of an element is zero exactly when the element is not a unit. The norm is the determinant of multiplication by the element ([lines 50–53](../Edition/P/Arithmetic/R/ResultantVanishesIffCommonRoot.lean#L50-L53)).
3. The class of $H$ modulo $F$ is a unit exactly when $F$ and $H$ have no common root.

   A common root $y$ gives an evaluation map sending the class to $0$, so it cannot be a unit ([lines 55–65](../Edition/P/Arithmetic/R/ResultantVanishesIffCommonRoot.lean#L55-L65)). With no common root, the two polynomials are coprime over the algebraically closed field.

   A Bezout identity then exhibits an inverse for the class ([lines 66–71](../Edition/P/Arithmetic/R/ResultantVanishesIffCommonRoot.lean#L66-L71)).
4. Chaining the three steps gives the stated equivalence ([lines 75–80](../Edition/P/Arithmetic/R/ResultantVanishesIffCommonRoot.lean#L75-L80)).


### B. Project 06, Siegel: from $\deg R>N$ to $\deg h+N<\deg D_0$

Rename to avoid a clash: in this chain $S_\Omega\subset\overline{\mathbb Q}$ is a finite set containing the finite branch values of $t$, while the arithmetic $S$ is a set of prime ideals. Let $t$ be the chosen parameter, $s$ a generator over $\overline{\mathbb Q}\langle t\rangle$, $N=[\Omega:\overline{\mathbb Q}(t)]$ the covering degree, $g$ the genus, and $n$ the number of poles of $t$. The statement being proved is [`ShiftedDerivativeNormDenominatorBound`](../Edition/P/Arithmetic/P/PlaneCurveModelsAndGenusZeroReductions.lean#L29-L33): assuming $2g+n>2$, $s$ a good generator, and every finite ramified place lying over $S_\Omega$, we have $N\ge2$ and some natural number $\ell\le|S_\Omega|N$ satisfies $N<\deg B$ whenever $\operatorname{Norm}(\ell+ds)\cdot B(t)=A(t)$ with $B\ne0$.

#### B.1 The divisor $R$ and its coefficients

The proof is [`shifted_norm_denominator_bound`](../Edition/P/Arithmetic/S/ShiftedNormDenominatorDegree.lean#L36-L69). The pole support of $t$ has cardinality $n$ (lines 54–59), and $n\le N$ because each pole contributes at least $1$ to the pole divisor, whose degree is the covering degree (lines 60–69). $I$ is the indicator divisor of the poles, of degree $n$ (lines 70–76). Then $R=\operatorname{div}(dt)+D_\infty+I$ (line 92) has:

- coefficient $0$ at every pole of $t$: if $\operatorname{ord}_Q t=-e$, then
$\operatorname{ord}_Q(dt)=-e-1$ cancels $e+1$ from $D_\infty+I$ ([lines 93–99](../Edition/P/Arithmetic/S/ShiftedNormDenominatorDegree.lean#L93-L99));
- coefficient $e_Q-1$ at a finite place $Q$ over $b$, where
$e_Q=\operatorname{ord}_Q(t-b)\ge1$: here $d(t-b)=dt$, so $\operatorname{ord}_Q(dt)=e_Q-1$, and $D_\infty,I$ contribute $0$ ([lines 100–118](../Edition/P/Arithmetic/S/ShiftedNormDenominatorDegree.lean#L100-L118)).

In particular $R$ is supported over finite places and detects ramification. Its degree is

$$
\deg R=(2g-2)+N+n,
$$

the three summands being the canonical degree, the pole-divisor degree, and $\deg I$ ([lines 114–116](../Edition/P/Arithmetic/S/ShiftedNormDenominatorDegree.lean#L114-L116)). Hence $\deg R>N\iff 2g+n>2$: the same hypothesis rules out $N=1$ (then $g=0$ and $n\le1$, lines 77–91)
and ensures $\deg R>0$ in the proof that $x\ne0$ below (lines 225–235).

#### B.2 Choosing $\ell$ so no cancellation occurs in the norm

For $b\in S_\Omega$, the fiber $T(b)=\{Q:\operatorname{ord}_Q(t-b)>0\}$ has at most $N$ places, since $t-b$ has the same pole divisor degree $N$ as $t$ ([lines 129–154](../Edition/P/Arithmetic/S/ShiftedNormDenominatorDegree.lean#L129-L154)). Exclude the at most $|S_\Omega|N$ residues $-Q.\mathrm{ev}(ds)$ over the union of these fibers ([lines 155–159](../Edition/P/Arithmetic/S/ShiftedNormDenominatorDegree.lean#L155-L159)) and pick a natural $\ell\le|S_\Omega|N$ outside them (lines 160–165): a range of $|S_\Omega|N+1$ integers cannot fit in the excluded set. Set $x=\ell+ds$ (line 166). At a place $Q$ over $b\in S_\Omega$ with ramification index $e\ge2$, the good generator hypothesis gives $Q.1(ds)=\exp(e-1)>1$ in valuation terms ([lines 119–128](../Edition/P/Arithmetic/S/ShiftedNormDenominatorDegree.lean#L119-L128)). Since $Q(\ell)\le1$, the ultrametric equality gives $Q(x)=Q(ds)$, i.e. $\operatorname{ord}_Q x=-(e-1)$ ([lines 176–187](../Edition/P/Arithmetic/S/ShiftedNormDenominatorDegree.lean#L176-L187)). At unramified places over $S_\Omega$ one only needs $Q(x)\ge1$ (lines 220–224).
This is where the choice of $\ell$ matters. If $Q(x)<1$, taking residues gives
$\ell=-Q.\mathrm{ev}(ds)$, which was excluded ([lines 167–175](../Edition/P/Arithmetic/S/ShiftedNormDenominatorDegree.lean#L167-L175)).

#### B.3 Pushforward forces $\deg B\ge\deg R$

Restrict places along the inclusion $\overline{\mathbb Q}(t)\hookrightarrow\Omega$ and write $P'_b$ for the unique place of $\overline{\mathbb Q}\langle t\rangle$ with $\operatorname{ord}(y-b)=1$, $y$ the generator (lines 188–203; existence is imported). Pushforward of divisors is fiberwise summation, proved in the file ([lines 18–25](../Edition/P/Arithmetic/S/ShiftedNormDenominatorDegree.lean#L18-L25)):

$$
(m_*R)(P'_b)=\sum_{Q\mapsto P'_b}R(Q)=\sum_{Q\mid P'_b}(e_Q-1)\ \ge\ 0,
$$

using the fiber identification $Q\mapsto P'_b\iff\operatorname{ord}_Q(t-b)>0$ (lines 204–213) and B.1. Since $\deg R>0$, some $Q$ has $R(Q)>0$. Such a place is ramified and finite,
so B.2 gives $x\ne0$ (lines 225–235). For $b\in S_\Omega$ the norm of $x$ down to $\overline{\mathbb Q}\langle t\rangle$ then satisfies $\operatorname{ord}_{P'_b}\operatorname{Norm}(x)\le-(m_*R)(P'_b)$: at each $Q$ in the fiber, $\operatorname{ord}_Q x\le -R(Q)$ by B.2 (equality for $e_Q\ge2$, and $\operatorname{ord}_Q x\le 0=-R(Q)$ when $e_Q=1$) ([lines 214–224](../Edition/P/Arithmetic/S/ShiftedNormDenominatorDegree.lean#L214-L224)). Now the hypothesis $\operatorname{Norm}(x)\,B(t)=A(t)$ (transported to $\overline{\mathbb Q}\langle t\rangle$ at lines 236–242) and $\operatorname{ord}_{P'_b}A(t)\ge0$ give, via the product rule for orders,

$$
(X-Cb)^{(m_*R)(P'_b)}\mid B\qquad(b\in S_\Omega)
$$

([lines 243–255](../Edition/P/Arithmetic/S/ShiftedNormDenominatorDegree.lean#L243-L255)). Moreover $m_*R$ is supported only on $\{P'_b:b\in S_\Omega\}$: a place with $R(Q)>0$ has $e_Q\ge2$, so its value $b$ lies in $S_\Omega$ by hypothesis ([lines 261–274](../Edition/P/Arithmetic/S/ShiftedNormDenominatorDegree.lean#L261-L274), the middle step being B.1's vanishing at poles). Distinct linear factors are coprime, so $\sum_b(m_*R)(P'_b)\le\deg B$ — the file's helper [`sum_root_powers_le_nat_degree`](../Edition/P/Arithmetic/S/ShiftedNormDenominatorDegree.lean#L27-L34). The left side is $\deg(m_*R)=\deg R$ (pushforward preserves degree; support computation at lines 275–277), so

$$
\deg B\ \ge\ \deg R\ =\ 2g-2+N+n\ >\ N,
$$

closing the proof at lines 278–282. Note where $N<\deg B$ (not just $\ge$) comes from: $\deg R>N$ from B.1.

#### B.4 Conversion to the polynomial condition

The arithmetic input needed downstream is [`MonicRelationDegreeConditions.R`](../Edition/P/Arithmetic/W/WittAuxiliaryPolynomialHeightReduction.lean#L32-L38): for $h$ dividing both $\operatorname{Norm}_2(G,G_Z)$ and $\operatorname{Norm}_2(G,\ell G_Z-G_T^{\mathrm{coef}})$,

$$
\deg h+N<\deg\operatorname{Norm}_2(G,G_Z),
$$

where $G_T^{\mathrm{coef}}$ differentiates coefficients in $T$ only. [`degree_bound_and_absolute_irreducibility`](../Edition/P/Arithmetic/N/NormDenominatorToPolynomialData.lean#L64-L71) derives this from B.3. The bridge is the chain rule for the derivation $d$: $d(P(t,s))=P_T^{\mathrm{coef}}(t,s)+P_Z(t,s)\,ds$, proved in the file ([lines 22–39](../Edition/P/Arithmetic/N/NormDenominatorToPolynomialData.lean#L22-L39)). Since $G(t,s)=0$, differentiating gives

$$
(\ell G_Z-G_T^{\mathrm{coef}})(t,s)=G_Z(t,s)\cdot(\ell+ds)
$$

([lines 99–103](../Edition/P/Arithmetic/N/NormDenominatorToPolynomialData.lean#L99-L103)), and $G_Z(t,s)\ne0$ by separability of $s$ (lines 104–106). Write $\operatorname{Norm}(G_Z)=hk$ and $\operatorname{Norm}(\ell G_Z-G_T^{\mathrm{coef}})=hm$. Evaluating norms at $t$ (the file's $hres$, lines 97–98) turns the second equality into $\operatorname{Norm}(\ell+ds)\cdot k(t)=m(t)$ after cancelling $h(t)$, which is nonzero since
$h(t)k(t)=\operatorname{Norm}(G_Z(t,s))\ne0$ (lines 114–121). B.3 applied to $A=m$, $B=k$ after mapping coefficients to $\overline{\mathbb Q}$ gives $N<\deg k$; and $\deg\operatorname{Norm}(G_Z)=\deg h+\deg k$ (line 123), so $\deg h+N<\deg\operatorname{Norm}(G_Z)$ by `omega` (line 124). Absolute irreducibility comes along for free: $G$ maps to the minimal polynomial of $s$ over $\overline{\mathbb Q}\langle t\rangle$ (lines 80–86), which is irreducible (lines 125–136).

#### B.5 Assembly: where the arithmetic $S$ actually enters

In [`siegel_of_witt_and_model_estimates`](../Edition/P/Arithmetic/E/ExplicitExponentReductionForSiegel.lean#L111-L127), the pole count is preserved under the shear $t=x-\kappa y$: regularity of $x,y$ at a place implies regularity of $t$, and conversely the monic equation bounds the scaled $y$ where $t$ is regular (`place_root_le_one_of_monic`). As the scale is a
nonzero constant, $y$ and then $x=t+\kappa y$ are regular there. The finite set is concrete. Every finite branch value lies among the roots of $\Delta$ (lines 133–138, via the imported uniformizer representation), and $\deg\Delta\le2\delta^3$, so $|S_\Omega|\le2\delta^3$ (lines 139–141). B.3 is applied at line 142; with $N\le\delta$ (line 143) it yields $\ell\le2\delta^4$ (line 145). The numerator bound is $m=14\delta^8$. The integral generator equation has
weight $a=2\delta m=28\delta^9$. B.4 uses this equation and $\ell$ (lines 150–152). The arithmetic coordinate $t_0=P_0-\kappa P_1$ is $S$-integral (lines 156–159): valuations outside $S$ are $\le1$ since both coordinates are and $\kappa$ is a natural number. Finally $t_0$, its equation, and its integrality feed the **statement** `SIntegralPointHeightBound`, supplied as hypothesis `hW` (lines 111 and 166–168); in that statement the only trace of $S$ in the right-hand side is the term $\mathrm{normalizedLogNormSum5}\ S$ ($S$ itself also appears in the integrality hypothesis $\forall v\notin S$) ([`IntegralPointReductionStatements` lines 65–71](../Edition/P/Arithmetic/I/IntegralPointReductionStatements.lean#L65-L71)), which enters the height estimates through the imported construction hypothesis `fieldConstant2 F + normalizedLogNormSum5 S ≤ Y` ([lines 31–37](../Edition/P/Arithmetic/I/IntegralPointReductionStatements.lean#L31-L37)).

### C. Project 06, Mordell: the exponent $14(59+8\cdot2^{406})+434\le2^{420}$

#### C.1 What is imported

[`all_degrees_mordell_of_witt`](../Edition/P/Arithmetic/R/RationalPointHeightBoundAssembly.lean#L104-L109) assumes `uniformWittVanishing` and imports, in one application, `auxiliary_bound_of_extension_data` fed by six top-level provider arguments (`exists_plane_model_with_height_bounds`, `ramified_place_uniformizer_representation`, `adapted_generator_reduction` [which itself takes five nested inputs: `finite_place_bounds_and_integrality`, `local_derivative_estimate`, `pole_clearing_from_local_derivative`, `ramified_place_uniformizer_representation`, and `iterated_derivative_numerator_bound`], `bounded_integral_generator_equation`, `exists_shift_large_norm_denominator`, and `planeModelNormBound_holds`). The proof uses the weighted curve data with $a=28\delta^9$, $2\le N\le\delta$ (line 110), a transformed height cost $D$, and the dichotomy `hPeriod`: either the original coordinate already satisfies the transformed estimate, or there is a transformed solution $(s,t)$ with a return estimate costing $(\delta+2)^6$. The uniform vanishing rule supplies $B\le k^{2^{406}}$ at $k=\mathrm{hCompat8}(a,N)$ (line 109), as unpacked above.

Three of these providers are assembled in their own files, and their proofs show where the bounds come from.

**The adapted generator.** [`adapted_generator_reduction`](../Edition/P/Arithmetic/A/AdaptedGeneratorFromLocalEstimates.lean#L32-L171) takes the five nested inputs named above. At each ramified place, the local estimates give a proper subspace of coefficient vectors.

Outside that subspace, the derivative of the pole-cleared combination has valuation exactly $\exp(e-1)$, where $e$ is the ramification index ([lines 38–48](../Edition/P/Arithmetic/A/AdaptedGeneratorFromLocalEstimates.lean#L38-L48)). There are at most $2\delta^4$ ramified places.

A vector with coordinates $j^{p_2+\delta p_1}$ indexed by pairs $(p_1,p_2)$ avoids every one of these subspaces at once, with $j\le2\delta^4\cdot\delta(2\delta^3+1)$ ([lines 49–74](../Edition/P/Arithmetic/A/AdaptedGeneratorFromLocalEstimates.lean#L49-L74)).

The resulting combination $w$ is integral over $\overline{\mathbb Q}[t]$, and the numerator estimate writes $w$ as a quotient with a height-controlled numerator $A'$ and denominator $\Delta^{2\delta^5+1}$ ([lines 75–84](../Edition/P/Arithmetic/A/AdaptedGeneratorFromLocalEstimates.lean#L75-L84)).

One more scalar $c\le\delta^2+2\delta^4$ is chosen outside two finite bad sets: scalars where $w+cy$ fails to generate, at most $\delta^2$ of them, and at most one scalar per ramified place where the derivative valuation drops ([lines 87–124](../Edition/P/Arithmetic/A/AdaptedGeneratorFromLocalEstimates.lean#L87-L124)).

Then $w+cy$ is integral, generates the function field over $\overline{\mathbb Q}(t)$, and its derivative has valuation exactly $\exp(e-1)$ at every ramified place: the choice of $c$ gives the lower bound, and integrality gives the matching upper bound ([lines 151–171](../Edition/P/Arithmetic/A/AdaptedGeneratorFromLocalEstimates.lean#L151-L171)).

The height cost of the final polynomial is absorbed into a twelfth power ([lines 145–148](../Edition/P/Arithmetic/A/AdaptedGeneratorFromLocalEstimates.lean#L145-L148)).

**The integral generator equation.** [`bounded_integral_generator_equation`](../Edition/P/Arithmetic/I/IntegralElementCharacteristicEquation.lean#L223-L246) builds the equation from a homogenized quotient characteristic polynomial.

Its top coefficient is $1$ and each coefficient is homogeneous of the required weight, so it has the weighted monic form ([lines 54–71](../Edition/P/Arithmetic/I/IntegralElementCharacteristicEquation.lean#L54-L71)).

The nested coefficient height sum is at most $(m+\delta+2)^{14}(L+\Lambda+1)$ ([lines 154–221](../Edition/P/Arithmetic/I/IntegralElementCharacteristicEquation.lean#L154-L221)).

Integrality of the generator makes a power of $\Delta$ divide each scaled characteristic coefficient, and that divisibility is what lets the homogenized polynomial vanish at the generator point ([lines 72–101](../Edition/P/Arithmetic/I/IntegralElementCharacteristicEquation.lean#L72-L101) and [lines 223–237](../Edition/P/Arithmetic/I/IntegralElementCharacteristicEquation.lean#L223-L237)).

At any other point the same vanishing holds, unless $\Delta$ itself vanishes there. In that case the point is a root of $\Delta$, and a root height bound from its coefficient sizes applies instead ([lines 238–246](../Edition/P/Arithmetic/I/IntegralElementCharacteristicEquation.lean#L238-L246)).

**The dehomogenized norm bound.** [`planeModelNormBound_holds`](../Edition/P/Arithmetic/D/DerivativeNormAndPolynomialData.lean#L285-L409) is the conversion already used in B.4, proved directly.

The plane equation $G$, read over $\overline{\mathbb Q}(t)$, is the minimal polynomial of $s$: it is monic, vanishes at $s$, and its degree equals the covering degree ([lines 295–306](../Edition/P/Arithmetic/D/DerivativeNormAndPolynomialData.lean#L295-L306)).

So the adjoin-root norm of any polynomial in $s$ equals the field norm of its value ([lines 307–319](../Edition/P/Arithmetic/D/DerivativeNormAndPolynomialData.lean#L307-L319)).

The chain rule then writes the directional derivative value as $G_Z(t,s)\cdot(\ell+ds)$, and $G_Z(t,s)\ne0$ by separability ([lines 320–339](../Edition/P/Arithmetic/D/DerivativeNormAndPolynomialData.lean#L320-L339)).

Absolute irreducibility follows because a factorization over the algebraic closure would map down to a factorization of the minimal polynomial, and a unit factor downstairs forces a unit factor upstairs by comparing leading coefficients ([lines 350–379](../Edition/P/Arithmetic/D/DerivativeNormAndPolynomialData.lean#L350-L379)).

Finally, a common divisor $h$ of the two norms is cancelled from the norm identity, leaving $\operatorname{Norm}(\ell+ds)\cdot k=m$ in dehomogenized form. The hypothesis from B.3 bounds $\deg k$ from below, and the total degree of the discriminant norm bounds $\deg h+\deg k$ from above.

Subtracting gives the required degree inequality ([lines 380–407](../Edition/P/Arithmetic/D/DerivativeNormAndPolynomialData.lean#L380-L407)).

The remaining providers in the list above, and the helper results inside these three proofs, stay cited by statement.

#### C.2 Bound the size at $s=a+N+2$

[`parameter_bounds_of_sum_ge_sixteen`](../Edition/P/Arithmetic/R/RationalPointHeightBoundAssembly.lean#L15-L49) is proved in-file by unfolding the four constants and dominating every term using $16\le s$ (each use of $16s^i\le s^{i+1}$ is isolated as `one`):

$$
\mathrm{hCompat8}\le s^8,\quad \mathrm{scaledMonic}+1\le s^{15},\quad
\mathrm{elimination}+1\le s^{10},\quad \mathrm{combined}+\mathrm{degreeSixteen}+1\le s^{25}.
$$

Here [`D.hCompat8`](../Edition/P/Arithmetic/W/WittLiftAuxiliaryStatements.lean#L36-L38)
is $8aN^2(aN+2)+2a(N-1)+100a^2N^4+5$. Substituting upper bounds
$a,N\le s$ gives at most $8s^5+16s^3+2s^2+100s^6+5\le131s^6\le s^8$,
since $s\ge16$ (lines 25–33).

#### C.3 The product is at most $\delta^{14(59+8g)}$

[`parameter_input_le_delta_pow`](../Edition/P/Arithmetic/R/RationalPointHeightBoundAssembly.lean#L51-L68) assembles the four bounds. With $B\le\mathrm{hCompat8}^{\,g}\le(s^8)^g$:

$$
\begin{aligned}
\text{input}&\le 8\cdot s^8\cdot s^{15}\cdot s^{10}\cdot s^{25}\cdot\bigl(2(s^8)^g\bigr)
&&\text{(unfold + `gcongr`, line 63)}\\
&=16\,s^{58+8g} &&(8+15+10+25=58,\ \text{line 64})\\
&\le s^{59+8g} &&(16\le s,\ \text{line 65})\\
&\le(\delta^{14})^{59+8g} &&(s\le\delta^{14},\ \text{line 67})\\
&=\delta^{14(59+8g)} &&\text{(line 68).}
\end{aligned}
$$

For the step $s\le\delta^{14}$, use $N+2\le2\delta\le4\delta^9$ and
$2^5\le\delta^5$ to get $s=28\delta^9+N+2\le32\delta^9\le\delta^{14}$
(lines 53–57 and 67).

#### C.4 The transfer lemma: $434=2+12+420$

[`height_le_pow_mul_add`](../Edition/P/Arithmetic/R/RationalPointHeightBoundAssembly.lean#L70-L97) is a proved real inequality. Given $2\le x$, $0\le H$, $1\le T$, $0\le C$ ($x=\delta$ in the application) and

$$
C\le x^e,\qquad
D\le(x+2)^{210}(H+T),\qquad
t\le C(D+T),\qquad
h\le(x+2)^6(H+1+t),\qquad
e+434\le e',
$$

it concludes $h\le x^{e'}(H+T)$. The exponent $434$ is visible in one line of the proof:

$$
x^{e+434}=x^2\cdot\bigl((x^2)^6\cdot(x^e\cdot(x^2)^{210})\bigr)
\qquad\text{(line 79).}
$$

Reading the factors: $(x+2)^{210}\le(x^2)^{210}$ pays the transformed cost ($x+2\le x^2$ for $x\ge2$, line 74; raised at line 75); $t\le x^e\cdot2(x^2)^{210}(H+T)$ combines $C$, $D$, $T$ (lines 89–91); $H+1+t\le3\,x^e(x^2)^{210}(H+T)$ (lines 88, 93–94); the return factor is $(x+2)^6\le(x^2)^6$ (line 76); and the outer $x^2$ absorbs the constant $3\le x^2$ (lines 95–97). In exponent terms: $420$ from $(\delta+2)^{210}$, $12$ from the return $(\delta+2)^6$, and $2$ from the constant $3$.

#### C.5 Combining, and the two cases

[`combined_exponent_le_two_pow`](../Edition/P/Arithmetic/R/RationalPointHeightBoundAssembly.lean#L99-L102) is one `omega` after `pow_add`: for $g'=g+14$,

$$
14\bigl(59+8\cdot2^g\bigr)+434=1260+112\cdot2^g\ \le\ 16384\cdot2^g=2^{g+14},
$$

using only $1\le2^g$. At $g=406$: $g'=420$, matching the target exponent in `sourceMordell` (application at line 118, with $T_K$-comparison $hfe$ at lines 114–116). The two cases from `hPeriod` are then discharged uniformly by C.4 (lines 123–128):

- **Direct case:** $C=1$ (paid by $1\le\delta^e$), $t=h(P_j)$ itself, and the
return estimate is trivial since heights are nonnegative.
- **Transformed case:** $C:=(\mathrm{auxiliary\_arithmetic\_input}\cdots:\mathbb R)$ (whose last factor is $B+1$), bounded by C.3 (cast to $\mathbb R$ at line 117),
$D$ from the imported model construction (adapted by $hfe$), $t\le C(D+T_K)$ from `parameter_height_le_of_reductions` fed by four imported reduction lemmas and `D.single_witt_witness` with the vanishing guarantee $hBSpec\ K$ (line 128), and the return estimate is `hPeriod`'s second alternative.

So in project 06 the exponent $420$ decomposes completely: $406$ from the uniform vanishing rule, $14$ more from `combined_exponent_le_two_pow`, and inside the linear coefficient, $8$ from $k\le s^8$, $14$ from $s\le\delta^{14}$, $59=8+15+10+25+1$ from the four model constants, and $434=420+12+2$ from the $(\delta+2)$-powers and the constant $3$. Everything else — the plane model, the adapted generator, good reduction, and the single-Witt-witness height lemma — is imported at the points marked.

To follow the divisor argument, locate [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) part 7 using the [source inventory](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-06 P.M60444
python3 scripts/inventory.py --read . project-06 P.M60444 | cat -n | sed -n '87,111p'
```
