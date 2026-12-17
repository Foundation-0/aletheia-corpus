# Polynomial values on a lattice and packing a sector

How often can a polynomial take small values? Can it number all the points in a
wedge consecutively? A single device, a polynomial section of the value map,
helps answer both questions. Its role depends on which points belong to the domain.

[`Statements.PolynomialValues 47–54`](../Edition/Statements/PolynomialValues.lean#L47-L54) groups three claims as `FewValues ∧ Sectors`,
where the second component is itself a conjunction.
The [first adapter](../EntryPoints/project-07/PolynomialValuesA.lean#L21-L28)
follows [`Statements.PolynomialValuesProvedA 10–17`](../Edition/Statements/PolynomialValuesProvedA.lean#L15-L22). The
[second adapter](../EntryPoints/project-07/PolynomialValuesB.lean#L19-L25)
follows [`Statements.PolynomialValuesProvedB 10–16`](../Edition/Statements/PolynomialValuesProvedB.lean#L14-L20).
Module-qualified line numbers in prose (such as `P.M45988 58–87`) cite the original `project-07` archive; clickable `Edition/` links (and `[line …]` / `[lines …]` labels paired with an archive citation) point to the reading edition (see [Reading the source](#reading-the-source)).

## Counting distinct outputs on the whole lattice

Fix $f\in\mathbb Q[x,y]$ whose values on **all** of $\mathbb Z^2$ are bounded below.
There exists $C\in\mathbb R$ such that for every real $N\ge2$ and every finite
$T\subseteq f(\mathbb Z^2)\cap[-N,N]$,

$$
|T|\le C\,N/\sqrt{\log N}.
$$

`integerEvaluation` takes integer inputs and returns a rational number
([`Statements.PolynomialValues 13–22`](../Edition/Statements/PolynomialValues.lean#L13-L22)). There is no input box.
For $f(x,y)=x^2/2$ (an illustration of the guide, not the source) the number of values in the window is
$1+\lfloor\sqrt{2N}\rfloor$. Each of these values comes from infinitely many
pairs. Dropping the lower bound would allow $f(x,y)=x$, which fills every
integer in the window.

[`P.M03983 8`](../Edition/P/Arithmetic/S/ShafarevichPairingConsequences.lean#L14) (`fewValuesProof`, `w627533`) selects the second result from the wrapper [`P.M00790 113–114`](../Edition/P/Arithmetic/S/ShafarevichPairingReduction.lean#L119-L120) (`binary_values_and_pairings_from_estimates`, `w067306`), which instantiates the conditional four-part theorem [`P.M88718 400–421`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L406-L427) with the proved bundle `packingReductions` (`w652370`, [`P.M00790 59–111`](../Edition/P/Arithmetic/S/ShafarevichPairingReduction.lean#L65-L117)).
Its two inputs, supplied as proved theorems by [`P.M05948 8`](../Edition/P/Arithmetic/S/ShafarevichInputSpecialization.lean#L14) (`v511422`) and [`10`](../Edition/P/Arithmetic/S/ShafarevichInputSpecialization.lean#L16) (`w305037`), are a Jacobian
estimate outside a polynomial zero set and a bound for integral points on a curve
that lie on no nonconstant polynomial parametrization of that curve
([`P.M88718 32–37`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L38-L43)). The next two passages trace how each input is supplied.

**Jacobian estimate.** The supplier at [line 14](../Edition/P/Arithmetic/S/ShafarevichInputSpecialization.lean#L14) applies [`jacobian_estimate_holds`](../Edition/P/Arithmetic/J/JacobianHeightEstimate.lean#L178-L330) to a tangent minor height bound.

That bound is [`ack_twelve_base_height_bound`](../Edition/P/Arithmetic/C/ClosedFormAckermannDiophantineBoundsPart2.lean#L233), the first component of the bundle at $g\mapsto\mathrm{ack}\ 12\ (g+5)$ ([lines 218–223](../Edition/P/Arithmetic/C/ClosedFormAckermannDiophantineBoundsPart2.lean#L218-L223)).

The interface being filled says that any tangent minor height bound gives the Jacobian determinant bound ([line 15](../Edition/P/Arithmetic/C/ConditionalHeightBoundInterfaces.lean#L15)).

In the proof, a zero Jacobian determinant is settled with exceptional polynomial $1$ and constant $0$ ([lines 181–184](../Edition/P/Arithmetic/J/JacobianHeightEstimate.lean#L181-L184)).

Otherwise denominators are cleared to integer polynomials $G_1,G_2$ ([lines 187–188](../Edition/P/Arithmetic/J/JacobianHeightEstimate.lean#L187-L188)), and the frame $(x+1,y+1,G_1,G_2)$ is fixed ([line 142](../Edition/P/Arithmetic/J/JacobianHeightEstimate.lean#L142)).

A parameter $g\ge6$ is chosen so the graph closure equations are bounded at size $g$ and the total degree sum is at most $\varepsilon(g+1)$ ([lines 197–203](../Edition/P/Arithmetic/J/JacobianHeightEstimate.lean#L197-L203)).

The exceptional polynomial is $g_1g_2$ times the Jacobian determinant times the product of all nonzero bounded integer polynomials at the height bound size, and the constant is an exponential of coefficient and discriminant terms ([lines 204–211](../Edition/P/Arithmetic/J/JacobianHeightEstimate.lean#L204-L211)).

At a point off that zero set, the height bound offers two outcomes ([lines 220–224](../Edition/P/Arithmetic/J/JacobianHeightEstimate.lean#L220-L224)).

A small relation vanishing at the lifted point would divide the exceptional product, which the point avoids ([lines 225–234](../Edition/P/Arithmetic/J/JacobianHeightEstimate.lean#L225-L234)).

The other outcome bounds a sum over places.

At the infinite place the tangent minor is the Jacobian determinant divided by $g_1g_2$ ([lines 245–258](../Edition/P/Arithmetic/J/JacobianHeightEstimate.lean#L245-L258)).

At each finite place, each coordinate is replaced by its shift by one when needed, so both chosen coordinates are units and the finite contributions vanish ([lines 259–300](../Edition/P/Arithmetic/J/JacobianHeightEstimate.lean#L259-L300)).

The coordinate heights sum to at most a coefficient term plus the degree sum times $\log$ of the budget ([lines 305–311](../Edition/P/Arithmetic/J/JacobianHeightEstimate.lean#L305-L311)).

Dividing by $g+1$ turns the degree choice into the $\varepsilon\log$ budget term, and exponentiating gives the estimate ([lines 313–330](../Edition/P/Arithmetic/J/JacobianHeightEstimate.lean#L313-L330)).

The tangent minor height bound itself stays cited by statement.

**Integral points off polynomial curves.** The supplier at [line 16](../Edition/P/Arithmetic/S/ShafarevichInputSpecialization.lean#L16) applies [`uniform_count_of_curve_dimension`](../Edition/P/Arithmetic/P/PlaneCurveDimensionCounting.lean#L28-L85) to an integral point bound.

That bound holds at the explicit final bound function ([line 56](../Edition/P/Arithmetic/F/FinalExplicitBounds.lean#L56) and [lines 129–131](../Edition/P/Arithmetic/F/FinalExplicitBounds.lean#L129-L131)).

The interface being filled says that any such integral point bound gives the curve count ([line 17](../Edition/P/Arithmetic/C/ConditionalHeightBoundInterfaces.lean#L17)).

In the proof, $n$ is the maximum of $2$, the degree of $H$, and the ceiling of $1/\varepsilon$, and the constant is the bound function at $n$ ([lines 30–31](../Edition/P/Arithmetic/P/PlaneCurveDimensionCounting.lean#L30-L31)).

The point set is mapped injectively to coordinate vectors ([lines 32–38](../Edition/P/Arithmetic/P/PlaneCurveDimensionCounting.lean#L32-L38)).

The quotient by the principal ideal $(H)$ has Krull dimension at most one, from dimension two for the bivariate ring and the principal quotient step ([lines 16–26](../Edition/P/Arithmetic/P/PlaneCurveDimensionCounting.lean#L16-L26)).

The budget bound gives $|z_1|, |z_2| \le Y$ for each point, $H$ vanishes, and a parametrization by a pair of polynomials would give the excluded pair of coordinate polynomials ([lines 44–75](../Edition/P/Arithmetic/P/PlaneCurveDimensionCounting.lean#L44-L75)).

The bound gives a count of at most the constant times $Y^{1/(n+1)}$, and $1/(n+1)\le\varepsilon$ weakens the exponent to $\varepsilon$ ([lines 76–85](../Edition/P/Arithmetic/P/PlaneCurveDimensionCounting.lean#L76-L85)).

The integral point bound at the final bound function stays cited by statement.

The classification in [`P.M88718 39–57`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L45-L63) and [`P.M88718 266–268`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L272-L274) leads to the
case split in [`P.M45988 164–175`](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L169-L180). Follow the sparse case first.

1. Away from some curve $H=0$ with $H\ne0$ as a polynomial, the **number of
   pairs** with $|f|\le N$ is $O(N^{1-\delta})$ for some $\delta>0$.
2. For counting values witnessed on $H=0$, [`P.M88718 277–280`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L283-L286) provides a finite list of sections of $f$
   $(p,q)\in\mathbb Q[t]^2$ with $f(p(t),q(t))=t$. Only $O(\sqrt N)$
   distinct values $r$ with $|r|\le N$ can have an integral witness on the curve missed at $r$ by every pair in the list. The sections need only satisfy the identity for $f$. They need not lie on $H=0$.
3. A section taking an integral pair at one rational parameter $r=r_{\mathrm{num}}/r_{\mathrm{den}}$ still takes
   integral pairs at $(r_{\mathrm{num}}-D_1D_2j)/r_{\mathrm{den}}$ for suitable positive integers $D_1,D_2$ and all $j\in\mathbb N$ ([`P.M45988 12–47`](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L17-L52)).
   Choosing $j>(r-b)\,r_{\mathrm{den}}$ lets the section identity contradict any lower bound $b$ ([`P.M45988 58–87`](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L63-L92)).
4. [`P.M45988 89–159`](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L94-L164) splits a finite value set $T$ according to whether each value has a witness off $H=0$, uses step 3 to rule out integral evaluations of those sections, merges the two counts at $d=\min(\delta,1/2)$, and converts $N^{1-d}$ into $N/\sqrt{\log N}$.

Other branches include a univariate composition $P(Q)$ with $\deg P\ge2$
and a polynomial $c(u^2-\Delta v^2)+e$ with $u,v\in\mathbb Q[x,y]$, $c,e\in\mathbb Q$ and nonsquare $\Delta\in\mathbb Z$.
For a nonzero integral norm $a^2-\Delta b^2$, a quadratic Dirichlet character singles out primes
that must occur to even order. [`P.M88718 293–309`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L299-L315) states the path connecting the resulting
count to the square-root logarithm. The [Fueter–Pólya guide](FueterPolyaConjecture.md#the-counting-argument-behind-the-integer-results)
tracks the consequence for surjectivity onto the natural numbers.

### Tracing the bounded-below proof in `P.M45988`

In the proof library `BinaryPolynomial2` is `MvPolynomial (Fin 2) ℚ` (`w260135`, [`P.M88718 11`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L17)), `ev f z` evaluates `f` at $z\in\mathbb Q^2$ ([`P.M88718 13`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L19)), and `val f z` evaluates `f` at the cast of $z\in\mathbb Z^2$ ([`P.M88718 15`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L21)).
The module `P.M45988` contains five theorems (the first four inside `IntegralSectionObstruction`).

1. **Integrality period ([lines 17–52](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L17-L52), `P.M45988 12–47`).**
   [`exists_period_mod_integers`](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L17-L52) (`w412611`, `P.M45988 12–47`) takes $p\in\mathbb Q[t]$ and $e\in\mathbb N$ with $0<e$, and produces $D\in\mathbb N$ with $0<D$ such that for all $s,j\in\mathbb Z$, $p((s+Dj)/e)-p(s/e)\in\mathbb Z$.
   It inducts on $p$ via `Polynomial.induction_on'` (which splits into `add` and `monomial`, with $0$ covered as `monomial 0 0`).
   For `monomial n c` ([lines 36–52](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L36-L52), `P.M45988 31–47`), set $D=c_{\mathrm{den}}\cdot e^n>0$.
   By `sub_dvd_pow_sub_pow`, $(s+Dj)^n-s^n=Djw$ for some $w\in\mathbb Z$; since $(e:\mathbb Q)^n\ne0$ and $c\cdot c_{\mathrm{den}}=c_{\mathrm{num}}$ (`Rat.mul_den_eq_num`), dividing by $e^n$ yields the integer $c_{\mathrm{num}}\,j\,w$ (including $n=0$, where the difference is $0$, and negative $c$).
   For `add p q` ([lines 21–35](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L21-L35), `P.M45988 16–30`), given $D_1,D_2>0$, take $D=D_1D_2>0$, invoke the two hypotheses at multipliers $D_2j$ and $D_1j$, and add the resulting integers $n_1+n_2$.
2. **Composition compatibility ([lines 54–61](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L54-L61), `P.M45988 49–56`).**
   [`eval_poly_pair_eq_comp_eval`](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L54-L61) (`w567697`, `P.M45988 49–56`) proves `eval ![p.eval x, q.eval x] f = (aeval ![p, q] f).eval x` for $f\in\mathbb Q[x,y]$, $p,q\in\mathbb Q[t]$ and $x\in\mathbb Q$ via `MvPolynomial.comp_aeval_apply` and `fin_cases` on `Fin 2`.
3. **Unboundedness from one integral section point ([lines 63–92](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L63-L92), `P.M45988 58–87`).**
   [`not_bdd_below_of_integral_section`](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L63-L92) (`w125897`, `P.M45988 58–87`) assumes a pair $l=(p,q)\in\mathbb Q[t]^2$ with the $\mathbb Q$-algebra homomorphism evaluation `aeval ![p, q] f = Polynomial.X`, a rational $r$, and $z=(z_1,z_2)\in\mathbb Z^2$ with $(p(r),q(r))=(z_1,z_2)$.
   Suppose $b\in\mathbb Q$ bounds `Set.range (val f)` below.
   Apply `exists_period_mod_integers` to $p$ and $q$ at $e=r_{\mathrm{den}}>0$ to get $D_1,D_2>0$, and pick $j\in\mathbb N$ with $(r-b)\,r_{\mathrm{den}}<j$ via `exists_nat_gt` ([line 69](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L69), `P.M45988 64`; $j=0$ is allowed when $r<b$).
   Evaluating the two period hypotheses at $(r_{\mathrm{num}},-D_2j)$ and $(r_{\mathrm{num}},-D_1j)$ yields $n_1,n_2\in\mathbb Z$ at the common shifted rational
   $$
   x=\frac{r_{\mathrm{num}}-D_1D_2j}{r_{\mathrm{den}}}\in\mathbb Q,
   $$
   which shifts $r$ by $-D_1D_2j/r_{\mathrm{den}}$ (not necessarily an integer).
   Using `Rat.num_div_den` ($r_{\mathrm{num}}/r_{\mathrm{den}}=r$), one gets $p(x)=n_1+z_1$ and $q(x)=n_2+z_2$, so `eval_poly_pair_eq_comp_eval` and `aeval ![p, q] f = Polynomial.X` give `val f (n₁ + z₁, n₂ + z₂) = x` ([lines 79–83](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L79-L83), `P.M45988 74–78`), whence $b\le x$.
   Since $1\le D_1D_2$ and $0\le j$, one has $j\le D_1D_2j$, while $x\,r_{\mathrm{den}}=r\,r_{\mathrm{den}}-D_1D_2j$ and $(r-b)\,r_{\mathrm{den}}<j$ force $x\,r_{\mathrm{den}}<b\,r_{\mathrm{den}}$, contradicting $b\le x$ because $0<r_{\mathrm{den}}$ ([lines 85–92](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L85-L92), `P.M45988 80–87`).
4. **The sparse case ([lines 94–164](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L94-L164), `P.M45988 89–159`).**
   [`few_values_of_bdd_below_and_sparse`](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L94-L164) (`w955257`, `P.M45988 89–159`) takes a parameter `hCountBound15 : CurveValueSqrtCount`, $f$, `hf : BddBelow (Set.range (val f))`, and `hS : HasPowerSavingCount f Set.univ`, and proves `sourceLandauFew f` ([`P.M88718 19–20`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L25-L26)).
   Unpack $H\ne0$, $\delta>0$, $C_1$ from `hS`, and $L\subseteq\mathbb Q[t]^2$ (finite, with `aeval ![l.1, l.2] f = Polynomial.X` for every $l\in L$), $C_2$ from `hCountBound15 f H hH`.
   Set ([lines 99–105](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L99-L105), `P.M45988 94–100`)
   $$
   d=\min\!\left(\delta,\frac12\right)>0,\qquad K=1+\frac1{2d},\qquad A=\max(C_1,0)+\max(C_2,0)\ge0,
   $$
   clamping $C_1,C_2$ below at $0$ since neither hypothesis records nonnegativity explicitly, and return the constant $AK$.
   Given $N\ge2$ (so $1\le N$ and $0<N$, satisfying the $1\le N$ preconditions of both counts) and a finite $T\subseteq\operatorname{range}(\mathrm{val}\,f)$ with $|r|\le N$, put $P(r)\iff\exists z\in\mathbb Z^2,\ \mathrm{val}\,f\,z=r\wedge\mathrm{val}\,H\,z\ne0$ and split $|T|=|T_P|+|T_{\neg P}|$ ([lines 109–116](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L109-L116), `P.M45988 104–111`).
   For $r\in T_P$, choose a witness $g(r)\in\mathbb Z^2$ with $\mathrm{val}\,f(g(r))=r$ and $\mathrm{val}\,H(g(r))\ne0$ (`Classical.choose`, returning $0$ off $P$); $g$ is injective on $T_P$ because $\mathrm{val}\,f$ recovers $r$, so the power-saving count gives $|T_P|\le C_1N^{1-\delta}\le\max(C_1,0)N^{1-d}$ ([lines 117–130](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L117-L130), `P.M45988 112–125`).
   For $r\in T_{\neg P}$, any $z\in\mathbb Z^2$ with $\mathrm{val}\,f\,z=r$ must satisfy $\mathrm{val}\,H\,z=0$ (by $\neg P(r)$), and `not_bdd_below_of_integral_section` rules out $(l_1(r),l_2(r))=z$ for every $l\in L$; thus `hCountBound15` gives $|T_{\neg P}|\le C_2N^{1/2}\le\max(C_2,0)N^{1-d}$ ([lines 131–141](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L131-L141), `P.M45988 126–136`).
   Summing gives $|T|\le AN^{1-d}$ (also valid for $T=\emptyset$).
   Because $N\ge2$ implies $\log N>0$, and $1/(2d)\le K^2$, applying `Real.log_le_rpow_div` at exponent $2d>0$ yields
   $$
   \log N\le\frac{N^{2d}}{2d}=(N^d)^2\cdot\frac1{2d}\le(KN^d)^2,\qquad \sqrt{\log N}\le KN^d,
   $$
   so $|T|\sqrt{\log N}\le AN^{1-d}\cdot KN^d=AKN$ and hence $|T|\le AKN/\sqrt{\log N}$ ([lines 142–164](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L142-L164), `P.M45988 137–159`).
5. **Four-branch assembly ([lines 169–180](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L169-L180), `P.M45988 164–175`).**
   [`assemble_bounded_below_value_cases`](../Edition/P/Arithmetic/I/IntegralSectionsAndLowerBoundedValues.lean#L169-L180) (`w041310`, `P.M45988 164–175`) proves `BoundedBelowAssembly` (`w204843`, [`P.M88718 313`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L319)), taking four parameters `hInit : LineFamilyBoundedBelow`, `hW : WholePlaneDichotomy`, `hCountBound15 : CurveValueSqrtCount`, and `hDegBound : DegenerateFormsSparse`—constructed at [`P.M88718 413–416`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L419-L422) (with `w` using $J$ and `v` using $K$) and passed at [`P.M88718 417`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L423), then instantiated as proved terms from `packingReductions` ([`P.M00790 59–111`](../Edition/P/Arithmetic/S/ShafarevichPairingReduction.lean#L65-L117)) together with the two proved inputs from [`P.M05948 8`](../Edition/P/Arithmetic/S/ShafarevichInputSpecialization.lean#L14) and [`10`](../Edition/P/Arithmetic/S/ShafarevichInputSpecialization.lean#L16) via `P.M00790 113–114` and `P.M03983 8`.
   For bounded-below $f$, `hW f` yields either `HasPowerSavingCount f Set.univ`—closed by `few_values_of_bdd_below_and_sparse`—or one of the three disjuncts of `SectorExceptionalCase f Set.univ` ([`P.M88718 57`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L63)):
   * `HasLinearRayFamily f Set.univ`: `hInit f Set.univ hL hf` produces `IsCompositeOrQuadraticNorm f`, which `hDegBound` closes.
   * `IsCompositeOrQuadraticNorm f`: `hDegBound` closes it directly.
   * `HasQuadraticNormalForm f ∧ ¬ BoundedBelowOnSublattice f Set.univ`: discards `HasQuadraticNormalForm f` and contradicts the second conjunct using the lower bound $b$ from `hf` and sublattice step $M=1>0$ in `BoundedBelowOnSublattice` ([`P.M88718 43–44`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L49-L50)).

### How the classification and inert-prime statements fit together

The declarations in [`P.M88718 266–309`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L272-L315) are specification `Prop` definitions, not proofs.
Each implication is stated as a field of `PackingReductionLemmas` (`w836271`, [`P.M88718 346–398`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L352-L404)), combined inside [`P.M88718 413–417`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L419-L423), and discharged by a proved theorem in `packingReductions` ([`P.M00790 59–111`](../Edition/P/Arithmetic/S/ShafarevichPairingReduction.lean#L65-L117)):

* **Whole-plane dichotomy ([`P.M88718 266–268`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L272-L274)).**
  `WholePlaneDichotomy` (`w112121`, archive line 266) asserts `HasPowerSavingCount f Set.univ ∨ SectorExceptionalCase f Set.univ` for **every** $f\in\mathbb Q[x,y]$ (unlike `Quantitative2`, `v690086`, [`P.M88718 262`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L268), which assumes `3 ≤ f.totalDegree` and counts values on `firstQuadrant`).
  Here `SectorExceptionalCase f S` (`w733592`, [`P.M88718 57`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L63)) is the disjunction of three predicates:
  * `HasLinearRayFamily f S` (`w850933`, [`P.M88718 48–49`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L54-L55)): a $\mathbb Q$-algebra automorphism $\sigma$ fixing $0$ (under `automorphismPointMap`) and $c_0\in\mathbb Q$ such that $(\sigma f).\mathrm{degreeOf}\,0\le1$ and, for every $c>c_0$, there exists $t_0\in\mathbb Q$ with `automorphismPointMap σ (t, c) ∈ S` for all $t>t_0$.
  * `IsCompositeOrQuadraticNorm f` (`v820467`, [`P.M88718 51–52`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L57-L58)): either $f=P(Q)$ with $P\in\mathbb Q[t]$, $\deg P\ge2$ and $Q\in\mathbb Q[x,y]$, or $f=c(u^2-\Delta v^2)+e$ with $u,v\in\mathbb Q[x,y]$, nonsquare $\Delta\in\mathbb Z$ and $c,e\in\mathbb Q$ (allowing $c=0$).
  * `HasQuadraticNormalForm f ∧ ¬ BoundedBelowOnSublattice f S` ([`P.M88718 57`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L63)). The second condition excludes a lower bound on any sublattice $M\mathbb Z^2$ restricted to the sector, with $M>0$ ([`P.M88718 43–44`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L49-L50)). The normal form alone is `w089941` ([`P.M88718 54–55`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L60-L61)): $\sigma f=cX_1^2+bX_1+g(X_0)$ with $c,b\in\mathbb Q$ (allowing $c=0$), $g\in\mathbb Q[t]$, and a $\mathbb Q$-algebra automorphism $\sigma$ fixing $0$.

  `WholePlaneAssembly` (`w835462`, archive line 268) is proved by [`assemble_four_quadrants`](../Edition/P/Arithmetic/S/SignedQuadrantReduction.lean#L88-L104) (`w350380`, `P.M22140 83–99`).
  It applies the four sign-flip $\mathbb Q$-algebra automorphisms `signAutomorphism` sending $X_0\mapsto aX_0$ and $X_1\mapsto bX_1$ (induced point map $(x,y)\mapsto(ax,by)$, $a,b\in\{1,-1\}$; [`P.M22140 29–34`](../Edition/P/Arithmetic/S/SignedQuadrantReduction.lean#L34-L39), `w587023` and `w768580`).
  Using `CoordinateChangeTransport` ([`P.M88718 215–221`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L221-L227), `v652689`), it splits on $(\sigma f).\mathrm{totalDegree}\le2$ versus $\ge3$ ([line 68](../Edition/P/Arithmetic/S/SignedQuadrantReduction.lean#L68), `P.M22140 63`), sending the former through `QuadraticCaseTrichotomy` ([`P.M88718 133–134`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L139-L140), `v394406`, routing its third disjunct $(\sigma f).\mathrm{degreeOf}\,0\le1$ into `HasLinearRayFamily` on `Set.univ` before pulling back) and the latter through `Quantitative2`, then merges the four quadrants with `PowerSavingClosure` ([`P.M88718 91–93`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L97-L99), `w415724`) when none is exceptional.

* **Curve-value square-root bound ([`P.M88718 270–282`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L276-L288)).**
  * `RationalCurveParam` (`v384566`, archive lines 270–272; proved by [`integral_parametrization_cofinite`](../Edition/P/Arithmetic/I/IntegralParametrizationOutsideFiniteSet.lean#L23-L83), `v500581`, `P.M18849 17–77`): if irreducible $G$ vanishes on a nonconstant pair $(p,q)\in\mathbb Q[t]^2$, then all but finitely many integral zeros of $G$ equal $(p_0(t),q_0(t))$ for some $t\in\mathbb Z$ and fixed $p_0,q_0\in\mathbb Q[t]$.
  * `CurveHeightBound` (`w040161`, archive lines 274–275; proved by [`curve_height_bound`](../Edition/P/Arithmetic/C/CurveCoordinateHeightBounds.lean#L304-L322), `w836093`, `P.M98326 299–317`): $\mathrm{budget}(z)=1+|z_1|+|z_2|$ (`v115716`, [`P.M88718 30`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L36)) is at most $C(1+|\mathrm{val}\,f\,z|)^A$ ($A\in\mathbb N$) on integral zeros of irreducible $G$ once $\mathrm{val}\,f\,z$ avoids a finite set $E\subseteq\mathbb Q$.
  * `CurveCountAssembly` (`w050875`, archive line 282; proved by [`curve_value_sqrt_count`](../Edition/P/Arithmetic/C/CurveValueSqrtCounting.lean#L297-L332), `w377090`, `P.M20918 291–326`): combines both with `IntegralPointBoundOffPolynomialCurves` ([`P.M88718 35–37`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L41-L43)) and `PolyDerivLowerCount` ([`P.M88718 100–102`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L106-L108), `w355330`) to prove `CurveValueSqrtCount` (`w048710`, archive lines 277–280), factoring $H\ne0$ into irreducibles, taking the union of their section lists $L$ and summing their constants $C$ (if $H$ is a nonzero constant unit, the factor set and $L$ are empty and $C=0$).

**Integral parametrization off a finite set.** [`integral_parametrization_cofinite`](../Edition/P/Arithmetic/I/IntegralParametrizationOutsideFiniteSet.lean#L23-L83) (`P.M18849 17–77`) first replaces the given pair by a primitive pair $(p_1,q_1)$.

The replacement carries a common right factor and inverse data $A,B$ ([line 25](../Edition/P/Arithmetic/I/IntegralParametrizationOutsideFiniteSet.lean#L25)).

The primitive pair still lies on $G=0$, and one component has positive degree ([lines 26–37](../Edition/P/Arithmetic/I/IntegralParametrizationOutsideFiniteSet.lean#L26-L37)).

Since $G$ does not divide $B$ ([lines 38–40](../Edition/P/Arithmetic/I/IntegralParametrizationOutsideFiniteSet.lean#L38-L40)), their common integer zeros form a finite set. That finite set is the exception list. The returned parametrization rescales the parameter by a fixed denominator $a$ ([lines 52–54](../Edition/P/Arithmetic/I/IntegralParametrizationOutsideFiniteSet.lean#L52-L54)).

At an integral zero $z$ outside the exception list, $B$ does not vanish ([lines 55–56](../Edition/P/Arithmetic/I/IntegralParametrizationOutsideFiniteSet.lean#L55-L56)). A divisibility by $G$ then forces each component value at the ratio $A(z)/B(z)$ to equal the matching coordinate of $z$ ([lines 58–73](../Edition/P/Arithmetic/I/IntegralParametrizationOutsideFiniteSet.lean#L58-L73)).

The denominator choice makes $aA(z)/B(z)$ an integer $t$, and evaluating the rescaled pair at $t$ returns $z$ ([lines 74–83](../Edition/P/Arithmetic/I/IntegralParametrizationOutsideFiniteSet.lean#L74-L83)).

**Coordinate height from the value.** The proof of [`curve_height_bound`](../Edition/P/Arithmetic/C/CurveCoordinateHeightBounds.lean#L304-L322) (`P.M98326 299–317`) bounds each coordinate separately and then adds the two bounds.

The exceptional values are the union of the two finite sets, the constant is $1+K_0+K_1$, and the exponent is $n_0+n_1$ ([lines 306–312](../Edition/P/Arithmetic/C/CurveCoordinateHeightBounds.lean#L306-L312)). Both powers are absorbed into the summed exponent since $1+|f(z)|\ge1$ ([lines 313–322](../Edition/P/Arithmetic/C/CurveCoordinateHeightBounds.lean#L313-L322)).

One coordinate bound starts from a linear combination of terms $x^i f^j$ that is divisible by $G$ and has at least one nonzero coefficient ([lines 139–141](../Edition/P/Arithmetic/C/CurveCoordinateHeightBounds.lean#L139-L141)). It comes from a dimension count.

The coefficient grid is smaller than the space of coefficient pairs, so the comparison map has a nonzero kernel ([lines 147–162](../Edition/P/Arithmetic/C/CurveCoordinateHeightBounds.lean#L147-L162)).

Take the highest row of coefficients that is not zero. Its polynomial in the value $r=f(z)$ is bounded below away from zero once $|r|$ is large ([lines 225–238](../Edition/P/Arithmetic/C/CurveCoordinateHeightBounds.lean#L225-L238)).

Small values of $r$ form the finite exception set, using a common denominator for values of $f$ at integer points ([lines 239–256](../Edition/P/Arithmetic/C/CurveCoordinateHeightBounds.lean#L239-L256)).

At a zero of $G$, the relation becomes a polynomial equation for the coordinate $x$ with coefficients depending on $r$ ([lines 257–272](../Edition/P/Arithmetic/C/CurveCoordinateHeightBounds.lean#L257-L272)).

A root bound then controls $|x|$ by $1$ plus the coefficient sum divided by $\varepsilon$, and the coefficient sum grows at most like $(1+|r|)^n$ ([lines 273–300](../Edition/P/Arithmetic/C/CurveCoordinateHeightBounds.lean#L273-L300)).

**Counting values factor by factor.** The proof of [`curve_value_sqrt_count`](../Edition/P/Arithmetic/C/CurveValueSqrtCounting.lean#L297-L332) (`P.M20918 291–326`) treats one irreducible factor at a time. If the factor has a nonconstant polynomial parametrization, the integral parametrization above feeds the parametrized count.

If not, the non-parametrized count applies with an empty section list ([lines 280–292](../Edition/P/Arithmetic/C/CurveValueSqrtCounting.lean#L280-L292)).

The section list for $H$ is the union over its irreducible factors, and the constant is the sum of the factor constants ([lines 300–314](../Edition/P/Arithmetic/C/CurveValueSqrtCounting.lean#L300-L314)).

Each counted value has a witness where some factor vanishes, so the value set is covered by the factor value sets ([lines 315–323](../Edition/P/Arithmetic/C/CurveValueSqrtCounting.lean#L315-L323)). Adding the factor bounds gives the square-root count for $H$ ([lines 324–332](../Edition/P/Arithmetic/C/CurveValueSqrtCounting.lean#L324-L332)).

The helpers below these proofs stay cited by statement: the common right factor, the divisibility from a common parametrization, the finite common zeros, the root bound, and the two one-factor counts.

* **Exceptional-form consequences ([`P.M88718 284–291`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L290-L297)).**
  `ExceptionalFormConsequences` (`w517788`, archive line 291; proved by [`assemble_lattice_obstructions`](../Edition/P/Arithmetic/L/LatticeCollisionsForLinearSlices.lean#L309-L310), `w919885`, `P.M98101 303–304`) derives three facts from `CoordinateChangeTransport`: `LineFamilyNotInjective` (`w869498`, archive lines 284–285), `LineFamilyBoundedBelow` (`w448136`, archive line 287: `HasLinearRayFamily f S` plus `BddBelow (Set.range (val f))` on all of $\mathbb Z^2$ implies `IsCompositeOrQuadraticNorm f`), and `QuadraticFormNotInjective` (`w896656`, archive line 289).
  Only the middle conjunct `o₂ : LineFamilyBoundedBelow` enters `assemble_bounded_below_value_cases` ([`P.M88718 415–417`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L421-L423)); the other two serve the pairing theorems.

* **Inert-prime character, harmonic sum and degenerate forms ([`P.M88718 293–309`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L299-L315)).**
  * `IsInertEvenValuation χ m` (`w566262`, archive lines 293–294): for a $\mathbb Z$-valued (hence trivial or quadratic, taking values in $\{-1,0,1\}$) `χ : DirichletCharacter ℤ q`, requires $0<m$ and even `m.factorization l` at every prime $l$ with $\chi(l)=-1$.
  * `QuadraticNormCharacterExists` (`w827422`, archive lines 296–297; proved by [`quadratic_norm_character_exists`](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L204-L227), `w967193`, `P.M29873 198–221`): supplies $q>0$ and $\chi\ne1$ for any nonsquare $\Delta\in\mathbb Z$ such that $|x^2-\Delta y^2|$ is admissible whenever $x^2-\Delta y^2\ne0$.
    The construction is traced [below](#how-the-jacobi-symbol-gives-the-inert-prime-character).
  * `InertEvenHarmonicSum` (`w882342`, archive lines 299–300; proved by [`admissible_reciprocal_sum_bound`](../Edition/P/Arithmetic/D/DirichletCharacterReciprocalSumBound.lean#L337-L414), `w239582`, `P.M08879 332–409`): for any $q>0$, $\chi\ne1$, yields $C_1$ such that $\sum_{m\in T}1/m\le C_1\sqrt{\log Y}$ for every $Y\ge2$ and finite $T\subseteq\mathbb N$ of admissible $m\le Y$.
  * `HarmonicImpliesCount` (`w191495`, archive line 305; proved by [`count_bound_from_prime_power_sieve`](../Edition/P/Arithmetic/P/PrimePowerLogarithmSieveBound.lean#L199-L247), `w007950`, `P.M01170 194–242`): deduces `InertEvenCount` (`w324770`, archive lines 302–303: $|T|\le CY/\sqrt{\log Y}$) with $C=1+2C_1C_2$, where $C_2\ge0$ satisfies `primePowerLogSum x ≤ C₂ x` for all $x\ge0$ ([lines 203–205](../Edition/P/Arithmetic/P/PrimePowerLogarithmSieveBound.lean#L203-L205), `P.M01170 198–200`).
    Dividing out the full prime-power part $p^{v_p(m)}$ (`p ^ m.factorization p`) for a prime $p$ preserves `IsInertEvenValuation χ` (`even_exponent_cond_div_prime_part`, starting at [line 84](../Edition/P/Arithmetic/P/PrimePowerLogarithmSieveBound.lean#L84), `P.M01170 79`, called at [line 218](../Edition/P/Arithmetic/P/PrimePowerLogarithmSieveBound.lean#L218), `P.M01170 213`), giving $\sum_{m\in T}\log m\le C_1C_2Y\sqrt{\log Y}$ ([lines 213–231](../Edition/P/Arithmetic/P/PrimePowerLogarithmSieveBound.lean#L213-L231), `P.M01170 208–226`); splitting $T$ at $\sqrt Y$ via `card_le_sqrt_add_of_sum_log_le` and using $\sqrt Y\le Y/\sqrt{\log Y}$ yields
    $$
    |T|\le\sqrt Y+\frac{2\,C_1C_2Y\sqrt{\log Y}}{\log Y}\le(1+2C_1C_2)\,\frac{Y}{\sqrt{\log Y}}.
    $$
  * `DegenerateSparseAssembly` (`w458703`, archive line 309; proved by [`few_values_of_special_form`](../Edition/P/Arithmetic/S/SparseValuesOfSpecialForms.lean#L285-L289), `w848976`, `P.M56095 280–284`): yields `DegenerateFormsSparse` (`w665932`, archive line 307: `IsCompositeOrQuadraticNorm f → sourceLandauFew f`) from `PolyDerivLowerCount`, `QuadraticNormCharacterExists` and `InertEvenCount`, dispatching $P(Q)$ and $c(u^2-\Delta v^2)+e$ to `few_values_of_nonlinear_composition` and `few_values_of_quadratic_norm`.

### How the Jacobi symbol gives the inert-prime character

`QuadraticNormCharacterExists` ([`P.M88718 296–297`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L302-L303)) is proved in the module `P.M29873`, which contains one definition and seven theorems (all but the last inside `QuadraticNormCharacter`, `w570825`).
For a nonsquare $\Delta\in\mathbb Z$ the modulus is $q=4|\Delta|$, and the character sends an odd $n$ to the Jacobi symbol $J(\Delta\mid n)$ and an even $n$ to $0$.
Here $J(a\mid b)$ is Mathlib's `J(a | b)` for $a\in\mathbb Z$ and $b\in\mathbb N$.
The module imports only `P.M88718`, for the two definitions in the statement; the lemmas it calls are Mathlib's.

1. **Even exponent at a prime where $\Delta$ is a nonsquare ([lines 18–58](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L18-L58), `P.M29873 12–52`).**
   [`even_norm_valuation_of_nonsquare`](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L18-L19) (`w054835`, `P.M29873 12–13`) takes a prime $l$ such that $\Delta$ is not a square in $\mathbb Z/l$, and proves that `n.factorization l` is even for every nonzero $n=|x^2-\Delta y^2|$.
   The proof is a strong induction on $n$ ([line 21](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L21), `P.M29873 15`).
   If $l\nmid n$, the exponent is $0$ ([lines 57–58](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L57-L58), `P.M29873 51–52`).
   If $l\mid n$, then $x^2-\Delta y^2=0$ in $\mathbb Z/l$ ([lines 25–28](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L25-L28), `P.M29873 19–22`).
   If $y$ were nonzero there, $\Delta=(xy^{-1})^2$ would be a square, so $y=0$ and then $x=0$ in $\mathbb Z/l$ ([lines 29–37](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L29-L37), `P.M29873 23–31`).
   Write $x=la$ and $y=lb$, so that $n=l^2\,|a^2-\Delta b^2|$ ([lines 38–43](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L38-L43), `P.M29873 32–37`).
   The number $n'=|a^2-\Delta b^2|$ is nonzero, and $n'<n$ because $l^2>1$ ([lines 44–53](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L44-L53), `P.M29873 38–47`).
   The exponent of $l$ in $n$ is $2$ plus its exponent in $n'$, which is even by the induction hypothesis ([lines 54–56](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L54-L56), `P.M29873 48–50`).
2. **Two facts about the modulus $4|\Delta|$ ([lines 60–70](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L60-L70), `P.M29873 54–64`).**
   [`odd_mod_four_mul_nat_abs_iff`](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L60-L61) (`w892686`, `P.M29873 54–55`) says that $n\bmod4|\Delta|$ is odd exactly when $n$ is odd, because $2$ divides $4|\Delta|$.
   [`coprime_four_mul_nat_abs_of_odd`](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L63-L70) (`w162530`, `P.M29873 57–64`) says that an odd $n$ with $\gcd(\Delta,n)=1$ is coprime to $4|\Delta|$.
3. **The character ([lines 72–98](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L72-L98), `P.M29873 66–92`).**
   [`jacobiCharacter`](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L72-L90) (`w862490`, `P.M29873 66–84`) takes $\Delta\ne0$ and defines a `DirichletCharacter ℤ (4 * Δ.natAbs)`.
   Its value at a residue class $a$ is $J(\Delta\mid a.\mathrm{val})$ if the representative `a.val` in $[0,4|\Delta|)$ is odd, and $0$ otherwise ([line 73](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L73), `P.M29873 67`).
   Three fields are proved.
   The value at the class of $1$ is $J(\Delta\mid1)=1$ ([lines 74–76](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L74-L76), `P.M29873 68–70`).
   For multiplicativity ([lines 77–82](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L77-L82), `P.M29873 71–76`), the representative of $ab$ is $(a.\mathrm{val}\cdot b.\mathrm{val})\bmod4|\Delta|$.
   By item 2 it is odd exactly when the product $a.\mathrm{val}\cdot b.\mathrm{val}$ is odd, that is, when both representatives are odd.
   In that case Mathlib's `jacobiSym.mod_right` (for odd $b$, $J(a\mid b)=J(a\mid b\bmod4|a|)$) removes the reduction, and `jacobiSym.mul_right'` splits the symbol of the product.
   Otherwise both sides are $0$.
   A non-unit goes to $0$ ([lines 83–90](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L83-L90), `P.M29873 77–84`): if `a.val` is odd and $\gcd(\Delta,a.\mathrm{val})=1$, item 2 would make $a$ a unit, so the gcd is not $1$ and `jacobiSym.eq_zero_iff` gives $J(\Delta\mid a.\mathrm{val})=0$.
   The hypothesis $\Delta\ne0$ is used here, to make the modulus nonzero ([line 84](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L84), `P.M29873 78`).
   [`jacobi_character_nat_cast`](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L92-L98) (`w535380`, `P.M29873 86–92`) evaluates the character at the class of any $n\in\mathbb N$: the value is $J(\Delta\mid n)$ for odd $n$ and $0$ for even $n$, again by item 2 and `jacobiSym.mod_right`.
4. **A number $b\equiv1\pmod{4r}$ with $J(p\mid b)=-1$ ([lines 100–138](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L100-L138), `P.M29873 94–132`).**
   [`exists_jacobi_neg_one_in_progression`](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L100-L101) (`w355853`, `P.M29873 94–95`) takes a prime $p$ and $r>0$ with $p\nmid r$.
   For $p=2$ ([lines 103–116](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L103-L116), `P.M29873 97–110`), the Chinese remainder theorem gives $b\equiv5\pmod8$ and $b\equiv1\pmod r$, since $8$ and $r$ are coprime.
   Then $b\equiv1$ modulo $4$ and modulo $r$, hence modulo $4r$.
   By `jacobiSym.at_two` and `ZMod.χ₈_nat_eq_if_mod_eight`, $J(2\mid b)=\chi_8(b)=-1$ because $b\equiv5\pmod8$.
   For odd $p$ ([lines 117–138](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L117-L138), `P.M29873 111–132`), `FiniteField.exists_nonsquare` gives a nonsquare $a\in\mathbb Z/p$.
   Since $p$ is coprime to $4r$, the Chinese remainder theorem gives $b\equiv a\pmod p$ and $b\equiv1\pmod{4r}$.
   Because $b\equiv1\pmod4$, quadratic reciprocity in the form `jacobiSym.quadratic_reciprocity_one_mod_four` gives $J(p\mid b)=J(b\mid p)$.
   This is $-1$ by `ZMod.nonsquare_iff_jacobiSym_eq_neg_one`, because $b\equiv a$ is not a square modulo $p$.
5. **An odd $b$ with $J(\Delta\mid b)=-1$ ([lines 140–199](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L140-L199), `P.M29873 134–193`).**
   [`exists_odd_jacobi_neg_one`](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L140-L141) (`w684881`, `P.M29873 134–135`) assumes only that $\Delta$ is not a square in $\mathbb Z$, so $\Delta\ne0$ ([lines 142–145](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L142-L145), `P.M29873 136–139`).
   The proof splits on whether every prime has an even exponent in $|\Delta|$ ([line 146](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L146), `P.M29873 140`).
   If so ([lines 147–177](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L147-L177), `P.M29873 141–171`), $|\Delta|=s^2$ with $s\ge1$.
   A nonnegative $\Delta$ would then be a square, so $\Delta<0$ and $\Delta=-s^2$.
   Take $b=4s^2-1$, which is odd and coprime to $s$ because $4s\cdot s-(4s^2-1)=1$.
   Then $J(\Delta\mid b)=J(-1\mid b)\,J(s\mid b)^2=\chi_4(b)\cdot1=-1$, since $b\equiv3\pmod4$ (`jacobiSym.at_neg_one`, `jacobiSym.sq_one` and `ZMod.χ₄_nat_three_mod_four`).
   If not ([lines 178–199](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L178-L199), `P.M29873 172–193`), let $p$ be a prime whose exponent $e$ in $|\Delta|$ is odd, and let $r=|\Delta|/p^e$.
   Then $r>0$, $p\nmid r$ and $\Delta=p^e\cdot\operatorname{sign}(\Delta)\,r$ ([lines 181–188](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L181-L188), `P.M29873 175–182`).
   Item 4 gives $b\equiv1\pmod{4r}$ with $J(p\mid b)=-1$, and such a $b$ is odd ([lines 189–193](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L189-L193), `P.M29873 183–187`).
   Since $|\operatorname{sign}(\Delta)\,r|=r$, `jacobiSym.mod_right` replaces $b$ by $b\bmod4r=1$ in the second factor below, and $(-1)^e=-1$ because $e$ is odd ([lines 194–199](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L194-L199), `P.M29873 188–193`):
   $$
   J(\Delta\mid b)=J(p\mid b)^e\cdot J(\operatorname{sign}(\Delta)\,r\mid b)=(-1)^e\cdot J(\operatorname{sign}(\Delta)\,r\mid1)=-1.
   $$
6. **Assembly ([lines 204–227](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L204-L227), `P.M29873 198–221`).**
   [`quadratic_norm_character_exists`](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L204-L227) (`w967193`, `P.M29873 198–221`) takes a nonsquare $\Delta$, so $\Delta\ne0$.
   It takes the odd $b$ with $J(\Delta\mid b)=-1$ from item 5 and returns $q=4|\Delta|>0$ with $\chi$ the character of item 3 ([lines 205–210](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L205-L210), `P.M29873 199–204`).
   The number $b$ shows $\chi\ne1$ ([lines 211–221](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L211-L221), `P.M29873 205–215`).
   Its symbol is not $0$, so $\gcd(\Delta,b)=1$ by `jacobiSym.eq_zero_iff`, and item 2 makes $b$ a unit modulo $4|\Delta|$.
   The trivial character takes the value $1$ at a unit, but $\chi(b)=J(\Delta\mid b)=-1$ by item 3.
   For admissibility ([lines 222–227](../Edition/P/Arithmetic/Q/QuadraticNormJacobiCharacter.lean#L222-L227), `P.M29873 216–221`), let $x^2-\Delta y^2\ne0$ and $m=|x^2-\Delta y^2|$, so $m>0$.
   Let $l$ be a prime with $\chi(l)=-1$.
   By item 3, $l$ is odd, since $\chi(l)=0$ for even $l$, and $J(\Delta\mid l)=-1$.
   Mathlib's `ZMod.nonsquare_of_jacobiSym_eq_neg_one` then says that $\Delta$ is not a square in $\mathbb Z/l$, and item 1 gives an even exponent of $l$ in $m$.

The outputs $0<q$ and $\chi\ne1$ are the two hypotheses of `InertEvenHarmonicSum` in the list above.
The statement does not ask that $q$ be the conductor of $\chi$, and the proof does not show it.

### How a quadratic irrational root of the top-degree form is reduced

One step of the sparse case treats the weight $\lambda=1$, a real quadratic irrational $a$, and a polynomial whose top-degree form vanishes to exactly half its degree at $x=ay$.
The module `P.M30380` proves the reduction for that step from three imported modules, and this subsection follows it.

For $\lambda=1$ the weight [`wt`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L75) (`P.M88718 69`) of a monomial $x^iy^j$ is $i+j$.
[`IsMaxWeight`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L77) (`P.M88718 71`) with $\lambda=1$ and $\mu=2k$ then says that every monomial of $f$ has degree at most $2k$ and one has degree $2k$.
The [`edgePolynomial`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L79-L80) (`P.M88718 73–74`) is $E(X)=\sum_{i+j=2k}f_{ij}X^i$, the top-degree form of $f$ at $y=1$.
[`edgeRootMultiplicity`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L82) (`P.M88718 76`) is the multiplicity of a real number $a$ as a root of $E$.

[`ExceptionalRootCases`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L156-L161) (`w558872`, `P.M88718 150–155`) gives five alternatives for a root of $E$: the inequality that the generic estimate needs, or one of four exceptional cases.
Its fourth alternative ([line 160](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L160), `P.M88718 154`) is $\lambda=1$ and $\mu=2k$, where $k\ge2$ is the multiplicity of $a$ and the minimal polynomial of $a$ over $\mathbb Q$ has degree two.
[`EvenCaseReduction`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L189-L190) (`w790625`, `P.M88718 183–184`) is the statement about that alternative.
Its hypotheses are `IsMaxWeight f 1 (2 * k)`, degree two for the minimal polynomial of $a$, $k\ge2$, and multiplicity exactly $k$.
Its conclusion is an alternative.
Either $f$ is a composite $P(Q)$ with $\deg P\ge2$ or a norm form $c(u^2-\Delta v^2)+e$ ([`IsCompositeOrQuadraticNorm`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L57-L58), `P.M88718 51–52`), or some real $b$ satisfies
[`HasAsymmetricAffineNormalForm`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L184-L187) (`P.M88718 178–181`).
That predicate asks for a real polynomial $F(u,v)$ and real numbers $a'\ne a$ and $b'$ with

$$
f(x,y)=F\bigl(x-ay-b,\;x-a'y-b'\bigr)
$$

over $\mathbb R$, and for three conditions on the monomials $u^iv^j$ of $F$.
Each has $i+j<2k$ or $(i,j)=(k,k)$, and none is $u^{k-1}v^k$.
The monomial $u^kv^k$ occurs.
Some monomial has $i<j$.

1. **The top-degree form is a constant times a $k$-th power ([lines 143–177](../Edition/P/Arithmetic/Q/QuadraticLeadingFormFactorization.lean#L143-L177), `P.M54226 138–172`).**
   Write the minimal polynomial of $a$ as $X^2+p_1X+p_0$ and put $q_a(x,y)=x^2+p_1xy+p_0y^2$, which is [`homogenizedQuadraticMinpoly`](../Edition/P/Arithmetic/Q/QuadraticLeadingFormFactorization.lean#L16-L17) (`w040228`, `P.M54226 11–12`).
   [`exists_quadratic_power_remainder`](../Edition/P/Arithmetic/Q/QuadraticLeadingFormFactorization.lean#L143-L145) (`w173877`, `P.M54226 138–140`) takes $k\ge1$ and the first, second and fourth hypotheses above, and gives a rational $c\ne0$ and a polynomial $R$ of total degree less than $2k$ with $f=c\,q_a^k+R$.
   The polynomial $E$ is not zero, because $f$ has a monomial of degree $2k$ and its coefficient is a coefficient of $E$ ([lines 146–151](../Edition/P/Arithmetic/Q/QuadraticLeadingFormFactorization.lean#L146-L151), `P.M54226 141–146`).
   That identification of coefficients is [`coeff_weight_one_slice`](../Edition/P/Arithmetic/Q/QuadraticLeadingFormFactorization.lean#L75-L76) (`w966853`, `P.M54226 70–71`), and [`nat_degree_weight_one_slice_le`](../Edition/P/Arithmetic/Q/QuadraticLeadingFormFactorization.lean#L88) (`w797934`, `P.M54226 83`) gives $\deg E\le2k$.
   [`quadratic_minpoly_pow_dvd`](../Edition/P/Arithmetic/Q/QuadraticLeadingFormFactorization.lean#L94-L96) (`w100189`, `P.M54226 89–91`) says that a nonzero rational polynomial with $a$ as a real root of multiplicity at least $i$ is divisible by the $i$-th power of the minimal polynomial.
   Its proof is an induction on $i$ ([lines 98–114](../Edition/P/Arithmetic/Q/QuadraticLeadingFormFactorization.lean#L98-L114), `P.M54226 93–109`).
   The polynomial vanishes at $a$, so the minimal polynomial divides it.
   The minimal polynomial is irreducible over $\mathbb Q$, hence separable, so $a$ is a simple root of it.
   Root multiplicities add in a product, so the quotient has $a$ as a root of multiplicity at least $i-1$, and the induction hypothesis applies to it.
   [`eq_const_mul_quadratic_minpoly_pow`](../Edition/P/Arithmetic/Q/QuadraticLeadingFormFactorization.lean#L116-L119) (`w403995`, `P.M54226 111–114`) applies this to $E$ with $i=k$.
   The quotient has degree at most $2k-2k=0$, so $E=c\,(X^2+p_1X+p_0)^k$ with $c\ne0$ ([lines 120–129](../Edition/P/Arithmetic/Q/QuadraticLeadingFormFactorization.lean#L120-L129), `P.M54226 115–124`).
   The polynomial $c\,q_a^k$ is homogeneous of degree $2k$ ([lines 154–155](../Edition/P/Arithmetic/Q/QuadraticLeadingFormFactorization.lean#L154-L155), `P.M54226 149–150`), and at $y=1$ it is $E$ ([lines 156–158](../Edition/P/Arithmetic/Q/QuadraticLeadingFormFactorization.lean#L156-L158), `P.M54226 151–153`).
   Put $R=f-c\,q_a^k$.
   In degree above $2k$ both terms have coefficient zero, and in degree $2k$ both coefficients are the coefficient of $E$, so every monomial of $R$ has degree less than $2k$ ([lines 159–173](../Edition/P/Arithmetic/Q/QuadraticLeadingFormFactorization.lean#L159-L173), `P.M54226 154–168`).
2. **Conjugation on $\mathbb Q(a)$ ([lines 26–89](../Edition/P/Arithmetic/C/ConjugationOnQuadraticIrrationals.lean#L26-L89), `P.M34344 20–83`).**
   [`exists_quadratic_conjugation`](../Edition/P/Arithmetic/C/ConjugationOnQuadraticIrrationals.lean#L26-L30) (`w101649`, `P.M34344 20–24`) takes $a$ with minimal polynomial of degree two.
   It gives an intermediate field $K$ of $\mathbb R/\mathbb Q$, a ring homomorphism $\tau\colon K\to K$ and elements $\alpha,\alpha'\in K$ such that $\alpha$ is $a$, $\alpha\ne\alpha'$, $\tau\alpha=\alpha'$, $\tau\circ\tau$ is the identity, every element fixed by $\tau$ is rational, $\alpha+\alpha'=-p_1$ and $\alpha\alpha'=p_0$.
   The field is $K=\mathbb Q(a)$ and $\alpha$ is its generator, which satisfies $\alpha^2+p_1\alpha+p_0=0$ ([lines 37–45](../Edition/P/Arithmetic/C/ConjugationOnQuadraticIrrationals.lean#L37-L45), `P.M34344 31–39`).
   The second root is defined as $\alpha'=-p_1-\alpha$ ([lines 46–49](../Edition/P/Arithmetic/C/ConjugationOnQuadraticIrrationals.lean#L46-L49), `P.M34344 40–43`).
   The power basis $1,\alpha$ of $K$ gives the $\mathbb Q$-algebra homomorphism $\sigma$ with $\sigma\alpha=\alpha'$ through `PowerBasis.lift` ([lines 50–52](../Edition/P/Arithmetic/C/ConjugationOnQuadraticIrrationals.lean#L50-L52), `P.M34344 44–46`).
   Since $\sigma\alpha'=-p_1-\alpha'=\alpha$, the composite $\sigma\circ\sigma$ fixes the generator and is the identity ([lines 53–56](../Edition/P/Arithmetic/C/ConjugationOnQuadraticIrrationals.lean#L53-L56), `P.M34344 47–50`).
   If $\alpha=\alpha'$ then $\alpha=-p_1/2$ is rational and the minimal polynomial of $a$ has degree one ([lines 57–67](../Edition/P/Arithmetic/C/ConjugationOnQuadraticIrrationals.lean#L57-L67), `P.M34344 51–61`).
   An element of $K$ is $c_1\alpha+c_0$ with rational $c_0,c_1$.
   If $\sigma$ fixes it then $c_1(\alpha-\alpha')=0$, so $c_1=0$ ([lines 72–87](../Edition/P/Arithmetic/C/ConjugationOnQuadraticIrrationals.lean#L72-L87), `P.M34344 66–81`).
   The sum and the product follow from the definition of $\alpha'$ and the quadratic equation ([lines 88–89](../Edition/P/Arithmetic/C/ConjugationOnQuadraticIrrationals.lean#L88-L89), `P.M34344 82–83`).
3. **The assembly ([lines 17–48](../Edition/P/Arithmetic/Q/QuadraticEdgeRootDichotomy.lean#L17-L48), `P.M30380 11–42`).**
   [`quadratic_edge_root_dichotomy`](../Edition/P/Arithmetic/Q/QuadraticEdgeRootDichotomy.lean#L17) (`w865985`, `P.M30380 11`) first calls items 1 and 2 ([lines 19–20](../Edition/P/Arithmetic/Q/QuadraticEdgeRootDichotomy.lean#L19-L20), `P.M30380 13–14`).
   Item 1 needs only $k\ge1$, which follows from $k\ge2$.
   From the sum and the product, $q_a=(x-\alpha y)(x-\alpha'y)$ over $K$ ([lines 21–25](../Edition/P/Arithmetic/Q/QuadraticEdgeRootDichotomy.lean#L21-L25), `P.M30380 15–19`), so

   $$
   f=c\,\bigl((x-\alpha y)(x-\alpha'y)\bigr)^k+R
   $$

   over $K$ ([lines 26–29](../Edition/P/Arithmetic/Q/QuadraticEdgeRootDichotomy.lean#L26-L29), `P.M30380 20–23`).
   The total degree of $R$ is the same over $K$, because $\mathbb Q\to K$ is injective ([lines 30–31](../Edition/P/Arithmetic/Q/QuadraticEdgeRootDichotomy.lean#L30-L31), `P.M30380 24–25`).
   These are the hypotheses of [`exists_asymmetric_conjugate_normal_form`](../Edition/P/Arithmetic/C/ConjugateFactorNormalForm.lean#L56-L65) (`P.M46702 51–60`), called in [line 32](../Edition/P/Arithmetic/Q/QuadraticEdgeRootDichotomy.lean#L32) (`P.M30380 26`).
   Its conclusion is that $f$ is a composite or a norm form, or that there are $F\in K[u,v]$ and $b\in K$ with $f=F(x-\alpha y-b,\;x-\alpha'y-\tau b)$ and the three conditions on the monomials of $F$.
   The substitution is [`affineFactorSubstitution`](../Edition/P/Arithmetic/A/AffineFactorCoordinateChanges.lean#L19-L20) (`w739475`, `P.M00797 13–14`).
   Its second argument is the conjugate of its first.
   The rest of `P.M46702` proves that theorem ([lines 56–198](../Edition/P/Arithmetic/C/ConjugateFactorNormalForm.lean#L56-L198), `P.M46702 51–193`).
   Write $u=x-\alpha y$ and $v=x-\alpha'y$. In these coordinates the remainder keeps total degree below $2k$, so $f=G(u,v)$ with $G=c\,u^kv^k+\tilde R$ and $\deg\tilde R<2k$ ([lines 70–80](../Edition/P/Arithmetic/C/ConjugateFactorNormalForm.lean#L70-L80), `P.M46702 65–75`).
   Let $\rho$ be the coefficient of $u^{k-1}v^k$ in $\tilde R$ and $b=-\rho/(ck)$. Shifting $G$ by $b$ in the first variable and $\tau b$ in the second gives $F$ with $f=F(u-b,\;v-\tau b)$ ([lines 81–84](../Edition/P/Arithmetic/C/ConjugateFactorNormalForm.lean#L81-L84), `P.M46702 76–79`).
   The shift leaves the coefficients of total degree at least $2k$ alone, so the only such monomial of $F$ is $U^kV^k$, with coefficient $c$. It changes the coefficient of $U^{k-1}V^k$ to $\rho+ckb=0$ ([lines 85–100](../Edition/P/Arithmetic/C/ConjugateFactorNormalForm.lean#L85-L100), `P.M46702 80–95`).
   Since $f$ has rational coefficients, and $\tau$ is an involution that swaps $\alpha,\alpha'$ and $b,\tau b$, applying $\tau$ to the coefficients of $F$ and swapping its variables gives $F$ back. So the coefficient of $U^{m_1}V^{m_0}$ is $\tau$ of the coefficient of $U^{m_0}V^{m_1}$ ([lines 101–124](../Edition/P/Arithmetic/C/ConjugateFactorNormalForm.lean#L101-L124), `P.M46702 96–119`).
   If some monomial $U^{m_0}V^{m_1}$ of $F$ has $m_0<m_1$, then $F$ and $b$ give the second alternative: every monomial has degree below $2k$ or is $U^kV^k$, the monomial $U^{k-1}V^k$ is absent, and $U^kV^k$ is present ([lines 125–136](../Edition/P/Arithmetic/C/ConjugateFactorNormalForm.lean#L125-L136), `P.M46702 120–131`).
   Otherwise the symmetry rules out $m_0>m_1$ as well, so every monomial is a power of $UV$ ([lines 137–147](../Edition/P/Arithmetic/C/ConjugateFactorNormalForm.lean#L137-L147), `P.M46702 132–142`). Then $F=\tilde P(UV)$ for a one-variable $\tilde P$ whose coefficients are fixed by $\tau$, hence rational, so $\tilde P$ comes from some $P\in\mathbb Q[t]$. Its coefficient at $k$ is $c\ne0$, so $\deg P\ge k\ge2$ ([lines 148–185](../Edition/P/Arithmetic/C/ConjugateFactorNormalForm.lean#L148-L185), `P.M46702 143–180`).
   The product $(x-\alpha y-b)(x-\alpha'y-\tau b)$ is fixed by $\tau$ too, so it is a quadratic polynomial $Q\in\mathbb Q[x,y]$, and $f=P(Q)$ is composite ([lines 186–198](../Edition/P/Arithmetic/C/ConjugateFactorNormalForm.lean#L186-L198), `P.M46702 181–193`).
   In the first case the reduction returns the first alternative ([line 33](../Edition/P/Arithmetic/Q/QuadraticEdgeRootDichotomy.lean#L33), `P.M30380 27`).
   In the second case let $j\colon K\to\mathbb R$ be the inclusion ([lines 34–37](../Edition/P/Arithmetic/Q/QuadraticEdgeRootDichotomy.lean#L34-L37), `P.M30380 28–31`).
   The witnesses are $b:=j(b)$, the polynomial $F$ with $j$ applied to its coefficients, $a'=j(\alpha')$ and $b'=j(\tau b)$, and $a'\ne a$ because $j$ is injective ([line 38](../Edition/P/Arithmetic/Q/QuadraticEdgeRootDichotomy.lean#L38), `P.M30380 32`).
   The identity over $\mathbb R$ comes from the one over $K$ and [`map_factor_substitution`](../Edition/P/Arithmetic/A/AffineFactorCoordinateChanges.lean#L69-L71) (`w223317`, `P.M00797 63–65`), which moves a ring homomorphism through the substitution ([lines 39–43](../Edition/P/Arithmetic/Q/QuadraticEdgeRootDichotomy.lean#L39-L43), `P.M30380 33–37`).
   The three conditions on monomials pass to the image of $F$, because an injective homomorphism does not change the support ([lines 44–48](../Edition/P/Arithmetic/Q/QuadraticEdgeRootDichotomy.lean#L44-L48), `P.M30380 38–42`).

So in the real normal form $a'$ is the conjugate of $a$ and $b'$ is the conjugate of $b$.
`HasAsymmetricAffineNormalForm` records only $a'\ne a$.

The theorem is the field `quadratic_edge_root_dichotomy` of the bundle `PackingReductionLemmas` ([line 371](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L371), `P.M88718 365`), filled in [line 84](../Edition/P/Arithmetic/S/ShafarevichPairingReduction.lean#L84) (`P.M00790 78`).
The conditional theorem passes the field to `assemble_edge_root_alternatives` ([lines 411–414](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L411-L414), `P.M88718 405–408`), which is [`assemble_edge_root_alternatives`](../Edition/P/Arithmetic/E/EdgeRootAlternativesByReciprocalSwap.lean#L84-L85) (`w131146`, `P.M89022 78–79`).
There [`small`](../Edition/P/Arithmetic/E/EdgeRootAlternativesByReciprocalSwap.lean#L21-L25) (`P.M89022 15–19`) reaches the fourth alternative of `ExceptionalRootCases` and applies the reduction ([lines 34–39](../Edition/P/Arithmetic/E/EdgeRootAlternativesByReciprocalSwap.lean#L34-L39), `P.M89022 28–33`).
A composite or a norm form is the middle alternative of the conclusion.
A normal form goes to [`QuadraticIrrationalEvenCase`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L199-L200) (`w180748`, `P.M88718 193–194`), which gives the power-saving count on a region $|x-ay|\le\kappa y$, $y>c$ around the line $x=ay$.

## Two different sector statements

Both assume a **real** polynomial giving a bijection from the specified lattice
points onto the natural numbers, including zero, embedded in $\mathbb R$.

* **Any angular sector.** For any real $s<t$, take every integer pair
  $(r\cos\theta,r\sin\theta)$ with $r\ge0$ and $s\le\theta\le t$.
  The conclusion is total degree two. There is no upper bound on $t-s$
  ([`Statements.PolynomialValues 38–43`](../Edition/Statements/PolynomialValues.lean#L38-L43)).
* **A wedge with horizontal lower edge.** For any real $\alpha>0$ take
  $(x,y)\in\mathbb N^2$ with $y\le\alpha x$. The conclusion is total degree
  two **and** $\neg\mathrm{Irrational}(\alpha)$ ([`Statements.PolynomialValues 29–31`](../Edition/Statements/PolynomialValues.lean#L29-L31)).

For $\alpha=1$ the wedge is the angular sector $[0,\pi/4]$.
Write $T_x=x(x+1)/2$. Then $T_x+y$ takes the consecutive values
$T_x,\ldots,T_{x+1}-1$ on row $x$. These intervals partition the naturals.
The theorem gives necessary conditions and makes no existence claim for other slopes.

## Why a packing cannot have degree three or higher

[`P.M06320 9–28`](../Edition/P/Arithmetic/S/SectorDegreeTwoAssembly.lean#L14-L33) assembles the angular result. The rational points of a sector
form a finite nonempty union of wedges in integer coordinates changed by
matrices of determinant $\pm1$ ([`P.M60960 15–28`](../Edition/P/Arithmetic/A/AngularSectorPackingFramework.lean#L20-L34) and [`P.M54497 216–219`](../Edition/P/Arithmetic/R/RationalSectorDecomposition.lean#L221-L224)).
There is a rational polynomial agreeing with the real one. Apply a
$\mathbb Q$-linear functional $\mathbb R\to\mathbb Q$ fixing $1$ to its
coefficients. This preserves its natural outputs on the domain. A grid in one
wedge forces polynomial equality after extension of scalars
([`P.M01165 87–134`](../Edition/P/Arithmetic/S/SectorPolynomialDescent.lean#L92-L139), compare [`P.M20608 58–143`](../Edition/P/Arithmetic/R/RealSectorPackingByRationalProjection.lean#L63-L148)).

For degree at least three, [`P.M76082 230–253`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L235-L258) uses the packing hypotheses to
obtain the sparse estimate off a curve on the union. The special forms with
few values cannot cover the naturals. A section can now take integral pairs,
because negative parameters may fall outside the sector. Instead, the proof
forces the finite list of sections to supply **every sufficiently large output**.

The key is eventual periodicity. A late missed value $m$ would force misses at
$m+jD$ for every natural $j$ and some positive $D$. This produces linearly many
misses, contradicting the two sublinear bounds ([`P.M25217 257–303`](../Edition/P/Arithmetic/P/PolynomialSectionPeriodicity.lean#L262-L308)).

### Splitting a sector into unimodular pieces and descending to a rational polynomial

The framework module contributes definitions, not the existence proof. An angular sector is $\{z\mid \exists r\,\theta,\ 0\le r\wedge s\le\theta\wedge\theta\le t\wedge
z=(r\cos\theta,r\sin\theta)\}$ ([`P.M60960 8–9`](../Edition/P/Arithmetic/A/AngularSectorPackingFramework.lean#L13-L14)), and `sourceDegreeTwo` asks for $f$ of total degree $2$ from bijectivity on its
integer points ([`P.M60960 11–13`](../Edition/P/Arithmetic/A/AngularSectorPackingFramework.lean#L16-L18)). A piece is integer data $a,b,c,d$, a real $\alpha$, the exact disjunction $ad-bc=1\lor ad-bc=-1$, and $0<\alpha$
([`P.M60960 15–19`](../Edition/P/Arithmetic/A/AngularSectorPackingFramework.lean#L20-L24)). Its set is the rational preimage of a slope sector under
$(z_1,z_2)\mapsto(az_1+bz_2,cz_1+dz_2)$ ([`P.M60960 21`](../Edition/P/Arithmetic/A/AngularSectorPackingFramework.lean#L26-L27)), where $\mathrm{slopeSector}\ \alpha=\{z\mid0\le z_2\wedge(z_2:\mathbb R)\le\alpha z_1\}$
([`P.M50596 15`](../Edition/P/Arithmetic/S/SectorPackingReductionFramework.lean#L20)). A cover is a list $P\ne[]$ with $z\in S\iff\exists p\in P,\ z\in p.\mathrm{set}$
for rational $z$ ([`P.M60960 23`](../Edition/P/Arithmetic/A/AngularSectorPackingFramework.lean#L29)). `PacksLatticeSet f S` is bijectivity of `val f` from integer points of $S$ onto natural casts in $\mathbb Q$
([`P.M60960 25–26`](../Edition/P/Arithmetic/A/AngularSectorPackingFramework.lean#L31-L32)), and `SourceSectorDecomposition` is the cover assertion for every $s<t$
([`P.M60960 28`](../Edition/P/Arithmetic/A/AngularSectorPackingFramework.lean#L34)). The reduction predicates package the later inputs as hypotheses:
`SectorUnionPackingSparsity` from a cover, packing, and $3\le f.\mathrm{totalDegree}$, reduced from seven inputs including `DegenerateFormsSparse` and `SparseMissesNatural`
([`P.M60960 30–33`](../Edition/P/Arithmetic/A/AngularSectorPackingFramework.lean#L36-L41)); eventual sections from a cover, packing, and power-saving count
([`P.M60960 35–37`](../Edition/P/Arithmetic/A/AngularSectorPackingFramework.lean#L43-L46)); and `AngularSectorDegreeReduction` as
$\mathrm{SourceSectorDecomposition}\to\mathrm{SectorUnionPackingDegree}\to\mathrm{sourceDegreeTwo}$ ([`P.M60960 43–45`](../Edition/P/Arithmetic/A/AngularSectorPackingFramework.lean#L53-L56)).

The decomposition itself is proved in `P.M54497`:

1. **Splitting and finite unions.** If $s\le m$ and $m\le t$ (both $\le$), then $\mathrm{sourceSector}\ s\ t=\mathrm{sourceSector}\ s\ m\cup\mathrm{sourceSector}\ m\ t$
   ([`P.M54497 9–19`](../Edition/P/Arithmetic/R/RationalSectorDecomposition.lean#L14-L24)). Covers of $A$ and $B$ give a cover of $A\cup B$ by the appended list $P\mathbin{+\mkern-8mu+}Q$, nonempty already from $P\ne[]$
   ([`P.M54497 21–33`](../Edition/P/Arithmetic/R/RationalSectorDecomposition.lean#L26-L38)).
2. **Cross-product test.** For $0<b-a$ and $b-a<\pi$ (both strict), $(z_1,z_2)$ is in the sector iff
 $0\le\cos a\,z_2-\sin a\,z_1$ and $0\le z_1\sin b-z_2\cos b$ ([`P.M54497 35–85`](../Edition/P/Arithmetic/R/RationalSectorDecomposition.lean#L40-L90)).
 Forward, the two expressions are $r\sin(\theta-a)$ and $r\sin(b-\theta)$ with $r\ge0$.
3. **A primitive ray between two directions.** If $|u_1|,|u_2|,|v_1|,|v_2|\le1$ and $0<u_1v_2-u_2v_1$ (strict), there are integers $w_1,w_2,x,y$ with $xw_1+yw_2=1$, $0<u_1w_2-u_2w_1$, and $0<w_1v_2-w_2v_1$ (both strict)
   ([`P.M54497 116–157`](../Edition/P/Arithmetic/R/RationalSectorDecomposition.lean#L121-L162)). The proof takes $N>4/(u_1v_2-u_2v_1)$, floors $N(u+v)$ coordinatewise (error $\le1$ in
 absolute value), gets both determinants $>0$ since the error is at most $2<N(u_1v_2-u_2v_1)$, then divides the floored pair by its positive gcd; Bézout is `Int.gcd_eq_gcd_ab`.
4. **One piece from a primitive ray.** Given $xw_1+yw_2=1$, $\sigma=1\lor\sigma=-1$, and the strict witness $0<\sigma(w_1v_2-w_2v_1)$, some piece $p$ satisfies, for rational $z$, $z\in p.\mathrm{set}$ iff both
 $0\le\sigma(w_1z_2-w_2z_1)$ and $0\le\sigma(z_1v_2-z_2v_1)$ ([`P.M54497 87–114`](../Edition/P/Arithmetic/R/RationalSectorDecomposition.lean#L92-L119)).
 It chooses $m\in\mathbb N$ above $-((xv_1+yv_2)/(\sigma(w_1v_2-w_2v_1)))$, so the denominator $(x-m\sigma w_2)v_1+(y+m\sigma w_1)v_2$ is $>0$; the piece has
 $(a,b,c,d)=(x-m\sigma w_2,\ y+m\sigma w_1,\ -\sigma w_2,\ \sigma w_1)$, determinant exactly $\sigma$ by `linear_combination σ * hb`, and
 $\alpha$ the displayed positive ratio (`div_pos`) ([`P.M54497 92–103`](../Edition/P/Arithmetic/R/RationalSectorDecomposition.lean#L97-L108)).
 Clearing that denominator (`le_div_iff₀ hA`) turns the slope-sector inequalities into the two cross inequalities (`linarith` both ways from the key identity)
   ([`P.M54497 104–114`](../Edition/P/Arithmetic/R/RationalSectorDecomposition.lean#L109-L119)).
5. **Width at most one, then arbitrary width.** Assume $0<t-s$ (strict) and $t-s\le1$ ($\le$). Then $t-s<\pi$ (from `pi_gt_three`), the boundary determinant is $\sin(t-s)>0$, and step 3
 applied to $(\cos s,\sin s)$, $(\cos t,\sin t)$ feeds step 4 twice: once with $\sigma=1$ toward the upper edge and once with $\sigma=-1$ toward the lower edge, giving the two-element nonempty list $[p_1,p_2]$
   ([`P.M54497 159–171`](../Edition/P/Arithmetic/R/RationalSectorDecomposition.lean#L164-L176)). Membership is checked by cases on $0\le w_1z_2-w_2z_1$ ($\le$), using the two ring identities relating the cross products
   ([`P.M54497 177–198`](../Edition/P/Arithmetic/R/RationalSectorDecomposition.lean#L182-L203)). Induction on $n$ extends this to $t-s\le n+1$, splitting at $s+1$ in the successor case
   ([`P.M54497 200–211`](../Edition/P/Arithmetic/R/RationalSectorDecomposition.lean#L205-L216)). Finally `cut2` proves `SourceSectorDecomposition`: from $s<t$ take $n\ge t-s$ (`exists_nat_ge`) and apply the induction
   ([`P.M54497 216–219`](../Edition/P/Arithmetic/R/RationalSectorDecomposition.lean#L221-L224)).

The descent to a rational polynomial is `sector_descent_of_inputs` in `P.M01165`, which proves the reduction implication above, so its two antecedents are hypotheses
(`hSetConstruction`, `hPolynomialAux`) introduced at the start, not proved there ([`P.M01165 87–134`](../Edition/P/Arithmetic/S/SectorPolynomialDescent.lean#L92-L139)).

1. **Coefficient projection.** `projectCoefficients φ f` replaces each coefficient by $\varphi(\mathrm{coeff})$, summed over the support
   ([`P.M01165 10–11`](../Edition/P/Arithmetic/S/SectorPolynomialDescent.lean#L15-L16)), and for rational $x$, evaluation commutes:
 $\mathrm{eval}_x(\mathrm{projectCoefficients}\ \varphi\ f) =\varphi(\mathrm{eval}_{\bar x} f)$
   ([`P.M01165 13–22`](../Edition/P/Arithmetic/S/SectorPolynomialDescent.lean#L18-L27)). Casting a rational polynomial back up also commutes with evaluation
   ([`P.M01165 24–28`](../Edition/P/Arithmetic/S/SectorPolynomialDescent.lean#L29-L33)).
2. **A $\mathbb Q$-linear functional fixing $1$.** The proof sets $S$ to the rational points of the sector, obtains
 $\langle\varphi,h\varphi\rangle$ from `Module.Projective.exists_dual_eq_one ℚ` at $(1:\mathbb R)\ne0$, so $h\varphi$ is used as $\varphi(1)=1$, and puts
 $F=\mathrm{projectCoefficients}\ \varphi\ f$ ([`P.M01165 87–95`](../Edition/P/Arithmetic/S/SectorPolynomialDescent.lean#L92-L100)). For an integer point $z$ in the real sector, `hf.mapsTo` gives $n\in\mathbb N$ with
 $f(z)=n$; rewriting with $\varphi(n)=n$ (via `map_nsmul` and $h\varphi$) yields $(\mathrm{val}\ F\ z:\mathbb R)=f(z)$ (`hIntPairCondition`)
   ([`P.M01165 96–107`](../Edition/P/Arithmetic/S/SectorPolynomialDescent.lean#L101-L112)). Thus $F$ takes the same natural outputs as $f$ on the domain, before equality of polynomials is known.
3. **A grid inside one piece forces $f=\bar F$.** `liftPolynomials p k` is the linear substitution built from the determinant
 $ad-bc$ and the shear parameter $k$ ([`P.M01165 35–37`](../Edition/P/Arithmetic/S/SectorPolynomialDescent.lean#L40-L42)); evaluating it at natural $(x,y)$ returns the cast of `inverseShearedLatticePoint p k x y`
   ([`P.M01165 39–43`](../Edition/P/Arithmetic/S/SectorPolynomialDescent.lean#L44-L48)), and the inverse evaluation returns $y$, using `cast_det_mul_det_eq_one` from
 `P.M76082` ([`P.M01165 45–51`](../Edition/P/Arithmetic/S/SectorPolynomialDescent.lean#L50-L56)). Hence if a real $D$ vanishes at every such lift for all $x,y\in\mathbb N$, then
 $D=0$: with $E=\mathrm{aeval}(\mathrm{liftPolynomials}\ p\ k)\ D$ and $d=E.\mathrm{totalDegree}$, `E` vanishes on the product grid $(\mathrm{range}\ (d+1))^{\mathrm{image}}$ in each
 coordinate (cardinality $d+1>\mathrm{degreeOf}$), so $E=0$, and the inverse evaluation gives $D=0$ at an arbitrary real point
   ([`P.M01165 53–82`](../Edition/P/Arithmetic/S/SectorPolynomialDescent.lean#L58-L87)). In the application the cover supplies a piece $p\in P$, and
 $k\ge1/p.\alpha$ (`exists_nat_ge`) is converted by `div_le_iff₀ p.pos` to $1\le(k:\mathbb R)\,p.\alpha$ ($\le$) ([`P.M01165 103–106`](../Edition/P/Arithmetic/S/SectorPolynomialDescent.lean#L108-L111)).
 The imported grid lemma then puts every lift of a natural pair inside that piece, hence in $S$; subtracting $\bar F$ and applying step 2 gives
 $f=\mathrm{map}\ (\mathrm{algebraMap}\ \mathbb Q\ \mathbb R)\ F$ ([`P.M01165 108–118`](../Edition/P/Arithmetic/S/SectorPolynomialDescent.lean#L113-L123)).
4. **Transport of packing and degree.** From `hIntPairCondition`, the maps-to, injectivity, and surjectivity parts of `hf` transfer to `PacksLatticeSet F S` (injectivity uses `hf.injOn` after rewriting both values by
 step 2), and `(map (algebraMap ℚ ℝ) F).totalDegree = F.totalDegree` by support injectivity; applying the hypothesized `hPolynomialAux F S hS hFOnS` closes the goal
   ([`P.M01165 114–134`](../Edition/P/Arithmetic/S/SectorPolynomialDescent.lean#L119-L139)).

Compare the wedge analogue in `P.M20608`, where no unimodular pieces are needed. After the same functional $\varphi$ with $\varphi(1)=1$ and the private duplicate of
coefficient projection ([`P.M20608 10–22`](../Edition/P/Arithmetic/R/RealSectorPackingByRationalProjection.lean#L15-L27)), `hEvalCast` gives equality on natural pairs with $(b:\mathbb R)\le\alpha a$ ([`P.M20608 58–68`](../Edition/P/Arithmetic/R/RealSectorPackingByRationalProjection.lean#L63-L73)).
Equality of polynomials is forced on the shifted rectangle $\{N,\dots,N+d\}\times\{0,\dots,d\}$ for $D=f-\bar F$, $d=D.\mathrm{totalDegree}$,
$N=\lceil d/\alpha\rceil_+$ ([`P.M20608 69–77`](../Edition/P/Arithmetic/R/RealSectorPackingByRationalProjection.lean#L74-L82)): $j\le d\le\alpha N\le\alpha(N+i)$ puts every grid point in the wedge
([`P.M20608 97–107`](../Edition/P/Arithmetic/R/RealSectorPackingByRationalProjection.lean#L102-L112)).
The integer-point characterization then transfers packing to the slope sector, and the two hypothesized rational inputs `hD`, `hA` are applied in order
([`P.M20608 113–143`](../Edition/P/Arithmetic/R/RealSectorPackingByRationalProjection.lean#L118-L148)).

### Where the period and the contradiction come from

Call $n$ covered when some section in the finite list gives an integral
point of the domain at which $f$ takes the value $n$
([`P.M25217 143–145`](../Edition/P/Arithmetic/P/PolynomialSectionPeriodicity.lean#L148-L150)). The period is built from the denominators of the
sections. Take $D$ to be the product, over all sections in the list, of
the denominators of all coefficients of both component polynomials. Then
$D>0$ and every coefficient denominator divides $D$ ([`P.M25217 166–171`](../Edition/P/Arithmetic/P/PolynomialSectionPeriodicity.lean#L171-L176)).
Shifting the parameter by $D$ does not change integrality of a section
value: in $p(n+D)-p(n)$ the factor $(n+D)^i-n^i$ is divisible by $D$,
which cancels each denominator ([`P.M25217 35–53`](../Edition/P/Arithmetic/P/PolynomialSectionPeriodicity.lean#L40-L58)). Membership of a
section value in the domain is eventually constant along the parameter,
because it is governed by finitely many polynomial sign conditions, so
after some threshold $n_1$ membership at $n$ and at $n+D$ agree for every
section at once. Induction on $k$ then gives the stated equivalence of
coverage at $n$ and at $n+kD$ for all $n\ge n_1$ ([`P.M25217 172–189`](../Edition/P/Arithmetic/P/PolynomialSectionPeriodicity.lean#L177-L194)).

The sublinear count of misses is also explicit. Choose, for each $n$, a
domain point with $f$-value $n$, using surjectivity onto the naturals.
Split the missed values up to $N$ according to whether the chosen point
lies on $H=0$. Off that curve the chosen points are distinct, since their
$f$-values are, and the sparse estimate bounds them by $CN^{1-\delta}$.
For each remaining missed value $n$, the chosen point $z(n)$ lies on
$H=0$ and no section gives that point at $n$. This one witness per
value suffices for the curve bound, which counts distinct values and gives
$C'N^{1/2}$. Adding the two parts bounds all misses by
$CN^{1-\delta}+C'N^{1/2}$ ([`P.M25217 191–231`](../Edition/P/Arithmetic/P/PolynomialSectionPeriodicity.lean#L196-L236)).

For every $P>0$ there is then a threshold $x_0$ beyond which this bound is
$<N/P$: dividing by $N$ leaves $|C|N^{-\delta}+|C'|N^{-1/2}\to0$
([`P.M25217 233–252`](../Edition/P/Arithmetic/P/PolynomialSectionPeriodicity.lean#L238-L257)). Now suppose some $m\ge n_1+1$ were missed. Apply
the threshold with $P=m+D$. Set $k=\lceil x_0\rceil_+$, the least
nonnegative integer at least $x_0$, and $N=m+kD$. Since $D\ge1$,
we have $x_0\le k\le N$. The
periodicity gives $k+1$ distinct misses $m+jD\le N$ for $j=0,\ldots,k$,
while the count and the threshold give
$k+1\le CN^{1-\delta}+C'N^{1/2}<N/(m+D)\le k+1$, since
$N=m+kD\le(k+1)(m+D)$. This contradiction proves the claim at large
outputs ([`P.M25217 257–303`](../Edition/P/Arithmetic/P/PolynomialSectionPeriodicity.lean#L262-L308)).

Adjoin constant parametrizations for the finitely many small outputs. By
injectivity the resulting list would cover every point of the domain. A
two-dimensional grid has a point outside any such list
([`P.M83910 10–17`](../Edition/P/Arithmetic/P/PackingDegreeOnUnimodularSectorUnions.lean#L15-L22) and [`P.M83910 125–149`](../Edition/P/Arithmetic/P/PackingDegreeOnUnimodularSectorUnions.lean#L130-L154)). The same proof uses a lower
degree bound from injectivity to conclude degree exactly two.

### How sparsity transfers to pieces and a grid point forces degree two

`packing_sparsity_on_sector_union` proves the seven-input implication `SectorUnionSparsityReduction` ([`P.M60960 30–33`](../Edition/P/Arithmetic/A/AngularSectorPackingFramework.lean#L36-L41)):
its named inputs (`PowerSavingClosure`, `CoordinateChangeTransport`, `RationalSectorDichotomy`, `IrrationalSlopeDichotomy`, `LineFamilyNotInjective`, `DegenerateFormsSparse`, `SparseMissesNatural`)
are hypotheses in `P.M76082`, discharged only at assembly in `P.M06320` below.

1. **The unimodular substitution.** `linearSubstitutionImages a b c d` is the pair $(aX_0+bX_1,\ cX_0+dX_1)$, with evaluation simp lemmas for both components
   ([`P.M76082 9–18`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L14-L23)). For a piece, $(ad-bc)^2=1$ by cases on $ad-bc=1\lor ad-bc=-1$, and the same holds
after casting to any commutative ring (`cast_det_mul_det_eq_one`) ([`P.M76082 61–68`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L66-L73)). The inverse lattice map is
$\Delta(dw_1-bw_2),\Delta(aw_2-cw_1)$ for $\Delta=ad-bc$ ([`P.M76082 70–71`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L75-L76)); the forward matrix sends it back to $w$, and it is injective, by
`linear_combination wᵢ * det_mul_det_eq_one` ([`P.M76082 73–82`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L78-L87)). If the cast of $w$ is in `slopeSector p.α`, the inverse point is in `p.set`
   ([`P.M76082 84–91`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L89-L96)). The forward/inverse linear pairs are inverse algebra maps: both composites are
`AlgHom.id ℚ` by the general linear-composition lemma ([`P.M76082 27–36`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L32-L41),
[`P.M76082 93–110`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L98-L115)), so `subst p` is the resulting `AlgEquiv`
   ([`P.M76082 111–112`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L116-L117)). Its point map is the inverse lattice map on rational and integer casts
   ([`P.M76082 114–123`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L119-L128)), it fixes $0$, it is surjective on lattice points (witness: the forward matrix applied
to the target), and `p.set` is contained in the image of `slopeSector p.α` ([`P.M76082 131–149`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L136-L154)).
Degree is preserved exactly: each direction is `aeval` by a pair of total degree $\le1$, so total degree can only decrease, and the inverse composite gives equality (`subst_total_degree`)
   ([`P.M76082 47–59`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L52-L64), [`P.M76082 125–129`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L130-L134)).
2. **Sparsity on one slope sector.** Monotonicity in the slope is direct: $0<q$ and $q\le\alpha$ ($\le$) give `slopeSector q ⊆ slopeSector α`
   ([`P.M76082 151–155`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L156-L160)). `power_saving_on_rational_subsector` assumes injectivity and nonnegativity of `val g`
on `slopeSector α`, $\neg$`IsCompositeOrQuadraticNorm g`, and $3\le g.\mathrm{totalDegree}$, plus a rational $0<q$ with $(q:\mathbb R)\le\alpha$ ($\le$); it destructures `hR g q hq hd` into four cases
   ([`P.M76082 157–166`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L162-L171)): the power-saving disjunct is used directly; the linear-ray disjunct contradicts
injectivity via `hC` restricted along the slope inclusion; the special-form disjunct is `absurd h hnt`; and the quadratic-normal-form disjunct is contradicted by the
sublattice witness `⟨1, 0, one_pos, fun z hz _ _ => hnn z (hsub hz)⟩` (step $M=1>0$) against its `¬BoundedBelowOnSublattice` component.
For arbitrary $\alpha>0$, `sparse_on_slope_sector` splits on `Irrational α` ([`P.M76082 168–207`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L173-L212)).
In the irrational case it applies `hY` at $\alpha^{-1}$ (positive by `inv_pos.2 hα`, irrational by `hirr.inv`) and resolves the right disjunct with `hnt`, unpacking $\kappa>0$, $c>0$, and a power-saving component `hs` on
`curveNeighborhood 1 α⁻¹ κ c` as used in the union step below ([`P.M76082 173–187`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L178-L192)).
It chooses a rational $q$ with $(\alpha^{-1}+\kappa)^{-1}<(q:\mathbb R)<\alpha$ (both strict, `exists_rat_btwn`) and a rational $A>c$ (`exists_rat_gt`); from
$(q:\mathbb R)>(\alpha^{-1}+\kappa)^{-1}$ and $\alpha^{-1}+\kappa>0$ it gets $1<(q:\mathbb R)(\alpha^{-1}+\kappa)$ (strict) by multiplying through and
`inv_mul_cancel₀`. The closure hypothesis `hL` then unions three power-saving sets: `slopeSector q`, the curve neighborhood, and the strip $\{|z_2|\le A\}$ (the
`((hL g).2.2 A).2` component), and restricts to `slopeSector α` by `.1`. The covering inclusion is case-checked for $z$ with $0\le z_2$ and $z_2\le\alpha z_1$:
if $(z_2:\mathbb R)\le c$ ($\le$) use the strip with $|z_2|\le A$; else if $(z_2:\mathbb R)\le qz_1$ ($\le$) use the slope-$q$ sector; else $c<z_2$ and $qz_1<z_2$ (both strict), and the curve-neighborhood bound
$|z_1-\alpha^{-1}z_2|\le\kappa z_2$ (after `Real.rpow_one`) follows from $\alpha^{-1}z_2\le z_1$ (from $z_2\le\alpha z_1$, $\alpha>0$) and $z_1-(\alpha^{-1}+\kappa)z_2<0$ (from $qz_1<z_2$ and $1<q(\alpha^{-1}+\kappa)$,
by contradiction with `nlinarith`) ([`P.M76082 188–205`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L193-L210)). In the non-irrational case $\alpha$ is the cast of a rational $q$, and the rational
subsector lemma applies with $(q:\mathbb R)\le\alpha$ as `le_rfl` (equality) ([`P.M76082 206–207`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L211-L212)).
3. **Transfer to a piece.** `sparse_on_unimodular_piece` assumes the previous inputs plus `hTransport22`, $\neg$special form, injectivity/nonnegativity on a superset $S$,
$3\le f.\mathrm{totalDegree}$, a piece $p$, and `p.set ⊆ S` ([`P.M76082 209–225`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L214-L230)).
It destructures `hTransport22 (subst p) f (slopeSector p.α) (subst_point_zero p)` keeping only `hEval`, `hThin`, and `hSpan` (the other components are discarded with `-`).
The value identity $\mathrm{val}\ (\mathrm{subst}\ p\ f)\ w =\mathrm{val}\ f\ (\mathrm{inverseLatticeMap}\ p\ w)$ comes from `hEval` and the point-map
formula; injectivity and nonnegativity for the substituted polynomial on the slope sector are transported through `hp` and `inverse_lattice_map_mem_piece`, and
$\neg$special form through `hThin`. The conclusion is assembled by restricting the span-transported slope-sector estimate along `piece_subset_subst_sector_image`, with degree $\ge3$ ($\ge$) rewritten by `subst_total_degree`.
4. **Finite unions.** In `packing_sparsity_on_sector_union` ([`P.M76082 230–253`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L235-L258)),
the packing hypotheses first give $\neg$`IsCompositeOrQuadraticNorm f`: otherwise `hF f (hT f ht)` misses some $n$ on the whole lattice $\mathbb{Z}^2$, while `hP.surjOn` supplies a point of $S$
with value $n$. They also give $0\le\mathrm{val}\ f\ z$ on $S$ from `hP.mapsTo` (`Nat.cast_nonneg`) ([`P.M76082 233–240`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L238-L245)).
An induction on a list $Q$ of pieces proves power saving on $\{z\mid\exists p\in Q,\ z\in p.\mathrm{set}\}$: the nil case restricts a strip estimate,
and the cons case unions the piece estimate (step 3, at `List.mem_cons_self`) with the induction hypothesis (`List.mem_cons_of_mem`). The cover specification then restricts
this to $S$ ([`P.M76082 241–253`](../Edition/P/Arithmetic/U/UnimodularSectorSparsityTransfer.lean#L246-L258)).

The degree conclusion on a union is in `P.M83910`. First, the grid-avoidance lemma: assuming the imported `FiniteCurvesMissPoint` hypothesis `hSelect7`, a grid
$T:\mathbb N\to\mathbb N\to\mathbb Z\times\mathbb Z$, and rational linear forms $r_1,r_2,r_3,r_4$ recovering the grid coordinates $x,y$ exactly, some grid point
$T\,x\,y$ is hit by no section in a finite list $L$ at any rational parameter ([`P.M83910 10–17`](../Edition/P/Arithmetic/P/PackingDegreeOnUnimodularSectorUnions.lean#L15-L22)).
The proof applies `hSelect7` to the finitely many composed pairs $(C r_1l_1+C r_2l_2,\ C r_3l_1+C r_4l_2)$; if $l$ hit $T\,x\,y$ at $r$, evaluating the
compositions and using the recovery identities would hit $(x,y)$, a contradiction ([`P.M83910 18–22`](../Edition/P/Arithmetic/P/PackingDegreeOnUnimodularSectorUnions.lean#L23-L27)).
The sheared grid used later is `inverseShearedLatticePoint p k x y` $= \mathrm{inverseLatticeMap}\ p\ ((x:\mathbb Z)+ky,\ (y:\mathbb Z))$: the sheared natural
pair is in `slopeSector α` when $0<\alpha$ and $1\le(k:\mathbb R)\alpha$ ($\le$), hence the transformed point is in `p.set` ([`P.M83910 24–36`](../Edition/P/Arithmetic/P/PackingDegreeOnUnimodularSectorUnions.lean#L29-L41)),
and its coordinates are recovered by $(a-kc,\ b-kd)$ in the first form and $(c,d)$ in the second (from `e1 - k * e2`) ([`P.M83910 38–49`](../Edition/P/Arithmetic/P/PackingDegreeOnUnimodularSectorUnions.lean#L43-L54)).

5. **The lower bound $2\le\deg f$.** If $f.\mathrm{totalDegree}\le1$ ($\le$) then $\mathrm{val}\ f\ z=c_0+c_1z_1+c_2z_2$ for rationals $c_i$ (only monomials of
$x$-degree $0$ or $1$ and $y$-degree $0$ or $1$ with sum $\le1$ survive) ([`P.M83910 51–63`](../Edition/P/Arithmetic/P/PackingDegreeOnUnimodularSectorUnions.lean#L56-L68)).
Some nonzero integer $u$ is orthogonal to $(c_1,c_2)$: if $c_2=0$ take $(0,1)$, else $(c_{2,\mathrm{num}}c_{1,\mathrm{den}},\ -(c_{1,\mathrm{num}}c_{2,\mathrm{den}}))$, nonzero already in the first coordinate
   ([`P.M83910 65–76`](../Edition/P/Arithmetic/P/PackingDegreeOnUnimodularSectorUnions.lean#L70-L81)). For any integer translation $m$ and $\alpha>0$ there is $W$ with both $W$ and $W+m$
in `slopeSector α` (take $N\ge2|m_2|/\alpha+|m_1|$, $W=(N,|m_2|)$) ([`P.M83910 78–94`](../Edition/P/Arithmetic/P/PackingDegreeOnUnimodularSectorUnions.lean#L83-L99)).
Pushing the forward image of $u$ through that translation and pulling back by `inverseLatticeMap p` gives two points of `p.set ⊆ S` differing by $u$, with equal
$f$-values (their affine difference is $c_1u_1+c_2u_2=0$); injectivity on $S$ then forces $u=0$, contradiction. Hence $2\le f.\mathrm{totalDegree}$ (`two_le_degree_of_packing_on_piece`,
assuming only packing on $S$ and one piece inside $S$) ([`P.M83910 96–120`](../Edition/P/Arithmetic/P/PackingDegreeOnUnimodularSectorUnions.lean#L101-L125)).
6. **Degree $\ge3$ is impossible.** `sector_union_packing_degree` proves `SectorUnionDegreeReduction`, i.e. it assumes `FiniteCurvesMissPoint`, the sparsity
conclusion of step 4, and eventual sections, then a cover and packing ([`P.M83910 125–149`](../Edition/P/Arithmetic/P/PackingDegreeOnUnimodularSectorUnions.lean#L130-L154)).
It picks a piece $p$ from the nonempty cover, gets $2\le\deg f$ from step 5, and argues by contradiction: `¬ deg = 2` with $2\le\deg$ gives $3\le\deg$ by `omega`.
Sparsity plus eventual sections give a finite list $L$ and threshold $n_0$; choosing $k$ with $1\le(k:\mathbb R)p.\alpha$ ($\le$) puts the whole sheared grid in $S$.
Adjoining the constant sections $C((g\,m)_1),C((g\,m)_2)$ for $m<n_0$ (strict $<$, via `Finset.range n₀`), where $g\,m$ is a chosen $S$-point with value $m$ (`hP.surjOn`),
the grid-avoidance lemma yields a grid point hit by no section in the enlarged `Finset` at any parameter ([`P.M83910 125–141`](../Edition/P/Arithmetic/P/PackingDegreeOnUnimodularSectorUnions.lean#L130-L146)).
Its value $n$ (`hP.mapsTo`) leads to a contradiction in both cases: if $n<n_0$ (strict), injectivity identifies $g\,n$ with the grid point, so the adjoined constant
section hits it at $r=0$; if $n_0\le n$ ($\le$), eventual sections hit it at $r=n$, and injectivity identifies the section's point with the grid point
   ([`P.M83910 142–149`](../Edition/P/Arithmetic/P/PackingDegreeOnUnimodularSectorUnions.lean#L147-L154)). With step 5, the total degree is therefore exactly $2$.

Finally `degreeTwoProof` in `P.M06320` assembles these conditional pieces: after introducing both `packingReductions` structures and building the bundled estimates from `BinaryValues2.packingReductions` (`h.*`; the sector reductions `n` enter in the closing term for the two dichotomy arguments)
   ([`P.M06320 9–24`](../Edition/P/Arithmetic/S/SectorDegreeTwoAssembly.lean#L14-L29)), the closing term is `sector_descent_of_inputs cut2 (sector_union_packing_degree h.exists_nat_pair_avoiding_curves
(packing_sparsity_on_sector_union …) (section_coverage_of_counting_bounds …))` ([`P.M06320 25–28`](../Edition/P/Arithmetic/S/SectorDegreeTwoAssembly.lean#L30-L33)).
In order, the sparsity arguments are the power-saving closure, coordinate-change transport, the rational and irrational dichotomies, the first lattice obstruction
(`o`, the `LineFamilyNotInjective` component), few values for special forms, and a missed natural; the eventual-sections argument is `section_coverage_of_counting_bounds` proving `SectorUnionSectionsFromCurveBound` from a curve-value square-root count. The
assembly itself proves `sourceDegreeTwo` from these named inputs; the conditional lemmas above are where the hypotheses are consumed.

## Where rationality of the slope enters

The wedge result follows a separate route ([`P.M10756 16–29`](../Edition/P/Arithmetic/P/PackingDeductionAssembly.lean#L21-L34),
[`P.M50596 73–91`](../Edition/P/Arithmetic/S/SectorPackingReductionFramework.lean#L78-L96)). After obtaining degree at most two, it uses the form

$$
f=c(px+qy)^2+dx+ey+g
$$

with rational coefficients ([`P.M50596 43–57`](../Edition/P/Arithmetic/S/SectorPackingReductionFramework.lean#L48-L62)). Injectivity forces degree
two and $cp\ne0$. Choose signs so $p>0$. If $p+q\alpha<0$ one gets a
collision, and if it vanishes then $\alpha=-p/q$ ([`P.M60291 216–247`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L221-L252)).

When $p+q\alpha>0$, the number of points with $px+qy\le R$ is
$\alpha R^2/(2p(p+q\alpha))+O(R)$. The number with $f\le n$ is exactly
$n+1$ for natural $n$. Controlling the linear remainder and comparing the
leading terms gives

$$
c=\frac{\alpha}{2p(p+q\alpha)},\qquad
\alpha=\frac{2cp^2}{1-2cpq}.
$$

The denominator cannot vanish since $2cp^2\ne0$ ([`P.M60291 248–295`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L253-L300)).

### How the rank-one form is packaged, normalized, and split by the sign of $p+q\alpha$

The framework span ([`P.M50596 43–91`](../Edition/P/Arithmetic/S/SectorPackingReductionFramework.lean#L48-L96)) mostly *defines* the reduction package; it does not prove the normal form.
`PackingDegreeAtMostTwo` is the assertion that a slope-sector packing has $f.\mathrm{totalDegree}\le2$ ([`P.M50596 43`](../Edition/P/Arithmetic/S/SectorPackingReductionFramework.lean#L48)),
and `QuadraticPackingNormalForm` says that under packing and that degree bound there exist $c,p,q,d,e,g\in\mathbb Q$ with $f=Cc\,(Cp\,X_0+Cq\,X_1)^2+Cd\,X_0+Ce\,X_1+Cg$
   ([`P.M50596 47–48`](../Edition/P/Arithmetic/S/SectorPackingReductionFramework.lean#L52-L53)): the quadratic part is a constant times the square of the single linear form
$px+qy$, plus an affine part. The companion inputs are the triangle estimate (`SectorTriangleLatticeEstimate`, requiring $0<\alpha$, $0<p$, and $0<p+q\alpha$, all strict)
   ([`P.M50596 50–53`](../Edition/P/Arithmetic/S/SectorPackingReductionFramework.lean#L55-L58)) and the low-degree conclusion $f.\mathrm{totalDegree}=2\land\neg\mathrm{Irrational}\ \alpha$
   ([`P.M50596 55–59`](../Edition/P/Arithmetic/S/SectorPackingReductionFramework.lean#L60-L64)). They are bundled as fields `conjugate`, `sector_triangle_lattice_estimate`, and
`low_degree_packing_classification` of `PackingReductionLemmas` ([`P.M50596 61–71`](../Edition/P/Arithmetic/S/SectorPackingReductionFramework.lean#L66-L76)), and `PackingReductionLemmas.top` applies the low-degree field as
`n.low_degree_packing_classification o n.conjugate n.sector_triangle_lattice_estimate`, where `o` is the first lattice-obstruction component
   ([`P.M50596 73–91`](../Edition/P/Arithmetic/S/SectorPackingReductionFramework.lean#L78-L96)). So in `P.M50596` the normal form is a *field to be supplied*, not a proved theorem.

That field is supplied in `P.M10756`: `packingReductions` fills `conjugate` with the imported theorem `quadratic_packing_normal_form`, `sector_triangle_lattice_estimate`
with `sector_triangle_lattice_estimate`, and `low_degree_packing_classification` with `low_degree_packing_classification` ([`P.M10756 16–26`](../Edition/P/Arithmetic/P/PackingDeductionAssembly.lean#L21-L31),
in particular [`P.M10756 23–25`](../Edition/P/Arithmetic/P/PackingDeductionAssembly.lean#L28-L30)). `packingProof` is then `packingReductions.top` applied to the binary-values bundle and the two inputs `J,K`
   ([`P.M10756 28–29`](../Edition/P/Arithmetic/P/PackingDeductionAssembly.lean#L33-L34)). The normal-form theorem itself is proved outside the three modules traced here; `P.M60291` consumes it as the hypothesis `hconj`.

Inside `low_degree_packing_classification` ([`P.M60291 216–247`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L221-L252)), the hypotheses are introduced in reduction order
(`hcol` = `LineFamilyNotInjective`, `hconj`, `hTriangle`), then the packing structure on $f,\alpha$ and $hRelation : f.\mathrm{totalDegree}\le2$. From `PacksSlopeSector` (which is $0<\alpha$ plus bijectivity)
   ([`P.M50596 17–18`](../Edition/P/Arithmetic/S/SectorPackingReductionFramework.lean#L22-L23)) the proof gets $h\alpha:0<\alpha$ and $hinj$, injectivity of `val f` on the sector. The key first-degree exclusion is
$hx : \neg\, f.\mathrm{degreeOf}\ 0\le1$, proved by feeding `line_family_of_degree_first_le_one hα h` and `hinj` to `hcol` ([`P.M60291 220`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L225)).
This private helper says degree in $X_0$ at most $1$ ($\le$) gives a linear ray family on the slope sector, witnessed by the identity automorphism at $c_0=0$ with ray thresholds $t_0>c/\alpha$
   ([`P.M60291 22–36`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L27-L41)). In its ray part, for a rational threshold parameter $c>0$ (strict) it chooses a rational $t_0$ with $(c:\mathbb R)/\alpha<t_0$ (`exists_rat_gt`), and $t>t_0$ (strict) then gives $c\le\alpha t$ (`nlinarith` after `div_lt_iff₀ hα`), with $0\le c$ from `hc.le`. Degree exactly two is then a squeeze, not injectivity alone:
`le_antisymm hRelation` (the $\le$ from the degree hypothesis) against $2\le f.\mathrm{totalDegree}$ from $hx$ and $\mathrm{degreeOf}\ 0\le\mathrm{totalDegree}$ (`degreeOf_le_totalDegree`, then `omega`
in context) ([`P.M60291 221`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L226)).

Now obtain $\langle c,p,q,d,e,g,hf\rangle$ from `hconj f α hStructure hRelation` ([`P.M60291 222`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L227)).
The proof that $c\ne0\land p\ne0$ is by contradiction on each factor ([`P.M60291 223–234`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L228-L239)): if $c=0$, rewriting by `hf` and `simp` gives
$f=C0\cdot X_1^2+Cd\,X_0+Ce\,X_1+Cg$; if $p=0$, the same rewrite gives $f=C(cq^2)\cdot X_1^2+Cd\,X_0+Ce\,X_1+Cg$ (by `ring` after the simp normal forms). Both shapes have $\mathrm{degreeOf}\ 0\le1$ by the private lemma
`degree_first_le_one_of_square_second` (a square in $X_1$ only, plus affine terms; proved by peeling `degreeOf_add_le`/`max_le`: the $X_1^2$ summand has `degreeOf 0` equal to $0$ by `degreeOf_X_pow_of_ne` + `omega`, the $X_0$ summand is at most $1$ by `simp`, the $X_1$ summand by `degreeOf_X_of_ne` + `omega`, and the constant summand by `degreeOf_C` + `omega`)
   ([`P.M60291 10–20`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L15-L25)), contradicting $hx$ in each case. Thus $cp\ne0$ in the sense $c\ne0$ and $p\ne0$ separately (both in $\mathbb Q$).

Sign normalization replaces $(p,q)$ by $(-p,-q)$ when $p<0$: `hcp.2.lt_or_gt` (trichotomy for $p\ne0$ in $\mathbb Q$) gives $0<-p$ by `linarith`, and the form is unchanged because $px+qy$ is negated before squaring
(`simp only [map_neg]; ring`); the positive case is kept verbatim. This yields a rational $p$ with $0<p$, cast to $(0:\mathbb R)<p$ by `exact_mod_cast`
   ([`P.M60291 235–240`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L240-L245)).

The proof then splits on `lt_trichotomy ((p : ℝ) + q * α) 0`, where $q$ is cast from $\mathbb Q$ ([`P.M60291 241–247`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L246-L252)):

* **Negative case $p+q\alpha<0$ (strict).** The private lemma `line_family_of_sign_change` assumes $0<\alpha$, $0<p$ in $\mathbb Q$, and $(p:\mathbb R)+q\alpha<0$ (strict), and produces a linear ray family for the
rank-one form on `slopeSector α` ([`P.M60291 38–73`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L43-L78)). Explicitly, with $h_1:Cp^{-1}\cdot Cp=1$ from $p\ne0$, `A` sends
$(X_0,X_1)\mapsto(-qX_0+X_1,\ pX_0)$ and `B` is its inverse ($(X_0,X_1)\mapsto(p^{-1}X_1,\ X_0+(qp^{-1})X_1)$), both composites being the identity by `linear_combination` with $h_1$ (checked coordinatewise by `algHom_ext` and `fin_cases`, using $X_0h_1$, $Cq\,X_0h_1$, `ring`, and $X_1h_1$ in the four cases); $\sigma$ is `AlgEquiv.ofAlgHom A B …`
   ([`P.M60291 42–58`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L47-L63)). Since $p\sigma(X_0)+q\sigma(X_1)=pX_1$, the `ring` computation gives
$\sigma f=C(cp^2)X_1^2+C(ep-dq)X_0+Cd\,X_1+Cg$, whose $\mathrm{degreeOf}\ 0\le1$ is the same square-in-$X_1$ lemma ([`P.M60291 59–64`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L64-L69)).
For the ray condition, at threshold $t_0=0$ every $t>0$ (strict) maps to $(-qt+c',\ pt)$ for the given $c'>0$ (strict): membership in the slope sector needs
$0\le pt$ (`positivity`) and $pt\le\alpha(-qt+c')$, the latter by `nlinarith` from $t\cdot(-(p+q\alpha))>0$ (`mul_pos ht' (neg_pos.2 hq)`) and $\alpha c'>0$
   ([`P.M60291 65–73`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L70-L78)). The classification branch then rewrites $f$ by `hf` and closes the goal by
`(hcol _ _ (line_family_of_sign_change … hα hp hneg) hinj).elim` ([`P.M60291 242–243`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L247-L248)).
So the source does not exhibit two colliding domain points in this branch: it exhibits $\sigma$ reducing the form to a square in $X_1$ with a ray family in the
sector, which the imported `hcol` rules out against packing injectivity `hinj`.
* **Zero case $p+q\alpha=0$ (equality).** First $(q:\mathbb R)\ne0$: otherwise the sum is $p>0$ (`zero_mul`, `add_zero`, then `linarith` against $hp'$), contradicting
equality to $0$. The goal $\neg\mathrm{Irrational}\ \alpha$ is proved by introducing $h:\mathrm{Irrational}\ \alpha$ and applying it to the membership witness
$\langle -p/q,\ \mathrm{push\_cast};\ \mathrm{field\_simp};\ \mathrm{linarith}\rangle$, i.e. the rational $-p/q$ casts to $\alpha$ (equality), using $(q:\mathbb R)\ne0$ for
`field_simp` and $p+q\alpha=0$ for the final `linarith`. Hence $\alpha=-p/q$ with $p,q$ rational, so $\alpha$ is rational ([`P.M60291 244–247`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L249-L252)).

The third reduction input `hTriangle` is not used in either branch above.
It enters only in the positive branch, as $\langle M,hM\rangle$ from
`hTriangle α p q hα hp' hpos`, alongside the affine remainder bound, for the
counting comparison in the next subsection
([`P.M60291 254–255`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L259-L260)).

Only the positive case $0<p+q\alpha$ (strict) remains, and it is the counting argument traced in the next subsection; it is not reproved here.

### Why the two counts force the same constant

Put $\ell(x,y)=px+qy$ and let $v$ be the real value of $f$ at an
integer point of the wedge. The comparison lemma determines $c$
from two counts and a bound on the error ([`P.M60291 90–94`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L95-L99)).

1. **The packing count.** Bijectivity onto $\mathbb{N}$ gives, for
   every natural $n$, exactly $n+1$ wedge points with $v\le n$.
   Their values are precisely $0,\ldots,n$ ([`P.M60291 164–185`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L169-L190)).
2. **The linear error.** The affine part satisfies
   $|v-c\ell^2|\le K(\ell+1)$ with $\ell\ge0$ on the wedge.
   Indeed, with $\kappa=\min(p,p+q\alpha)>0$, one has
   $\kappa x\le px+qy$ in both sign cases for $q$, using
   $0\le y\le\alpha x$. Hence
   $|dx+ey+g|\le(|d|+|e|\alpha)x+|g|$ is at most a constant
   multiple of $\ell+1$ ([`P.M60291 187–214`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L192-L219)).
3. **The triangle count.** The imported hypothesis `hTriangle`
   supplies $M$ with
   $|\#\{\ell\le R\}-AR^2|\le MR$ for $R\ge1$, where
   $A=\alpha/(2p(p+q\alpha))$ ([`P.M60291 255–280`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L260-L285)). The inequalities
   $\alpha>0$, $p>0$ and $p+q\alpha>0$ give $A>0$. Geometrically
   $A$ is the area for $R=1$. The triangle $\{0\le y\le\alpha x,\ px+qy\le R\}$
   has vertices $(0,0)$, $(R/p,0)$ and
   $(R/(p+q\alpha),\alpha R/(p+q\alpha))$, hence area
   $\frac12\cdot\frac{R}{p}\cdot\frac{\alpha R}{p+q\alpha}=AR^2$.

Set $K_0=\max(K,0)$ and $B=2K_0+1$ ([`P.M60291 96–102`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L101-L107)).
For $R\ge1$, every point with $\ell\le R$ satisfies
$v\le\lfloor\max(c,0)R^2+BR\rfloor$ since $v$ is an integer.
The triangle count is therefore at most the packing count at this
cutoff. Comparing the quadratic coefficients gives $A\le\max(c,0)$,
hence $c>0$ because $A>0$ ([`P.M60291 103–131`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L108-L136)).

For $R\ge1$ large enough that $K_0\le cR$ and $B\le cR$, the cutoff
$cR^2-BR$ is nonnegative. A point with $\ell>R$ would satisfy
$v\ge c\ell^2-K_0(\ell+1)>cR^2-BR$. Thus every point with
$v\le\lfloor cR^2-BR\rfloor$ has $\ell\le R$. Comparing the counts in
this direction gives $c\le A$ ([`P.M60291 132–162`](../Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L137-L167)). In both directions
a positive difference between the leading coefficients would make a
positive multiple of $R^2$ at most a linear function of $R$ for all
large $R$. This proves $c=A$.

## Reading the source

Module-qualified references are inclusive lines in the Alpöge–Anonymous–Claude archive
`project-07`. Among the linked reading-edition files, only `Statements.PolynomialValues`
has no opening `/- Reading edition … -/` header (its archive and reading-edition lines
coincide); every other linked module carries an opening header that shifts reading-edition
lines downward, and `P.M60960` is the only linked module with wrapped source lines (6
archive lines split across multiple reading-edition lines, e.g. archive lines 15–28 map
to reading-edition lines 20–34). Use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-07 P.M60291
python3 scripts/inventory.py --read . project-07 P.M60291 | cat -n | sed -n '216,295p'
```

For another distinct-output count see [Erdős–Szemerédi](ErdosSzemeredi.md).
The [four-term bound](FourTermEquation.md) uses polynomial evaluations in a
height estimate over a number field. This guide traces source text without a
Lean rebuild or an independent check of the imported results.
