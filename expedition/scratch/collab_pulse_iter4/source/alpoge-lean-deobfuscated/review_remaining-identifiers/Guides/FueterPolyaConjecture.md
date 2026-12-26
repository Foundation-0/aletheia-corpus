# Fueter–Pólya over three domains

The public statement combines five assertions. Changing the domain changes the problem.

| Domain | Coefficients | Assertion |
| --- | --- | --- |
| $\mathbb N^2$ | Real | Any polynomial giving a bijection onto $\mathbb N$ is one of two specified quadratics |
| $\mathbb Z^2$ | Rational | No polynomial has image exactly $\mathbb N$ |
| $\mathbb Z^2$ | Rational | No polynomial is a bijection onto $\mathbb Z$ |
| $\mathbb Q^2$ | Rational | No polynomial is a bijection onto $\mathbb Q$ |
| $\mathbb Q^2$ | Rational | For every odd $n$ above a specified bound, $x^n+3y^n$ is injective |

Here $\mathbb N$ includes zero. The second assertion concerns **equality of ranges** inside $\mathbb Q$.
For example $f(x,y)=x$ hits every natural number on $\mathbb Z^2$ and also hits $-1$.
The third assertion requires the map to take only integer values, to be injective and to hit every integer.

This guide reads two projects of the Alpöge–Anonymous–Claude archive.
A reference such as `07/P.M03983 6–12` means lines 6–12 in the named module of `project-07`.
The public statement files in the two projects have identical SHA-256 hashes.
See `07/Statements.FueterPolyaConjecture 15–40` for the predicates and `05/Statements.FueterPolyaConjecture 257–280` for the quantifiers and conjunctions.

* The [integer entry point](../EntryPoints/project-07/FueterPolyaConjectureA.lean#L27-L49) supplies `IntegerStatement` from `07/Statements.FueterPolyaConjectureProvedA 13–22`.
* The [rational entry point](../EntryPoints/project-05/FueterPolyaConjectureB.lean#L287-L302) supplies `RationalCase`. Its final theorem takes `IntegerStatement` **as an argument** (`05/Statements.FueterPolyaConjectureProvedB 184–202`).

This is a source walkthrough. It does not independently check the imported estimates or compile the two projects together.

## The counting argument behind the integer results

`07/P.M03983 6–12` projects four results from one proof in `07/P.M88718 400–421`.
The extra result bounds the number of distinct values of a rational polynomial whose range on the integer lattice is bounded below.
For each such $f$ there exists $C$ such that every finite subset of its values in $[-N,N]$, for real $N\ge2$, has size at most

$$
C\,N/\sqrt{\log N}.
$$

This is `07/P.M88718 19–22`. It counts **values**. Multiple lattice points representing the same rational contribute only once.
If the image were exactly $\mathbb N$, it would be bounded below by zero.
Taking the $N+1$ distinct values $0,\ldots,N$ for sufficiently large integral $N$ contradicts the estimate (`07/P.M32211 8–17` and `07/P.M41385 29–47`).

Two inputs to the joint proof are supplied in `07/P.M05948 8–10`.
Their types in `07/P.M88718 30–37` explain why exceptional curves appear.

* For two rational polynomials $g_1,g_2$ and each $\varepsilon>0$, the absolute Jacobian determinant on the integer lattice is bounded by $C(1+|x|+|y|)^\varepsilon |g_1g_2|$ away from the zero set of a nonzero polynomial $H$.
* For a fixed nonzero $H$, the number of integer points of size $1+|x|+|y|\le Y$ on $H=0$ **through which no nonconstant rational polynomial parametrization passes** is bounded by $C_\varepsilon Y^\varepsilon$. The constant may depend on $H$.

One major case of the classification gives a bound $C N^{1-\delta}$, $\delta>0$, on lattice points with $|f|\le N$ off an exceptional curve.
The other cases in `07/P.M88718 39–57` include changes of variables making one degree at most one, univariate compositions of degree at least two, and translated and scaled forms $u^2-\Delta v^2$ for nonsquare $\Delta$.
The classification applies on the quadrant for degree at least three and on the whole lattice without that restriction (`07/P.M88718 262–268`).
`07/P.M45988 164–175` combines the cases for the bounded-below estimate.

## A finite family cannot cover the quadrant

The case with an exceptional curve also supplies an argument against bijectivity.
On the curve, `07/P.M88718 277–280` produces a finite list of pairs of rational polynomials $(p,q)$ with $f(p(t),q(t))=t$.
Values represented on the curve at a point missed by every such pair at that value contribute at most $C'\sqrt N$ distinct values of absolute size at most $N$.

For the bounded-below case this estimate already controls the entire contribution of the curve.
If even one pair gave integral coordinates at some rational $r$, then clearing denominators would keep both coordinates integral along an arithmetic progression of parameters tending to $-\infty$.
Since $f(p(t),q(t))=t$, this would violate the lower bound (`07/P.M45988 58–87` and `07/P.M45988 89–159`).

Assume every natural number is attained in the chosen domain, either the quadrant or the whole lattice.
`07/P.M22772 14–23` bounds the number of integers from zero through $N$ with no valid representative on the list by

$$
C N^{1-\delta}+C'\sqrt N.
$$

There is a subtle step between this sublinear count and coverage of **every sufficiently large** integer.
Clearing the polynomial denominators gives a common period for the integrality conditions.
Signs determining membership in the quadrant eventually stabilize (`07/P.M06544 106–123`).
An uncovered sufficiently large integer would therefore give an entire uncovered arithmetic progression, contradicting the count (`07/P.M22772 79–122`).

Under injectivity each of these representatives is the unique preimage.
Add constant pairs for the finitely many remaining values.
The resulting finite list still misses a point of $\mathbb N^2$ by `07/P.M62816 20–30`.

1. Choose a natural $x$ different from all $p(0)$.
2. Each $p(t)-x$ is a nonzero polynomial, so only finitely many rational $t$ can give that $x$.
3. Choose a natural $y$ outside the finite set of corresponding $q(t)$.

For a pairing on $\mathbb N^2$, `07/P.M85500 24–63` applies this argument in the degree-at-least-three case with an exceptional curve.
The remaining cases contradict injectivity, coverage or nonnegativity. Hence the degree is at most two.
For a hypothetical pairing on $\mathbb Z^2$, `07/P.M29229 22–67` uses the argument for **both $f$ and $-f$**, treating the positive and negative tails, then adds the preimages of the finite middle interval.
An upper bound for values of a bounded-below polynomial alone could not exclude an image equal to $\mathbb Z$.

### How the sublinear count rules out even one late gap

<!-- passage-translation:start -->
For project 07, let $L$ be a finite set of polynomial sections
$\ell=(p,q)$ satisfying $f(p(X),q(X))=X$. Let $S$ be the first quadrant
or the whole rational plane. Call a natural number **covered** if a section
evaluated there gives an integer point of $S$ mapping to that number.

#### Why a missed value repeats

[The predicate and its reformulation](../Edition/P/Arithmetic/E/EventualPeriodicityOfSectionValues.lean#L92-L110)
(`P.M06544:86–104`, `w886152` and `w497408`) reduce coverage of $n$ to
two tests for some $\ell\in L$. Both coordinates must be integral and
the pair must lie in $S$. The equation for $f$ then follows by evaluating
the section identity at $n$.

- **Integrality has a period from the start.** For each coordinate
  polynomial, multiply the positive denominators of its coefficients
  from degree zero through its natural degree. Take $D$ to be the product
  of these products over both coordinates of every section. Then $D>0$.
  Since each coefficient denominator divides $D$, the difference
  $p(n+D)-p(n)$ is integral, and likewise for $q$ (lines 38–56 and 109–114).
- **Signs stabilize eventually.** In the whole plane there is no sign
  test. In the first quadrant each coordinate polynomial is eventually
  nonnegative or eventually negative. Finiteness lets us choose one
  threshold $n_1$ for all of them (lines 58–84 and 115–124).

[The periodicity proof](../Edition/P/Arithmetic/E/EventualPeriodicityOfSectionValues.lean#L112-L140)
(`w573707`, lines 106–134) combines these facts and inducts on $j$.
For every $n\ge n_1$ and $j\ge0$, coverage of $n$ is equivalent to
coverage of $n+jD$.

#### Counting the missed values

Let $M(N)$ count the uncovered integers from $0$ through $N$, inclusive.
Surjectivity supplies a preimage $z_n$ of each missed $n$. Different
values give different points. [The counting lemma](../Edition/P/Arithmetic/S/SublinearCountOfMissedSectionValues.lean#L19-L58)
(`P.M22772:14–53`, `w171817`) splits them in two.

- When $H(z_n)\ne0$, count **points** using the sparsity hypothesis.
- When $H(z_n)=0$, count the **values** $n$ as rationals. No section
  can produce $z_n$ at $n$, since that would witness coverage. This is
  precisely the exclusion required by the square-root estimate.

Adding the two bounds gives $M(N)\le C N^{1-\delta}+C'\sqrt N$ for
$N\ge1$. [The limit argument](../Edition/P/Arithmetic/S/SublinearCountOfMissedSectionValues.lean#L60-L79)
(`w357192`, lines 55–74) divides by $N$. For $\delta>0$, both
$|C|N^{-\delta}$ and $|C'|N^{-1/2}$ tend to zero. Given any $P>0$, the
bound is therefore strictly below $N/P$ for $N\ge1$ sufficiently large.

#### The contradiction at a specific endpoint

[The last theorem](../Edition/P/Arithmetic/S/SublinearCountOfMissedSectionValues.lean#L84-L127)
(`w502141`, lines 79–122) assumes some missed $m\ge n_1+1$ and sets
$P=m+D$. Let $x_0$ be the threshold for this particular $P$, take
$k=\lceil x_0\rceil_+$ (the natural ceiling) and put $N=m+kD$.
Since $D\ge1$, we have $N\ge k\ge x_0$. The $k+1$ distinct numbers
$m,m+D,\ldots,m+kD$ are all missed, **including $N$ itself**.
But then

$$
k+1\le M(N)<\frac{N}{m+D}=\frac{m+kD}{m+D}\le k+1.
$$

The last inequality is just $m+kD\le(k+1)(m+D)$. This contradiction
gives eventual coverage. The argument has used surjectivity and the two
counting hypotheses. Injectivity is needed only in the subsequent step
that identifies a representative with the unique preimage.
<!-- passage-translation:end -->

### The two assemblies, case by case (`07/P.M85500`, `07/P.M29229`)

The sentences above on `07/P.M85500 24–63` and `07/P.M29229 22–67` each stand for a four-way case split.
This subsection opens both modules.
Neither one proves an estimate.
Each theorem is an implication whose hypotheses are named `Prop`s from `07/P.M88718`.
The structure `w836271` has a field for each ([the two fields](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L400-L401), `07/P.M88718 394–395`), and its instance fills those fields with the two theorems ([the instance](../Edition/P/Arithmetic/S/ShafarevichPairingReduction.lean#L113-L114), `07/P.M00790 107–108`).
The joint proof applies the fields to those hypotheses in its last four lines ([the final `exact`](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L424-L427), `07/P.M88718 418–421`).
Write $f(z)$ for `val f z`, the rational value of $f$ at an integer point $z$ ([definition](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L21), `07/P.M88718 15`).

**The four outcomes.** Both proofs start from a classification with the same four outcomes for a set $S$ of rational points.

1. `HasPowerSavingCount f S` (`w731249`, [definition](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L45-L47), `07/P.M88718 39–41`): there are $H\ne0$, $\delta>0$ and $C$ such that, for every real $N\ge1$, at most $CN^{1-\delta}$ integer points $z$ of $S$ have $H(z)\ne0$ and $|f(z)|\le N$.
2. `HasLinearRayFamily f S` (`w850933`, [definition](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L54-L55), `07/P.M88718 48–49`): there are a polynomial automorphism $\sigma$, whose point map fixes the origin, and a rational $c_0$ such that $\sigma f$ has degree at most one in $X$ and, for every $c>c_0$, the point map sends $(t,c)$ into $S$ once $t$ is large.
3. `IsCompositeOrQuadraticNorm f` (`v820467`, [definition](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L57-L58), `07/P.M88718 51–52`): $f=P(Q)$ with $\deg P\ge2$, or $f=c\,(u^2-\Delta v^2)+e$ with polynomials $u,v$ and a nonsquare integer $\Delta$.
4. `HasQuadraticNormalForm f` (`w089941`, [definition](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L60-L61), `07/P.M88718 54–55`) together with the failure of `BoundedBelowOnSublattice f S` (`w098372`, [definition](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L49-L50), `07/P.M88718 43–44`): such a $\sigma$ gives $\sigma f=cY^2+bY+g(X)$, and for no integer $M>0$ is $f$ bounded below on the integer points of $S$ with both coordinates divisible by $M$.

Outcomes 2 to 4 together are `SectorExceptionalCase f S` (`w733592`, [definition](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L63), `07/P.M88718 57`).
`Quantitative2` (`v690086`, [statement](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L268), `07/P.M88718 262`) asserts the four-way alternative for the first quadrant when $\deg f\ge3$.
`WholePlaneDichotomy` (`w112121`, [statement](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L272), `07/P.M88718 266`) asserts it for the whole plane with no degree condition.

**What is used against each outcome.**

- `PolynomialSectionCover` (`v984753`, [statement](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L323-L326), `07/P.M88718 317–320`), for $S$ the quadrant or the plane. If outcome 1 holds and every natural number is a value of $f$ at an integer point of $S$, there are a finite list $L$ of pairs $\ell=(p,q)$ of rational polynomials and a threshold $n_0$ such that, for every natural $n\ge n_0$, some $\ell\in L$ has $\ell(n)=(p(n),q(n))$ an integer point of $S$ with $f(\ell(n))=n$. This is the eventual coverage reached at the end of the subsection above.
- `FiniteCurvesMissPoint` (`w576023`, [statement](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L330-L331), `07/P.M88718 324–325`): for every finite list $L$ there are naturals $x,y$ with $\ell(r)\ne(x,y)$ for all $\ell\in L$ and all rational $r$.
- `LineFamilyNotInjective` (`w869498`, [statement](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L290-L291), `07/P.M88718 284–285`): under outcome 2, $f$ is not injective on the integer points of $S$.
- `QuadraticFormNotInjective` (`w896656`, [statement](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L295), `07/P.M88718 289`): a polynomial with the quadratic normal form is not injective on $\mathbb Z^2$.
- `DegenerateFormsSparse` (`w665932`, [statement](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L313), `07/P.M88718 307`) and `SparseMissesNatural` (`w896614`, [statement](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L317), `07/P.M88718 311`): under outcome 3 the values of $f$ obey the bound $CN/\sqrt{\log N}$ of `sourceLandauFew` (`w856689`, [definition](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L25-L26), `07/P.M88718 19–20`), and a polynomial whose values obey that bound misses some natural number.

**Degree at most two for a pairing of $\mathbb N^2$.** `total_degree_le_two_of_bijection` (`w835326`, [statement and proof](../Edition/P/Arithmetic/D/DegreeBoundForBijectivePolynomials.lean#L30-L69), `07/P.M85500 24–63`) proves `PairingDegreeAssembly` (`w725853`, [statement](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L340), `07/P.M88718 334`).
From `Quantitative2` and the hypotheses above other than `QuadraticFormNotInjective`, every `IsNatPairingPoly f` (`v436139`, [definition](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L336), `07/P.M88718 330`) has total degree at most two.
Such an $f$ comes with a bijection $e:\mathbb N^2\to\mathbb N$ and $f(x,y)=e(x,y)$ for all naturals $x,y$.
Line 25 names the hypotheses `hQuantitative`, `hDecompose`, `hExistsPair`, `hScaleAux30`, `hScaleCond` and `hFewOpt`, in the order of the `Prop`.
Two small lemmas pass between integer points of the quadrant and pairs of naturals (`w717254` and `w104133`, [the two lemmas](../Edition/P/Arithmetic/D/DegreeBoundForBijectivePolynomials.lean#L16-L25), `07/P.M85500 10–19`).
The proof assumes $\deg f\ge3$ and prepares two facts: $f$ is injective on the integer points of the quadrant (`hinj`, lines 28–35), and $f(e^{-1}(n))=n$ for every natural $n$ (`hsurj`, lines 36–39).
Line 40 splits `Quantitative2` into the four outcomes.

- **Outcome 1** (lines 41–56). The cover hypothesis gives $L$ and $n_0$. Lines 44–45 enlarge $L$ by the constant pairs with value $e^{-1}(n)$ for $n<n_0$, and the miss hypothesis gives a natural point $(x,y)$ off the enlarged list. Put $n=e(x,y)$. If $n<n_0$, the constant pair for $n$ takes the value $(x,y)$ (lines 47–49). If $n\ge n_0$, some $\ell\in L$ has $\ell(n)=z$ in the quadrant with $f(z)=n$; then $z$ is a pair of naturals with the same image under $e$, so $z=(x,y)$ (lines 50–56). Either way the list reaches $(x,y)$, which it was chosen to miss.
- **Outcome 2** (line 57) contradicts `hinj`.
- **Outcome 3** (lines 58–59) makes $f$ miss some natural $n$, against `hsurj`.
- **Outcome 4** (lines 60–63). The proof discards the normal form and refutes the other half: with $M=1$ and bound $0$, $f$ is bounded below on the quadrant, because its values there are the natural numbers $e(x,y)$.

**No pairing of $\mathbb Z^2$ with $\mathbb Z$.** `assemble_bijection_obstructions` (`w945186`, [statement and proof](../Edition/P/Arithmetic/B/BinaryValueBijectionReduction.lean#L27-L72), `07/P.M29229 22–67`) proves `IntegerBijectionAssembly` (`w223471`, [statement](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L333-L334), `07/P.M88718 327–328`).
From `WholePlaneDichotomy` and all six hypotheses above, it derives `NoIntPairing2` (`w508086`, [statement](../Edition/P/Arithmetic/P/PolynomialValueSetsOnIntegerLattice.lean#L34), `07/P.M88718 28`): no $f$ maps $\mathbb Z^2$ bijectively onto the integers.
Line 23 names the hypotheses `hW`, `hCAux`, `hConeValue`, `hData`, `hQCAux`, `hTLe` and `hStep`.
Lines 24–28 unpack the bijection into injectivity (`hInj`) and a preimage for every integer (`hpre`).
Line 29 splits `WholePlaneDichotomy`; there is no degree assumption to make first.

- **Outcome 1** (lines 30–62). The cover hypothesis is used twice. For $f$ it gives $L$ and $n_0$ (lines 30–32). For $-f$ it gives $L'$ and $n_1$ (lines 33–35). That needs outcome 1 for $-f$, which `power_saving_neg` (`w796962`, [lemma](../Edition/P/Arithmetic/B/BinaryValueBijectionReduction.lean#L18-L22), `07/P.M29229 13–17`) obtains with the same $H$, $\delta$ and $C$ from $(-f)(z)=-f(z)$ (`val_neg2`, `v286949`, [lemma](../Edition/P/Arithmetic/B/BinaryValueBijectionReduction.lean#L15-L16), `07/P.M29229 10–11`). Line 36 fixes a preimage $\mathrm{pt}(m)$ of every integer $m$, and lines 37–38 apply the miss hypothesis to $L\cup L'$ together with the constant pairs with value $\mathrm{pt}(m)$ for $-n_1<m<n_0$. Let $(x,y)$ be the missed natural point and $m=f(x,y)$, an integer by line 39. If $m\ge n_0$, a pair in $L$ evaluated at $m$ gives a point $z$ with $f(z)=m$, so $z=(x,y)$ by `hInj` (lines 40–47). If $m\le-n_1$, a pair in $L'$ evaluated at $-m$ gives $z$ with $-f(z)=-m$, and again $z=(x,y)$ (lines 48–58). Otherwise $\mathrm{pt}(m)=(x,y)$, and the constant pair for $m$ takes that value (lines 59–62).
- **Outcome 2** (line 63) contradicts `hInj`, with $S$ the whole plane.
- **Outcome 3** (lines 64–66) makes $f$ miss some natural $n$, which `hpre` rules out.
- **Outcome 4** (line 67) contradicts `hInj` through `QuadraticFormNotInjective`. Here the proof keeps the normal form and discards the unboundedness.

In both proofs the reading name `hL` appears with two meanings: the case split gives it to outcome 2, and inside outcome 1 it names the covering statement.

The two proofs treat outcome 4 in opposite ways.
On $\mathbb N^2$ the values are nonnegative, so the unboundedness half fails and the normal form is never examined.
On $\mathbb Z^2$ nothing bounds $f$ below, so the normal form itself has to contradict injectivity. That is why `QuadraticFormNotInjective` is a hypothesis of the second assembly only.
Outcome 1 shows the same contrast: a pairing of $\mathbb N^2$ needs one tail and a finite initial segment, while a pairing of $\mathbb Z^2$ needs two tails and the finite interval between them.

## Finding the two quadratics

The input on the quadrant may have real coefficients. `07/P.M35860 35–60` chooses a $\mathbb Q$-linear map $\mathbb R\to\mathbb Q$ sending $1$ to $1$ and applies it coefficientwise.
It preserves the values at natural pairs because those values are natural. The projected polynomial, mapped back to $\mathbb R$, agrees with the original on a product of infinite sets, hence is identical to it.

For the rational polynomial of degree at most two write the homogeneous quadratic part of $2f$ as $ax^2+2bxy+cy^2$.
Second differences of the integer values show $a,b,c$ are integers. The proof obtains $a,c\ge1$ and excludes nonsquare $b^2-ac$ by completing the square and using the sparse value estimate for norm forms (`07/P.M97034 45–132`).
For a square discriminant it rules out $b\le0$ and $b\ge2$. The latter case uses a count along diagonals under the lower bound
$2f(x,y)\ge(x+y)^2+2xy-K(x+y)-K$ (`07/P.M68396 16–118`).
Then $b=1$ forces $a=c=1$ (`07/P.M97034 133–173`).

It remains to solve $2f=(x+y)^2+dx+ey+g$.
Equal $d,e$ identify $(1,0)$ and $(0,1)$. Swap variables if necessary to arrange $d>e$ (`07/P.M68029 110–133`).
Writing $s=x+y$, evaluations at $(0,0),(0,1),(1,0)$ give integers $G,c_0,H$ with $H\ge1$ such that

$$
f(x,y)=G+\frac{s(s-1)}2+c_0s+Hx.
$$

If $H\ge2$ or $c_0\le0$, put $t=|c_0|$ and $m=(H-1)t-c_0\ge0$.
Then $(t,m)$ and $(0,t+m+1)$ have equal values. Injectivity forces $H=1$ and $c_0\ge1$.
Surjectivity at $G+1$ forces $c_0\le1$, and surjectivity at $0$ forces $G=0$.
See `07/P.M68029 19–100`.
Thus the two possibilities are $s(s+1)/2+x$ and $s(s+1)/2+y$.
For $s=2$ the first gives $3,4,5$ as $x$ runs from zero to two. The second reverses that order.

### How second differences force the homogeneous part, then the collision forces the linear part

The real-to-rational step is a theorem proved in `07/P.M35860`, not a hypothesis:
from a $\mathbb Q$-linear $\varphi:\mathbb R\to\mathbb Q$ with $\varphi(1)=1$
(`Module.Projective.exists_dual_eq_one`), the coefficientwise projection
$\operatorname{proj}\varphi f$ takes the same natural values as $f$ on $\mathbb N^2$
because $\varphi$ fixes naturals, and agreement on a product of infinite sets
identifies $f$ with the image of its projection
([The projection step](../Edition/P/Arithmetic/R/RealToRationalPolynomialProjection.lean#L41-L66),
`07/P.M35860 35–60`).
What that module then consumes — the degree bound, the rational shape, and the
coefficient values — are the named inputs `hD`, `hF`, `hL` of its final theorem.

Write a rational quadratic of total degree at most two as
$f=Ax^2+Bxy+C'y^2+Dx+Ey+G$ with $A,B,C',D,E,G\in\mathbb Q$, realized by a bijection
$e:\mathbb N\times\mathbb N\simeq\mathbb N$ with $f(x,y)=e(x,y)$ on naturals
([The expansion and its values](../Edition/P/Arithmetic/Q/QuadraticCaseNormalization.lean#L17-L35),
`07/P.M97034 12–30`, theorem `quadratic_case_reduction`).
Second differences at lattice points read off integers immediately:
$2A=e(2,0)-2e(1,0)+e(0,0)$,
$B=e(1,1)-e(1,0)-e(0,1)+e(0,0)$, and
$2C'=e(0,2)-2e(0,1)+e(0,0)$, proved by rewriting with the value formula and `ring`
([Second differences](../Edition/P/Arithmetic/Q/QuadraticCaseNormalization.lean#L54-L71),
`07/P.M97034 49–66`).
Call these integers $a,b,c$, so the homogeneous quadratic part of $2f$ is
$ax^2+2bxy+cy^2$.
Fix a natural $K$ dominating $|2D|$, $|2E|$, $|2G|$ in $\mathbb Q$; in particular
$-K\le 2D,2E,2G\le K$ (`07/P.M97034 67–74`, same link block).

The inequalities $a\ge1$ and $c\ge1$ are proved in the module by trichotomy.
If $a\le-1$, evaluating at $(K+1,0)$ gives $2e(K+1,0)\ge0$ while
$2A(K+1)^2\le-(K+1)^2$, $2D(K+1)\le K(K+1)$, and $2G\le K$. The sum of these three upper bounds is $-1$, giving a contradiction by
`nlinarith` (`07/P.M97034 75–93`); $c\le-1$ is symmetric at $(0,K+1)$
(`07/P.M97034 94–112`).
The boundary cases $a=0$ and $c=0$ are different: they exhibit a linear ray family
through the isotropic directions $(1,0)$ and $(0,1)$ via
`quadratic_reduction_of_isotropic`, contradicting the hypothesis
`hNotQuadricRepresentation : ¬ HasLinearRayFamily f firstQuadrant` derived from the
input `LineFamilyNotInjective` (`07/P.M97034 88–92` and `108–111`).
So $a,c\ge1$ is proved modulo that imported line-family input, not from scratch.

Let $\Delta=b^2-ac\in\mathbb Z$.
If $\Delta$ is not a square in $\mathbb Z$, it is nonzero (otherwise $0$ would be a
square witness), and completing the square writes
$f=C\lambda\,(u^2-C\Delta\,v^2)+C\mu$ with $u=aX_0+bX_1+D$,
$v=X_1-(aE-bD)/\Delta$, $\lambda=1/(2a)$, and
$\mu=((aE-bD)^2/\Delta+2aG-D^2)/(2a)$; the identity is checked by `MvPolynomial.funext`,
`field_simp`, and `ring` after substituting $A=a/2$, $C'=c/2$
([The nonsquare completion](../Edition/P/Arithmetic/Q/QuadraticCaseNormalization.lean#L121-L137),
`07/P.M97034 116–132`).
That puts $f$ in the right disjunct of `IsCompositeOrQuadraticNorm`, contradicting
`hNotQuadraticCondition`, which itself comes from the imported inputs
`DegenerateFormsSparse` and `SparseMissesNatural`. The sparsity estimate for norm
forms is therefore consumed here as a hypothesis; `07/P.M97034` only builds the
representation. Note the sign: the form is $u^2-\Delta v^2$ with $\Delta$ nonsquare,
and the scalar is exactly $1/(2a)>0$ since $a\ge1$.

Now suppose $\Delta=s^2$ for some $s\in\mathbb Z$, so
$(|s|:\mathbb Q)^2=b^2-ac$ (`07/P.M97034 133–136`, same file).
If $b<0$ then $|s|<-b$ because $s^2=b^2-ac<b^2$ as $ac\ge1$; the rational
$r=(-b-|s|)/a\ge0$ satisfies $ar=-b-|s|$ and kills the homogeneous part in direction
$(r,1)$: $a(Ar^2+Br+C')=0$ by `linear_combination`, contradicting the same
line-family input (`07/P.M97034 137–149`).
If $b=0$ then $s^2=-ac<0$ (since $a,c\ge1$), impossible by `nlinarith`
(`07/P.M97034 150–152`).
Hence $b\ge1$, i.e. $b=1$ or $b\ge2$ by `omega`.

The case $b\ge2$ is ruled out by pure counting in `07/P.M68396`, whose theorem
`false_of_pairing_quadratic_lower_bound` is proved completely in that module:
for $F:\mathbb N\to\mathbb N\to\mathbb Q$ equal to a bijection $e$ and any $K:\mathbb N$,
the lower bound
$(x+y)^2+2xy-K(x+y)-K\le 2F(x,y)$ for all $x,y$ is impossible
([The counting theorem statement](../Edition/P/Arithmetic/I/IncompatibleQuadraticCountingBounds.lean#L21-L27),
`07/P.M68396 16–22`).
In `07/P.M97034` the bound is verified from $a,c\ge1$, $b\ge2$, and
$|2D|,|2E|,|2G|\le K$: indeed
$2F=ax^2+2bxy+cy^2+2Dx+2Ey+2G\ge x^2+4xy+y^2-Kx-Ky-K=(x+y)^2+2xy-K(x+y)-K$,
closed by `nlinarith` with the five nonnegative products
$x^2(a-1)$, $xy(b-2)$, $y^2(c-1)$, $x(2D+K)$, $y(2E+K)$ and $-K\le2G$
(`07/P.M97034 163–173`).
Inside `07/P.M68396`, set $L=20(K+1)$, $M=L+2K+3$, $N=32L^2$, $S=7L+M=8L+2K+3$.
First, $F(x,y)\le N$ forces $x+y<S$ (contrapositive at $x+y\ge S$).
Second, in the middle range $7L\le x+y\le4x$ and $x+y\le4y$ one gets the strict
$N<F(x,y)$, using $3(x+y)^2\le16xy$ from $(4x-(x+y))(4y-(x+y))\ge0$
([Middle range](../Edition/P/Arithmetic/I/IncompatibleQuadraticCountingBounds.lean#L41-L55),
`07/P.M68396 36–50`).
Counting preimages of $0,\ldots,N$ gives at least $N+1$ points with $F\le N$ inside
$\operatorname{range}S\times\operatorname{range}S$ (`07/P.M68396 51–63`).
On each diagonal $x+y=n<S$ the first coordinate is injective, so the full diagonal
$n+1$ bounds the fiber for $n<7L$, while for $n\ge7L$ the middle-range exclusion
leaves only $x<n/4+1$ or $x\ge n-n/4$, giving $4\cdot(\text{fiber})\le2n+8$
(`07/P.M68396 64–98`).
Summing, $4(N+1)\le2(7L)(7L+1)+M(2(7L+M)+8)$; substituting
$N=32L^2$, $M=L+2K+3$, $L=20(K+1)$ contradicts this by `nlinarith`
(`07/P.M68396 99–118`).
Thus $b=1$, and then $s^2=1-ac\ge0$ with $a,c\ge1$ forces $ac\le1$, hence
$a=c=1$; Lean returns $2f=(X_0+X_1)^2+C(2D)X_0+C(2E)X_1+C(2G)$ by `funext` and
`linear_combination` (`07/P.M97034 153–162`).

It remains to solve $2f=(x+y)^2+dx+ey+g$ over $\mathbb Q$ (`07/P.M68029`).
Evaluating the coefficient identity at $(x,y)$ gives
$2e(x,y)=(x+y)^2+dx+ey+g$ (`07/P.M68029 102–106`).
The case $d=e$ is impossible: at $(1,0)$ and $(0,1)$ the right sides agree, so
$e(1,0)=e(0,1)$ in $\mathbb Q$, hence in $\mathbb N$, contradicting injectivity of $e$
(`07/P.M68029 123–131`).
By trichotomy the other case is $e<d$ after possibly composing $e$ with
`Equiv.prodComm` to swap coordinates (`07/P.M68029 116–122` and `132–133`).

Assume $e<d$ (strict). Put $G=e(0,0)$, $c=e(0,1)-e(0,0)$,
$H=e(1,0)-e(0,1)\in\mathbb Z$.
Norm-num evaluation at $(0,0),(0,1),(1,0)$ gives $g=2G$, $e=2c-1$, $d=e+2H$;
since $e<d$, $H>0$ in $\mathbb Q$, so $H\ge1$ in $\mathbb Z$
([Rewriting with $G,c,H$](../Edition/P/Arithmetic/Q/QuadraticPairingBijectionCoefficients.lean#L80-L105),
`07/P.M68029 75–91`).
With $s=x+y$ the identity becomes, over $\mathbb Z$,
$2e(x,y)=2G+s(s-1)+2sc+2Hx$, i.e.
$f$ corresponds to $G+s(s-1)/2+c_0s+Hx$ with $c_0=c$ (`07/P.M68029 92–99`).
The collision lemma `pairing_form_constants_eq` proves $H=1\wedge c=1\wedge G=0$
from $1\le H$ alone (`07/P.M68029 19–22`):
if not ($H=1$ and $1\le c$) then $c\le0$ or $2\le H$ by `omega`; take
$t=|c|\in\mathbb N$ and $m=(H-1)t-c\ge0$ (nonnegative in both cases by `nlinarith`),
so $m\in\mathbb N$ via `Int.toNat_of_nonneg`; then
$e(t,m)=e(0,t+m+1)$ by `linear_combination h1-h2-2hm`, injectivity forces
$m=t+m+1$ on second coordinates, impossible
([The collision](../Edition/P/Arithmetic/Q/QuadraticPairingBijectionCoefficients.lean#L32-L54),
`07/P.M68029 27–49`).
Hence $H=1$ and $c\ge1$.
Surjectivity at $G+1$ (note $G=e(0,0)\ge0$) forces $c\le1$: a preimage $(x,y)$ has
$s=x+y$ with $s(s-1)\ge0$ (`07/P.M68029 13–17`), and if $c\ge2$ the value at any
$s\ge1$ already exceeds $G+1$ after doubling, while $s=0$ gives $G$
(`07/P.M68029 50–63`).
So $c=1$ by antisymmetry, and surjectivity at $0$ forces $G=0$ since every term
$2G$, $s(s-1)$, $2s$, $2x$ is nonnegative (`07/P.M68029 64–73`).
Back-substituting $g=2G$, $e=2c-1$, $d=e+2H$ yields $g=0$, $d=3$, $e=1$
(strict $e<d$), and symmetrically $d=1$, $e=3$ in the swapped case
(`07/P.M68029 75–77` and `110–133`).

## Why a rational polynomial cannot be bijective

`05/P.M90531 7–10` gives two separate rational results.
For nonexistence of a bijection, `05/P.M48583 18–29` supplies three substantial inputs to `05/P.M37896 37–70`.
Their types in `05/P.M89084 74–90` concern finiteness of points outside an exceptional locus under differential hypotheses, extension of a valuation condition on logarithmic derivatives, and a dichotomy for a function field finite over $k(x)$.

See the line-anchored passage translation at the end of this section for the three types in full, their proofs, and where the final argument consumes them.

The proof in `05/P.M89084 263–278` assumes bijectivity.
A shear $(x,y)\mapsto(x+cy,y)$ and a nonzero output scaling make the polynomial monic in $y$, of degree at least two (`05/P.M77587 154–179`).
Surjectivity and a specialization result imply that $\mathbb Q(f)$ is relatively algebraically closed in $\mathbb Q(x,y)$ (`05/P.M89084 58–62` and `05/P.M89084 110–119`).
The function field dichotomy then gives two routes to contradiction.

* **A second point in a fiber.** The first alternative supplies independent functions with controlled growth at infinity (`05/P.M89084 64–69`).
  `05/P.M54614 183–203` constructs a derivation with constant field $\mathbb Q(f)$ and uses its Taylor expansion.
  For degree $n+1$, an auxiliary expression has order $n$ along the formal branch, while the quotient by the two equations has dimension $n+1$ (`05/P.M54614 216–237` and `05/P.M54614 279–285`).
  The lemma specified at `05/P.M89084 148–153` produces a distinct point over the function field. Specializing away from denominators and the locus of coincidence contradicts injectivity (`05/P.M54614 101–178`).
* **A cubic equation.** The second alternative gives two functions with valuation bounds.
  All but finitely many parameters have the required fiber properties (`05/P.M89084 160–168`).
  Choose two distinct such parameters $a,b$. The proof obtains a single nonzero polynomial $H$ such that for each nonzero rational $c$ only finitely many rational points $z$ off $H=0$ satisfy
  $c s^3(f(z)-b)=f(z)-a$ for some $s\in\mathbb Q$ (`05/P.M89084 71–78` and `05/P.M89084 198–218`).

The exceptional set $H=0$ matters in the second argument.
`05/P.M54773 90–130` factors $H$. For factors with infinite image under $f$, the proof obtains auxiliary monic polynomials and chooses a prime $c$ avoiding polynomial roots after the substitution $X\mapsto cX^3$.
For each factor at most one prime is forbidden since any two such primes would have a rational cube as their ratio (`05/P.M89084 220–229`).

Specialization supplies infinitely many rational $s$ avoiding roots of the product of these polynomials and satisfying $cs^3\ne1$.
The values $(a-bcs^3)/(1-cs^3)$ are distinct and have preimages by the supposed bijection.
All but finitely many preimages lie on $H=0$, so one factor contains infinitely many.
A factor of finite image cannot do this. For the remaining factors the choice of $s$ leaves only finitely many possible points (`05/P.M54773 131–195`).
This completes the second contradiction.

### Shear to monic, the derivation route, and the cube-twist route, module by module

The three modules below are not three more copies of the input summary above. The two route theorems are implications whose hypotheses are named `Prop`s from `05/P.M89084` (while the shear theorem is proved directly from bijectivity); the work proved *inside* each
module is the construction between those hypotheses, and the text below separates the two at every step.

**Shear to monic (`05/P.M77587`, proved).** If $\deg f\le1$ then $f$ is affine-linear, $f(s,t)=f(0,0)+sa+tb$ with $a=f(1,0)-f(0,0)$, $b=f(0,1)-f(0,0)$; injectivity would force $(b,-a)=(0,0)$ and then
$(1,0)=(0,0)$, absurd — this lemma is proved in the module ([Degree](../Edition/P/Arithmetic/M/MonicNormalizationByRationalShear.lean#L50-L63), `05/P.M77587 45–58`). For general bijective $f$, let
$D=f.\mathrm{totalDegree}\ge2$ (else the lemma applies) and define the top-degree slope polynomial $W_f(X)=\sum_{m_0+m_1=D}C(f.\mathrm{coeff}\,m)X^{m_0}$; $W_f\ne0$ because a maximal monomial in the
nonempty support contributes a nonzero coefficient (`05/P.M77587 100–101` and `119–138`). Choose $c\in\mathbb Q$ with $e:=W_f(c)\ne0$ (`05/P.M77587 162–165`). The sheared polynomial $\mathrm{shear}_c
f$ is evaluation of $f$ at $(x+cy,y)$: $(\mathrm{shear}_c f)(x,y)=f(x+cy,y)$ (`05/P.M77587 68–79`). Its degree-$D$ coefficient is $C(W_f(c))=Ce$ (`05/P.M77587 108–117`), its natural degree is at most
$D$, and neither $f$ nor $e$ vanishes, so after scaling by $C(Ce^{-1})$ the $D$-coefficient is exactly $1$ and `natDegree` is exactly $D$, hence the result is `Monic` of degree $D\ge2$ (`05/P.M77587
166–172`). Bijectivity is composition: $e^{-1}\cdot f(x+cy,y)$, and $(x,y)\mapsto(x+cy,y)$ is bijective with inverse $(u,v)\mapsto(u-cv,v)$
([The](../Edition/P/Arithmetic/M/MonicNormalizationByRationalShear.lean#L145-L154), `05/P.M77587 140–149`; assembly `05/P.M77587 173–179`). So `monic_bijection_reduction : Estimates5` (`05/P.M77587
154–179`, [reading](../Edition/P/Arithmetic/M/MonicNormalizationByRationalShear.lean#L159-L184)) is proved from bijectivity alone; there is no extra analytic hypothesis to track.

**Route 1, specializing a second point (`05/P.M54614`, lemma proved).** The key specialization lemma is proved in the module: if $(x',y')$ in the fraction field $E$ lies on the fiber $f(x',y')=\iota
f$ but $(x',y')\ne(\iota(CX),\iota X)$, then $\neg\mathrm{Injective}(\mathrm{ev}\,f)$ ([The](../Edition/P/Arithmetic/B/BoundedFamiliesAndRationalCollisions.lean#L107-L184), `05/P.M54614 101–178`).
Write $x'=\iota p/\iota r$, $y'=\iota q/\iota r$ with a common denominator $r\ne0$ (`05/P.M54614 90–99`; a nonzero polynomial has a rational nonroot, proved at `05/P.M54614 79–88`). If both
$r(p-CX\cdot r)=0$ and $r(q-X\cdot r)=0$ then cancelling $\iota r\ne0$ gives $(x',y')=(\iota(CX),\iota X)$, contrary to hypothesis; so one is nonzero, and a rational $(a,b)$ avoids the roots of both
$r$ and that difference (`05/P.M54614 105–131`). Localize at the powers of $r$: in $L=\mathrm{Localization}(\mathrm{powers}\,r)$ put $X'=p/r$, $Y'=q/r$; the lift $\psi:L\to E$ is injective (both maps
are injective on the original ring), and evaluation $\sigma:L\to\mathbb Q$ at $(a,b)$ is legal because every power of $r$ maps to a unit ($r(a,b)\ne0$); then $\psi X'=x'$, $\psi Y'=y'$, $\sigma
X'=p(a,b)/r(a,b)$, $\sigma Y'=q(a,b)/r(a,b)$, and the fiber equation transports to $L$ by injectivity of $\psi$ (`05/P.M54614 132–162`). Hence $f(\sigma X',\sigma Y')=f(a,b)$, i.e.
$\mathrm{ev}\,f(\sigma X',\sigma Y')=\mathrm{ev}\,f(a,b)$, while $(\sigma X',\sigma Y')\ne(a,b)$ because the chosen difference does not vanish at $(a,b)$; that is exactly non-injectivity (`05/P.M54614
163–178`). Nothing here is hypothesized beyond the distinct second point.

**Route 1, producing the second point (theorem proved from six inputs).** `bounded_family_reduction2` proves `BoundedFamilyReduction`, which by definition (`05/P.M89084 155–158`,
[reading](../Edition/P/Arithmetic/R/RationalPolynomialBijectionReductions.lean#L160-L163)) is the implication `GenericFiberDerivation → SeparatingWronskianCoefficientsExist →
AlgebraicResidueAtInfinity → IntersectionRankAtInfinity → DerivationTaylorHomExists → SecondPointFromIntersectionRank → NoninjectivityOfBoundedFamily`. Those six arrows are inputs (`05/P.M54614
183–184`); the module proves the arrow between them. Write $f.\mathrm{natDegree}=n+1$ (so $n+1$ is the degree in $y$). The derivation input supplies $D$ on $E$ with $D(\iota(CX))=1$ and $Dz=0\iff
z\in\mathbb Q\langle\iota f\rangle$ — the constant field is exactly the function field $\mathbb Q(f)$ (`05/P.M54614 188–191`, after a proved module-change lemma at `05/P.M54614 51–55`). Reindex the
bounded family to $\varphi':\mathrm{Fin}(n+1)$, linearly independent over $\mathbb Q\langle\iota f\rangle$ and containing $CX$ at some index $i_0$ (`05/P.M54614 185`, `192–194`). The
separating-coefficients input gives $c_i\in E$ with $\sum_i c_iD^{[j]}(\iota\varphi'_i)=0$ for all $j<n$ and $\sum_i c_iD^{[n]}(\iota\varphi'_i)\ne0$, plus the specialization property used below
(`05/P.M54614 195`; type at `05/P.M89084 128–131`). The Taylor input gives $\tau:E\to E[[T]]$ with $\mathrm{coeff}_j(\tau z)=D^{[j]}z/j!$; from $D(\iota(CX))=1$ and $D(\iota f)=0$ one gets
$\tau(\iota(CX))=C(\iota(CX))+T$ and $\tau(\iota f)=C(\iota f)$, both proved in-module (`05/P.M54614 57–77`, `196–201`). Set $F=f_E-C(C(\iota f))$ and $\Phi=\sum_iC(Cc_i)\varphi'_{i,E}$ in $E[X][X]$;
$F$ is monic of degree $n+1$ because $f$ is monic (`05/P.M54614 205–215`), and evaluating along $(C(\iota(CX))+T,\tau(\iota X))$ kills $F$ (`05/P.M54614 216–218`). The $j$-th Taylor coefficient of $\Phi$ along
that branch is $(\sum_i c_iD^{[j]}(\iota\varphi'_i))/j!$, so the order is exactly $n$: vanishing for $j<n$ and nonvanishing at $j=n$ after dividing by $n!\ne0$ (`05/P.M54614 227–237`). Also $(\partial
F)(\iota(CX),\iota X)\ne0$: otherwise $\partial f=0$ in the fraction field, contradicting $\deg f=n+1\ge1$ (`05/P.M54614 219–226`). The valuation-vs-rank input is not proved here; it is consumed as
follows. For every valuation $O$ with $x_0\notin O$ and a zero of $F$ at $(x_0,\rho)$, the residue input supplies $\gamma_i$ algebraic over $\mathbb Q\langle\iota f\rangle$ with
$O(\varphi'_i/x_0-\gamma_i)<1$; $\gamma\ne0$ because at $i_0$, $\varphi'_{i_0}=CX$ forces $\gamma_{i_0}$ to approximate $1$ (`05/P.M54614 248–258`). The separating input then gives $z=\sum
c_i\gamma_i\ne0$ algebraic over $E$, so $z,z^{-1}\in O$ by the in-module lemma that algebraic elements lie in any valuation ring containing $E$ (`05/P.M54614 39–49`), whence $O(z)=1$ exactly, while
the remainder has valuation $<1$; the ultrametric equality gives $O(\Phi(x_0,\rho)/x_0)=1$ (`05/P.M54614 259–278`, strict $<$ is essential). The rank input converts this to
$\mathrm{finrank}_E(E[X][X]/(F,\Phi))=n+1$ (order $n$ versus dimension $n+1$ is the whole point) (`05/P.M54614 279–280`; types `05/P.M89084 140–153`). Finally the second-point input produces
$(x',y')\ne(\iota(CX),\iota X)$ with $F(x',y')=0$, i.e. $f(x',y')=\iota f$, and the proved specialization lemma finishes (`05/P.M54614 281–285`).

**Route 2, the cube twist (`05/P.M54773`, theorem proved from three inputs).** Here `nonbijectivity_reduction` proves `CubeTwistObstructionReduction`, defined at `05/P.M89084` as
`InfiniteRootlessSpecializations → CurveImageTrichotomy → CubicSubstitutionRigidity → CubeTwistFinitenessToNonbijectivity`; the last unfolding assumes a bijection $f$, $a\ne b$, $H\ne0$, and the
finiteness hypothesis that for every $c\ne0$ only finitely many rational $z$ off $H=0$ satisfy $cs^3(f(z)-b)=f(z)-a$ for some $s$ (`05/P.M54773 90–91`; type `05/P.M89084 220–229`,
[reading](../Edition/P/Arithmetic/R/RationalPolynomialBijectionReductions.lean#L225-L234)). Two supporting lemmas are proved in-module: a nonzero $G$ has infinitely many rational nonzeros, and if the
image of $\{G=0\}$ under injective $f$ is cofinite then $G$'s infinite nonzero locus maps injectively into the finite complement of that image, a contradiction (`05/P.M54773 45–62`). Factor $H$ into irreducibles $S$; let $T$ be the
factors with *infinite* image under $f$. For $G\in T$ the trichotomy input eliminates the finite-image case (assumption) and the cofinite-image case (by the lemma just named), leaving a monic
irreducible $R_G$ of degree $\ge2$ such that only finitely many points of $G=0$ have $R_G((f(z)-a)/(f(z)-b),\theta)\ne0$ for all $\theta$ (`05/P.M54773 93–105`). Choose the prime $c$ as follows. For
fixed $G\in T$, at most one prime $p$ can satisfy $R_G{}_{c\mapsto pX^3}(q)=0$ for some $q$: if $p$ and $p'$ both did, the rigidity input gives $r\in\mathbb Q$ with $p=p'r^3$, and then $p=p'$ by the
in-module padic-valuation lemma — applying $\mathrm{padicValRat}_p$ gives $1=3\,\mathrm{val}_p(r)$ if $p\ne p'$, impossible (`05/P.M54773 73–85`, used at `113–116`). The set of bad primes is therefore
finite (subsingleton per $G$, finite union over $T$), while primes are infinite, so some prime $p$ avoids all roots after $X\mapsto pX^3$ (`05/P.M54773 106–120`). Put $c=p\in\mathbb Q$, $c\ne0$, and
$R'=\prod_{G\in T}(R_G)_{cX^3}$, monic as a product of monics, with $R'(q)\ne0$ for every univariate $q$ (`05/P.M54773 121–130`). The rootless-specialization input (hypothesized, not proved here) says
$A=\{s:\forall\theta,R'(s,\theta)\ne0\}\setminus\{s:cs^3=1\}$ is infinite: the first set is infinite by input and the second is a subsingleton by oddness of the cube map (`05/P.M54773 131–135`). For
$s\in A$ set $t(s)=(a-bcs^3)/(1-cs^3)$, well-defined since $cs^3\ne1$, let $\Phi(s)$ be its unique preimage under the supposed bijection, so $f(\Phi(s))=t(s)$; $t$ and $\Phi$ are injective on $A$
(from $t(s)=t(s')$, $(a-b)(cs^3-cs'^3)=0$ and $a\ne b$, then cube injectivity), and $cs^3(f(\Phi(s))-b)=f(\Phi(s))-a$ with ratio $(f(\Phi(s))-a)/(f(\Phi(s))-b)=cs^3$ (`05/P.M54773 136–164`). The
finiteness hypothesis says only finitely many such $\Phi(s)$ lie off $H=0$ (their $f$-values are in the finite exceptional image), so some irreducible factor $G\in S$ contains $\Phi(s)$ for infinitely
many $s\in A$ (`05/P.M54773 165–180`; factorization of a zero of $H$ is proved at `05/P.M54773 64–71`). If $G\in T$, those $s$ satisfy $R_G(cs^3,\theta)\ne0$ by construction of $A$, and the scaling
identity `((R G).map (ResidueVector c)).evalEval s θ = (R G).evalEval (c*s^3) θ` contradicts the finiteness attached to $R_G$ (`05/P.M54773 182–190`, identity proved at `05/P.M54773 15–37`). If $G\notin T$ then $f(G=0)$ is finite by
definition of $T$, but $t$ is injective on the infinite $s$-set and $f(\Phi(s))=t(s)$, impossible (`05/P.M54773 191–195`). That is the full route: the trichotomy, rigidity, rootless-specialization,
and cube-twist-finiteness statements are the inputs; the prime choice, the infinite $s$-family, and the factor dichotomy are proved in `05/P.M54773`.

### Eliminating the first coordinate

Two [inputs to the homogeneous ideal argument](../Edition/P/Arithmetic/H/HomogeneousIdealEliminationStatements.lean#L59-L66) concern the first-variable resultant of degree-$m$ forms $f,g$. They explain both its degree and what a zero of it means.

* **Degree.** Give row $r$ weight $r$. In each block of $m$ columns of the Sylvester matrix, column $j$ has weight $m+j$. Every nonzero entry is [homogeneous of column weight minus row weight](../Edition/P/Arithmetic/S/SylvesterResultantHomogeneity.lean#L45-L80). Each determinant term uses every row and column once. The [difference of the two weight sums](../Edition/P/Arithmetic/S/SylvesterResultantHomogeneity.lean#L52-L55) is $m^2$, independent of the permutation, so the [resultant is homogeneous of degree $m^2$](../Edition/P/Arithmetic/S/SylvesterResultantHomogeneity.lean#L84-L87).
* **Lifting.** Now assume $m>0$, the coefficient of $X_0^m$ in $f$ is one, and the target field is algebraically closed. After [substituting the other coordinates](../Edition/P/Arithmetic/L/LiftingResultantZerosToCommonRoots.lean#L19-L62), $f$ is still monic of degree $m$ while $g$ has degree at most $m$. The resultant therefore equals the product of the values of $g$ at the roots of $f$, counted with multiplicity. [If this product is zero](../Edition/P/Arithmetic/L/LiftingResultantZerosToCommonRoots.lean#L64-L91), some root $T$ of $f$ also kills $g$. Prepending $T$ to the chosen coordinates gives the required common zero.

## Line-anchored passage translation: the three substantial inputs

<!-- passage-translation:start -->
The passage below is translated directly from the archive source. Every citation
`P.Mxxxxx:a–b` refers to lines `a–b` of the original obfuscated module in
project-05 (cited below as `05/P.Mxxxxx:a–b`, as in the guide above), recoverable
byte-for-byte (SHA-256 checked against the source inventory) with
`python3 scripts/edition.py --restore project-05 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed counterparts
live in the reading edition and are cited as `Edition/...lean:a–b`.

The nonexistence proof consumes three inputs of completely different kinds.
One is a finiteness statement over number fields. One propagates a valuation
condition along a derivation to algebraic elements. One is a dichotomy for a
function field finite over a rational function field. Each is stated as a
standalone `Prop` quantified over all fields of the relevant kind, so the final
argument can instantiate them at will. This passage reads the three types in
full, the one-line assemblies that prove them, and the exact points at which
the final proof consumes them.

### Identifier dictionary

| Symbol | Source anchor | Lean excerpt or abbreviated form | Mathematical meaning |
| --- | --- | --- | --- |
| `w902384` | `05/P.M89084:74–78` | `ℚ⟮P.x, P.y, s⟯ = ⊤ → AlgebraicIndependent ℚ ![φ 1 / φ 0, φ 2 / φ 0] → (∀ i O, w534333 O → P.w317210 O m (φ i)) → ∃ H ≠ 0, ∀ (F) [NumberField F], {p : Fin 3 → F \| relations hold ∧ H(p 0, p 1) ≠ 0}.Finite` | finiteness outside one exceptional polynomial: reading name `RegularFormsPointFiniteness` |
| `w306930` | `05/P.M89084:80–82` | `∀ (M) [CharZero M] [IsAlgClosed M] (O : ValuationSubring M) (K₀ : IntermediateField ℚ M) (D : Derivation ℚ M M), (∀ q : ℚ, (q : M) ∈ O) → (∀ g ∈ K₀, D g / g ∈ O) → ∀ z, IsAlgebraic K₀ z → D z / z ∈ O` | logarithmic-derivative integrality extends from a field to its algebraic elements: reading name `LogDerivativeIntegralityUnderAlgebraicity` |
| `v209832` | `05/P.M89084:84–90` | `Transcendental k x → FiniteDimensional k⟮x⟯ K → (IsAlgebraic k z → z ∈ k) → (∃ φ, ... integrality ...) ∨ (∃ α : Fin 2 → K, ... trace and valuation ...)` | the function-field dichotomy: reading name `FunctionFieldIntegralDichotomy` |
| `w993062` | `05/P.M48583:18–19` | `theorem w993062 : w902384 := w039471 _ (w439130.w340962.w966908.2 w439130.w340962.w966908.1).2.2` | supplies the finiteness input |
| `w963168` | `05/P.M48583:21–23` | `theorem w963168 : w306930 := w522608 (w439130.V.v651840.w873343 ... )` | supplies the derivation-valuation input |
| `w199792` | `05/P.M48583:25–29` | `theorem w199792 : v209832 := w642079 w963168 (...)` | supplies the dichotomy, using the derivation input |
| `w652370` | `05/P.M37896:37–67` | `theorem w652370 : w836271 where w381272 := w381272 ... cover := v738330, independent := v457027, ...` | the structure instance assembling all fields of the reduction |
| `w089265` | `05/P.M37896:69–70` | `theorem w089265 : w902384 → w306930 → v209832 → w906681 := w652370.top` | the implication consumed by the entry point |
| `w836271.top` | `05/P.M89084:263–278` | `theorem w836271.top (h : w836271) (L : w902384) (I : w306930) (R : v209832) : w906681` | rules out a polynomial bijection from `ℚ × ℚ` to `ℚ` |

### The three types (`05/P.M89084:74–90`)

**Finiteness (`w902384`).** Fix a field `K` of characteristic zero. The
record `P : w209440 K` specifies two algebraically independent elements
`P.x, P.y`, with `K` algebraic over `ℚ⟮P.x, P.y⟯`, and two dual derivations
(`05/P.M89084:19–26`). Fix an element `s`, a natural `m`, and three
elements `φ 0, φ 1, φ 2` of `K`. Assume `x, y, s` generate `K` over `ℚ`
(`ℚ⟮P.x, P.y, s⟯ = ⊤`), the two ratios `φ 1 / φ 0` and `φ 2 / φ 0` are
algebraically independent over `ℚ`, and every `φ i` satisfies the differential
hypotheses `P.w317210 O m (φ i)` at every valuation subring `O` of the specified
kind (`w534333 O`). Then there is a single nonzero polynomial `H` such that for
every number field `F`, only finitely many triples `p : Fin 3 → F` satisfy all
relations of `(P.x, P.y, s)` over `ℚ` and have `H(p 0, p 1) ≠ 0`. Thus the same exceptional
polynomial works for every number field. Finiteness is asserted separately for each field. This is the input
behind the cubic-equation route below, where the guide applies it with the
parameters `a, b` played by the two chosen specializations.

**Valuation extension (`w306930`).** Fix an algebraically closed char-zero
field `M`, a valuation subring `O` of `M`, an intermediate field `K₀`, and a
`ℚ`-derivation `D` of `M`. Assume `O` contains every rational, and `D g / g ∈ O`
for every `g ∈ K₀`. Then `D z / z ∈ O` for every `z` algebraic over `K₀`.
Both clauses include zero since division by zero gives zero in Lean.
At the final application this input helps construct a frame after lifting
the two derivations (`05/P.M89084:172–186, 276`).

**Dichotomy (`v209832`).** Fix fields `k ⊆ K` of characteristic zero and a
transcendental element `x ∈ K`, with `K` finite-dimensional over `k⟮x⟯` and
`k` relatively algebraically closed in `K`. Then one of two alternatives
holds. First alternative: there is a `k`-linearly independent family `φ` of
length `finrank k⟮x⟯ K`, containing `x` itself, such that every `φ i` is
integral over `k[x]` and every ratio `φ i / x` is integral over `k[x⁻¹]`. This
is the alternative that supplies the independent functions with controlled
growth in the first route. Second alternative: there are two `k`-linearly
independent elements `α 0, α 1` such that `α i` maps integrality over `k[x]`
into `k[x]` under the trace pairing `(Algebra.trace k⟮x⟯ K) (α i * g)`, and at
every valuation `O` containing `k` with `x ∉ O`, the valuation of `x * α i` is
below `1`. This is the alternative that supplies the two functions with
valuation bounds in the second route. The packaged consequence for a monic
`f` is `w948294 : v209832 → w870039` at `05/P.M89084:119`.

### Supply and assembly (`05/P.M48583:18–29`, `05/P.M37896:37–70`)

Each input is proved by a one-line assembly. `w993062` applies `w039471` to a
component extracted from `w439130.w340962.w966908`. `w963168` applies `w522608`
to a fourfold component from `w439130.V.v651840`. `w199792` applies `w642079`
(first argument the derivation input `w963168` itself) to components from
`w387988.w897473`. The dichotomy is the only assembly that passes one of
these three results into another. Its proof takes the derivation input as an
argument and then discards it, as the case split below shows.

The assembly is the structure instance `w652370 : w836271`
(`05/P.M37896:37–67`), which fills every named field of the reduction
structure, including the three consumption implications discussed next
(`w045436`, `w482464`, `w306848` among the fields). The entry-point form is
`w089265 : w902384 → w306930 → v209832 → w906681` at `05/P.M37896:69–70`,
proved by `w652370.top`. In the reading edition the three inputs are
`pairing_arithmetic_input`, `pairing_extension_input` and `pairing_curve_input`
at `Edition/P/Arithmetic/R/RationalPairingRadicalInputs.lean:23–34`, the types
are at `Edition/P/Arithmetic/R/RationalPolynomialBijectionReductions.lean:79–95`,
and the assembly is `no_rat_pairing_of_inputs` at
`Edition/P/Arithmetic/R/RationalPairingExclusionReduction.lean:74`.

### Consumption in the final proof (`05/P.M89084:263–278`)

The final theorem takes the three inputs as named hypotheses
`(L : w902384) (I : w306930) (R : v209832)`. A hypothetical bijection
first yields a monic polynomial `g` of degree at least two
(`05/P.M89084:98–99, 264–266`). Its surjectivity gives relative algebraic
closedness through `h.w172972` (`05/P.M89084:58–62, 110–114, 267–268`).
Line 269 now applies `h.w045436 R g hm hd' hc` to obtain the dichotomy
stated at `05/P.M89084:116–119`. Its two alternatives split the proof exactly as the
guide describes. In the first alternative, a family `φ` with `w287646 g φ` is
fed, together with the Taylor field `h.taylor`, to `h.w763833`, producing the
contradiction in the second-point-in-a-fiber route. In the second alternative,
the pair `A` with `hA'` (the valuation bounds `w580133`) is fed to `h.w765727`,
giving a finite exceptional set. Two parameters `a, b` outside it are chosen at
lines 273–274. Line 275 also records that they are distinct.

At lines 276–277, the other two inputs are consumed in one term. The
derivation input `I` goes through the field `w482464` (the packaged implication
`w641749 : w306930 → Lift → w970938 → Frame` at `05/P.M89084:186`) and then
`h.w009161`, producing the side conditions of the finiteness field `h.w306848`
(the packaged implication `w800096 : w902384 → w509112 → v748001 → v754733 →
w376091` at `05/P.M89084:218`). Applied to `L`, it returns `H ≠ 0` with
`w837062 : w342071 g a b H`: for each nonzero rational `c`, only finitely many
rational points off `H = 0` satisfy the cubic-twist relation. Line 278 closes
this route by contradiction from these data. So the three inputs enter at
exactly three places: `R` chooses the route, `I` builds the derivation frame,
and `L` supplies the exceptional polynomial for the cubic route.

### Upstream results used here

The three one-line applications above supply the derivation, finiteness and
dichotomy inputs. Here is how each application works.

**Logarithmic derivatives.** `w522608` (`05/P.M82312`, reading name
[`padic_bound_from_log_deriv_control`](../Edition/P/Arithmetic/L/LogDerivativeValuationTransfer.lean#L13-L17))
has type `PadicBoundFromLogDerivativeControl`
([definition](../Edition/P/Arithmetic/R/RationalValueReductionStatements.lean#L19-L20)):
algebraic logarithmic derivative control implies the derivation input `w306930`.
The control hypothesis
([`AlgebraicLogDerivativeControl`](../Edition/P/Vojta/V/ValuationExtensionAndJacobianBounds.lean#L43-L46))
says that for an algebraic element $z$ over $K_0$ there is a finite set
$\Xi$ of candidates in $K_0$ such that boundedness of $Dg/g$ at every
candidate forces boundedness of $Dz/z$. Boundedness
([`LogDerivBounded`](../Edition/P/Vojta/V/ValuationExtensionAndJacobianBounds.lean#L20-L21))
is the pair of the valuation bound $O.\mathrm{valuation}(Dg/g)\le1$ and a
strict bound $O.\mathrm{valuation}(Dg/g)<1$ when `strict` holds and $O.\mathrm{valuation}(g)=1$. The proof takes the candidates
$\Xi$ for $z$, applies the control statement with the strict hypothesis set
to `False`, and discharges each candidate from the assumption $Dg/g\in O$,
converted to the valuation bound by `O.valuation_le_one_iff`. The strict
clause is vacuous. The first component of the conclusion converts back by
the same equivalence to $Dz/z\in O$, which is `w306930` at $z$.

**Finiteness.** `w039471` (`05/P.M85632`, reading name
[`regular_forms_from_bombieri_lang`](../Edition/P/Arithmetic/R/RegularFormFinitenessViaBombieriLang.lean#L28-L88))
has type `RegularFormsFromBombieriLang`
([definition](../Edition/P/Arithmetic/R/RationalValueReductionStatements.lean#L16-L17)):
for every bound function $G$, the imported Bombieri-Lang hypothesis for $G$
implies the finiteness input `w902384`. The proof fixes the field, the record
$P$, and $s$, $m$, $\varphi$ from that input. It packages the four elements
$a = ![1, P.x, P.y, s]$ into a cone $V$ and identifies the function field of
$V$ with $K$ by an equivalence $e$ sending the indeterminate values to
$1, P.x, P.y, s$. Generation of $K$ by $P.x$, $P.y$, $s$ makes $e$ bijective
and the images of the indeterminate values generate $K$ over $\mathbb{Q}$. The two
coordinates $t$ map under $e$ to $P.x$ and $P.y$, which form a transcendence
basis. Next the proof chooses one large natural $g$ meeting three eventual
conditions at once: $g$ is at least $V.M + m$, every indeterminate value is
algebraic over $\mathbb{Q}(P.x, P.y)$ with the required size control, and
every $\varphi_i$ satisfies the quotient size condition. The exceptional
polynomial is the product, over all nonzero integer bivariate polynomials of
bounded size at bound $G\,g$, of their conversions to rational bivariate
polynomials. It is nonzero: a zero product would give one factor vanishing
at $(P.x, P.y)$, the conversion lemma
([`aeval_integer_to_binary_polynomial`](../Edition/P/Arithmetic/R/RegularFormFinitenessViaBombieriLang.lean#L18-L26))
turns that into the integer polynomial itself vanishing there, and algebraic
independence of $P.x$, $P.y$ then forces that polynomial to be zero. For a
number field $F$, finiteness comes from a height bound. Northcott finiteness
bounds the set of triples whose coordinates have logarithmic height at most
$H_0 = G(g + [F:\mathbb{Q}])(1 + \log|\mathrm{discr}\,F|)[F:\mathbb{Q}]$.
A triple $p$ satisfying the relations and avoiding the exceptional
polynomial gives a point $x = (1, p)$ of $V$: the relations transfer through
dehomogenization at the first coordinate. Applying the Bombieri-Lang
hypothesis at $g$, the cone $V$, the coordinate choice picking out $P.x$ and
$P.y$, and the pulled-back $\varphi_i$ gives two outcomes. In the first, some
nonzero bounded integer polynomial vanishes at $(p_0, p_1)$. That polynomial
is one factor of the exceptional product, so the product would vanish at
$(p_0, p_1)$, against the assumption on $p$. In the second, a height
inequality holds. Multiplying by the positive degree $[F:\mathbb{Q}]$ clears the denominator in the height estimate. The coordinate bound then gives a logarithmic height
of at most $H_0$ for each coordinate of $p$. Every admissible triple therefore lies
in the finite Northcott set, which is `w902384` for this $F$.

**Dichotomy.** `w642079` (`05/P.M82456`, reading name
[`integral_dichotomy_from_basis_bounds`](../Edition/P/Arithmetic/I/IntegralFamiliesFromDualBasisBounds.lean#L140-L152))
has type `IntegralDichotomyFromDualBasisBounds`
([definition](../Edition/P/Arithmetic/R/RationalValueReductionStatements.lean#L22-L24)):
the derivation input, a regular dual basis existence statement, a trace dual
criterion, and differential basis properties together imply the dichotomy
`v209832`. The proof discards the derivation input. It applies the existence
statement at $x$ to get basis data $\mathcal B$ with $\mathcal B.t = x$ whose
scaled dual coefficients $\mathcal B.s\ a = x^{a_2} \mathcal B.\mathrm{dual}\ a_1$
are all regular differential coefficients
([`IntegralBasisData`](../Edition/P/Consequences/C/CurveDifferentialsAndTaylorDeterminants.lean#L17-L44)).
It then splits on whether the index type
$\mathcal B.\mathrm{Index2} = \sum_l \mathrm{Fin}(\mathcal B.d\ l - 1)$ is a
subsingleton. If it is,
[`exists_independent_integral_family`](../Edition/P/Arithmetic/I/IntegralFamiliesFromDualBasisBounds.lean#L117-L138)
gives the first alternative: a $k$-independent family of length
$[K:k(x)]$ containing $x$, integral over $k[x]$, with each
$\varphi_i / x$ integral over $k[x^{-1}]$. The family obtained by composing with the [index map](../Edition/P/Arithmetic/I/IntegralFamiliesFromDualBasisBounds.lean#L103-L115) sends $l = 0$ to
$x$, a nonzero index with $\mathcal B.d\ l = 1$ to the basis vector
$\mathcal B.\omega\ l$, and every other index to $1$. The subsingleton
hypothesis makes the index map injective. By [positivity away from zero](../Edition/P/Arithmetic/I/IntegralFamiliesFromDualBasisBounds.lean#L96-L101), two nonzero indices with
$\mathcal B.d\ l \ne 1$ would each give an element $(l, 0)$ of `Index2`, so
their first coordinates coincide. If `Index2` is not a subsingleton, two distinct indices $a, b$
give $\alpha = \mathcal B.s \circ ![a, b]$. Independence of $\alpha$ is the
first differential basis property composed with the injective map $![a, b]$.
The trace bound is the forward direction of the trace dual criterion at each
$\alpha_i$: regularity of $\alpha_i$ puts
$\alpha_i \cdot \mathrm{KaehlerDifferential.D}\ k\ K\ x$ in the local span at
every valuation containing $k$, which supplies the criterion's hypothesis.
The valuation bound $O.\mathrm{valuation}(x \alpha_i) < 1$ at valuations containing $k$ with
$x \notin O$ is
[`valuation_t_mul_regular_coeff_lt_one`](../Edition/P/Arithmetic/I/IntegralFamiliesFromDualBasisBounds.lean#L63-L89)
applied to the same regularity.

The three extracted hypotheses are supplied in `05/P.M48583` itself. Each one is a short composition. The applications above then consume them.

**Finiteness hypothesis.** [`pairing_arithmetic_input`](../Edition/P/Arithmetic/R/RationalPairingRadicalInputs.lean#L23-L24) has type `RegularFormsPointFiniteness`. Write $h$ for `certificate_search_and_atlas_bounds`. Its first component establishes totality of the certificate search. Applying `h.2` to `h.1` gives the atlas bounds for that search. The third component, `(h.2 h.1).2.2`, is the chart height statement used by `regular_forms_from_bombieri_lang`.

In the same way, `bombieri_lang_of_computable_bounds` obtains the atlas bounds from its computable estimates and passes the third component to `bombieri_lang_of_chart_height`. The atlas bounds theorem is cited by statement here.

**Derivation hypothesis.** [`pairing_extension_input`](../Edition/P/Arithmetic/R/RationalPairingRadicalInputs.lean#L26-L28) has type `LogDerivativeIntegralityUnderAlgebraicity`, the input `w306930`. It applies `padic_bound_from_log_deriv_control`, traced above, to one control statement.

That control statement is `algebraic_control_from_root_bounds` applied to three root estimates. They are the simple root bound, the separated root coefficient bound, and the nearest root critical point bound. Each proof is traced below.

**Simple root bound.** [`simple_root_log_derivative_bound`](../Edition/P/Vojta/S/SimpleRootLogDerivativeEstimate.lean#L61-L100) proves `valuationSubringPrinciple`
([definition](../Edition/P/Vojta/V/ValuationExtensionAndJacobianBounds.lean#L28-L31)).
Let $x$ be a root of $f$ with $x f'(x)\ne0$. Assume every weighted coefficient
$a_jx^j$ has valuation at most $v(xf'(x))$, and every coefficient ratio
$a_i/a_j$ has bounded logarithmic derivative. The conclusion is the same
boundedness for $x$, including the strict clause when $v(x)=1$.

The key identity is
[`root_log_derivative_eq_neg_sum`](../Edition/P/Vojta/S/SimpleRootLogDerivativeEstimate.lean#L24-L59):
$$Dx/x=-\sum_j \frac{D(a_j/a_k)}{a_j/a_k}\cdot\frac{a_jx^j}{xf'(x)}$$
for any nonzero coefficient $a_k$. Differentiating $f(x)=0$ gives
$f'(x)Dx+\sum_j Da_jx^j=0$
([`derivation_eval_eq`](../Edition/P/Vojta/S/SimpleRootLogDerivativeEstimate.lean#L15-L22)).
Writing each $Da_j$ through the ratio $a_j/a_k$ splits the sum in two. One
part is a multiple of $\sum_j a_jx^j=f(x)$, so it vanishes. The other part
is the displayed sum.

For the bound, choose $k$ with $v(a_k)$ maximal. Each weight
$a_jx^j/(xf'(x))$ then has valuation at most $1$ by hypothesis. Each ratio
factor also has valuation at most $1$. The ultrametric sum bound gives the
non-strict clause. For the strict clause, take $v(x)=1$. If
$v(a_j/a_k)=1$, the strict hypothesis makes the ratio factor small. If not,
maximality gives $v(a_j/a_k)<1$, and rewriting the weight as
$(a_j/a_k)(a_kx^k/(xf'(x)))(x^j/x^k)$ shows the weight is small instead.
Either way every term has valuation below $1$.

**Separated root coefficient bound.** [`separated_root_coeff_bound`](../Edition/P/Vojta/S/SeparatedRootCoefficientEstimates.lean#L52-L56) proves `valuationRootStatement`
([definition](../Edition/P/Vojta/V/ValuationExtensionAndJacobianBounds.lean#L33-L36)).
If $v(x)\le v(x-y)$ for every $y$ in a multiset $R$, then every weighted
coefficient of $(X-x)\prod_{y\in R}(X-y)$ has valuation at most
$v(x\prod_{y\in R}(x-y))$.

One linear factor is
[`weighted_coeff_mul_linear_le`](../Edition/P/Vojta/S/SeparatedRootCoefficientEstimates.lean#L17-L34).
If the weighted coefficients of $P$ are bounded by $c$, and $v(a),v(x)\le b$,
then those of $(X-a)P$ are bounded by $bc$. The coefficient in degree
$j+1$ is a difference of two terms. Each term is $x$ or $a$ times a weighted
coefficient of $P$, so the ultrametric bound applies.

Induction over $R$ is
[`weighted_coeff_prod_linear_le`](../Edition/P/Vojta/S/SeparatedRootCoefficientEstimates.lean#L36-L50).
Separation gives $v(y)\le v(x-y)$, since $y=x-(x-y)$ and $v(x)\le v(x-y)$.
So each factor $X-y$ multiplies the bound by $v(x-y)$. The final factor
$X-x$ multiplies it by $v(x)$. No characteristic or closedness hypothesis
is used.

**Nearest root critical point bound.** [`nearest_root_critical_point`](../Edition/P/Vojta/C/CriticalPointAtNearestRootDistance.lean#L120-L209) proves `ValuationSubringEstimate`
([definition](../Edition/P/Vojta/V/ValuationExtensionAndJacobianBounds.lean#L38-L41)).
In an algebraically closed field of characteristic zero, let $y_0\in R$ be a
nearest root to $x$, meaning $v(x-y_0)\le v(x-y)$ for all $y\in R$ and
$y_0\ne x$. Assume $O$ contains every rational. Then the derivative of
$(X-x)\prod_{y\in R}(X-y)$ has a zero $a$ with $v(x-a)=v(x-y_0)$.

Scale by $d=x-y_0$. Each ratio $e_y=d/(x-y)$ lies in $O$, and $e_{y_0}=1$.
Form $G=X\prod_{y\in R}(1+e_yX)$ over $O$. Substituting $x+dX$ into the
original polynomial gives a constant multiple of $G$
([composition identity](../Edition/P/Vojta/C/CriticalPointAtNearestRootDistance.lean#L145-L163)).
So a critical point of $G$ at valuation $1$ gives the required point
$a=x+dt$.

The residue polynomial of $G$ has degree at least two. The factor for $y_0$
contributes $1+X$, since $e_{y_0}=1$, and the leading $X$ contributes the
second degree
([degree bound](../Edition/P/Vojta/C/CriticalPointAtNearestRootDistance.lean#L104-L116)).
Rationals in $O$ make every nonzero natural a unit of $O$. Write $m$ for the degree of the residue polynomial. Its leading term survives differentiation, so the
coefficient of $G'$ in degree $m-1$ has valuation exactly $1$. Also $G'$ has constant
coefficient $1$ and all coefficients of valuation at most $1$.

A root $t$ of $G'$ with $v(t)=1$ comes from
[`exists_root_valuation_eq_one`](../Edition/P/Vojta/C/CriticalPointAtNearestRootDistance.lean#L43-L102).
If no root had valuation $1$, the coefficient bounds would force every root
to have valuation above $1$. Since the constant term is $1$, factoring over the roots would give
$G'= \prod(1-a^{-1}X)$ with each $v(a^{-1})<1$.
By [`prod_linear_coeffs_small`](../Edition/P/Vojta/C/CriticalPointAtNearestRootDistance.lean#L18-L41),
every higher coefficient would have valuation below $1$. That contradicts
the unit coefficient of $G'$. The chain rule for the composition identity
then gives the critical point $a=x+dt$, and $v(x-a)=v(d)=v(x-y_0)$.

**How the three estimates combine.** [`algebraic_control_from_root_bounds`](../Edition/P/Vojta/A/AlgebraicLogDerivativeControl.lean#L90-L185) (`P.M60172 84–179`) proves the control statement by strong induction on the degree $N$ of the minimal polynomial of $x$ over $K_0$. The three estimates are the hypotheses [`valuationSubringPrinciple`](../Edition/P/Vojta/V/ValuationExtensionAndJacobianBounds.lean#L28-L31), [`valuationRootStatement`](../Edition/P/Vojta/V/ValuationExtensionAndJacobianBounds.lean#L33-L36) and [`ValuationSubringEstimate`](../Edition/P/Vojta/V/ValuationExtensionAndJacobianBounds.lean#L38-L41). The case $x=0$ needs no candidates. Otherwise the minimal polynomial splits over the algebraically closed $M$ as $F=(X-x)\prod_{y\in R}(X-y)$, and $x\notin R$ because $F$ is separable.

1. **A separated root** ([lines 114–124](../Edition/P/Vojta/A/AlgebraicLogDerivativeControl.lean#L114-L124)). Suppose $v(x)\le v(x-y)$ for every other root $y$. The candidates are the ratios of nonzero coefficients of $F$, which lie in $K_0$. [`log_derivative_bound_separated_root`](../Edition/P/Vojta/A/AlgebraicLogDerivativeControl.lean#L27-L42) then applies the first estimate. Its hypothesis $x F'(x)\ne0$ holds because $F'(x)=\prod_{y\in R}(x-y)$ ([lines 23–25](../Edition/P/Vojta/A/AlgebraicLogDerivativeControl.lean#L23-L25)), and the second estimate supplies the coefficient comparison $v(c_jx^{j})\le v(xF'(x))$.
2. **A closer root** ([lines 125–141](../Edition/P/Vojta/A/AlgebraicLogDerivativeControl.lean#L125-L141)). Otherwise some root is closer to $x$ than $x$ is to $0$. Let $y_0$ be a nearest root. The third estimate gives a root $a$ of $F'$ with $v(x-a)=v(x-y_0)<v(x)$. Since $a$ is a root of the derivative of the minimal polynomial, its own minimal polynomial has degree below $N$, and so does that of every element of $K_0(a)$ ([lines 145–151](../Edition/P/Vojta/A/AlgebraicLogDerivativeControl.lean#L145-L151)). The induction hypothesis therefore gives candidates for $a$ and for each element of $K_0(a)$.
3. **Recentring at $a$** ([lines 153–161](../Edition/P/Vojta/A/AlgebraicLogDerivativeControl.lean#L153-L161)). The shifted polynomial $G(X)=F(X+a)=(X-(x-a))\prod_{y\in R}(X-(y-a))$ has coefficients in $K_0(a)$ ([`linear_prod_comp_add_const`](../Edition/P/Vojta/A/AlgebraicLogDerivativeControl.lean#L81-L88)). Its root $x-a$ is separated, because $v(x-a)=v(x-y_0)\le v(x-y)=v((x-a)-(y-a))$. The candidate set for $x$ is the set for $a$ together with the sets for the coefficient ratios of $G$. Step 1 then bounds the logarithmic derivative of $x-a$ ([lines 166–185](../Edition/P/Vojta/A/AlgebraicLogDerivativeControl.lean#L166-L185)).
4. **Back to $x$** ([`log_derivative_bound_of_close`](../Edition/P/Vojta/A/AlgebraicLogDerivativeControl.lean#L44-L68)). Write $Dx/x=\frac{D(x-a)}{x-a}\cdot\frac{x-a}{x}+\frac{Da}{a}\cdot\frac{a}{x}$. The first term has valuation below $1$ because $v(x-a)<v(x)$, and $v(a)=v(x)$, so the second has the valuation of $Da/a$. The ultrametric inequality gives both the bound and its strict form.

Ratios with a zero coefficient need no candidate, since $0$ is bounded ([`coeff_ratio_bound_of_mem_support`](../Edition/P/Vojta/A/AlgebraicLogDerivativeControl.lean#L70-L79)).

**Dichotomy hypothesis.** [`pairing_curve_input`](../Edition/P/Arithmetic/R/RationalPairingRadicalInputs.lean#L30-L34) has type `FunctionFieldIntegralDichotomy`. It applies `integral_dichotomy_from_basis_bounds`, traced above, to four inputs. The first is the derivation hypothesis just supplied, so the dichotomy proof receives it and discards it, as noted above.

The other three inputs all come from `trace_dual_denominator_bounds`. It feeds the regular dual basis construction, with the two-chart integral basis existence as the other argument. It also serves directly as the trace dual criterion. And it feeds the differential basis properties construction. The regular dual basis construction and the differential basis properties construction are traced next.

**The regular dual basis.** [`integral_basis_to_regular_dual_basis`](../Edition/P/Consequences/T/TwoChartRegularTraceDualBasis.lean#L63-L109) (`P.M35897 58–104`) proves the regular dual basis construction. For transcendental $t$, the two-chart existence statement gives basis data $\mathcal B$ with $\mathcal B.t=t$ and two expansions ([definition](../Edition/P/Consequences/C/CurveDifferentialsAndTaylorDeterminants.lean#L89-L93)). Every $f$ integral over $k[t]$ is $\sum_l c_l(t)\,\omega_l$, and every $f$ integral over $k[t^{-1}]$ is $\sum_l c_l(t^{-1})\,\omega_l/t^{d_l}$, with polynomials $c_l$. An index $(l,j)$ of `Index2` has $j<d_l-1$, so $j+2\le d_l$. It remains to show that each $s=t^j\,\mathrm{dual}_l$ is a regular differential coefficient.

1. **Two charts suffice** ([`regular_differential_of_two_charts`](../Edition/P/Consequences/T/TwoChartRegularTraceDualBasis.lean#L19-L37)). A valuation subring containing $k$ contains $t$ or $t^{-1}$. The Leibniz rule for the inverse gives $s\,dt=-(t^2s)\,d(t^{-1})$. So it is enough that $s\,dt$ is regular at every such subring containing $t$, and that $-(t^2s)\,d(t^{-1})$ is regular at every one containing $t^{-1}$.
2. **The finite chart** ([lines 73–86](../Edition/P/Consequences/T/TwoChartRegularTraceDualBasis.lean#L73-L86)). The trace dual criterion turns the first condition into $\mathrm{Tr}(sf)\in k[t]$ for every $f$ integral over $k[t]$. Its finiteness hypothesis comes from the basis $\omega$. Expanding $f$ and using $\mathrm{Tr}(\omega_{l'}\,\mathrm{dual}_l)=\delta_{l'l}$ gives $\mathrm{Tr}(t^j\,\mathrm{dual}_l\,f)=t^j c_l(t)$ ([`trace_basis_sum_mul_dual`](../Edition/P/Consequences/T/TwoChartRegularTraceDualBasis.lean#L39-L42)), which lies in $k[t]$.
3. **The reciprocal chart** ([lines 87–109](../Edition/P/Consequences/T/TwoChartRegularTraceDualBasis.lean#L87-L109)). Since $t^{-1}$ is transcendental and $k(t^{-1})=k(t)$ ([`adjoin_inv_eq_adjoin`](../Edition/P/Consequences/T/TwoChartRegularTraceDualBasis.lean#L44-L49)), the criterion applies to $t^{-1}$ with coefficient $-t^2s$. The same duality gives the trace $-t^{2+j}c_l(t^{-1})/t^{d_l}$. Writing $d_l=j+2+n$, this is $-c_l(t^{-1})\,t^{-n}$ ([`simplify_reciprocal_chart_coeff`](../Edition/P/Consequences/T/TwoChartRegularTraceDualBasis.lean#L54-L57)), which lies in $k[t^{-1}]$. This is where $j+2\le d_l$ is used.

**The differential basis properties.** [`differential_basis_of_trace_duality`](../Edition/P/Consequences/R/RegularDifferentialsFromTraceDuality.lean#L246-L267) (`P.M12838 241–262`) derives the five [differential basis properties](../Edition/P/Consequences/C/CurveDifferentialsAndTaylorDeterminants.lean#L101-L104) from the trace dual criterion, for any basis data $\mathcal B$ with parameter $t$. It is the converse of the construction just traced: there every $t^j\,\mathrm{dual}_l$ was shown regular, and here every regular coefficient is shown to be a combination of them.

1. **Bijectivity** ([`bijective_smul_d_parameter`](../Edition/P/Consequences/R/RegularDifferentialsFromTraceDuality.lean#L229-L241)). The map $s\mapsto s\,dt$ is injective because the derivation $D$ of $\mathcal B$ has $Dt=1$, so applying the map it induces on differentials recovers $s$. It is surjective because $K$ has transcendence degree $1$ over $k$ ([`trdeg_eq_one_of_finite_dimensional_adjoin3`](../Edition/P/Arithmetic/R/RegularDifferentialViaUniformizer.lean#L21-L27)), so the differentials have the single basis vector $dt$ over $K$ ([`exists_pair_det_eq_vanishingProduct`](../Edition/P/Arithmetic/D/DifferentialsRankOneOverCurve.lean#L32-L62)).
2. **Independence** ([`differential_coeffs_linearIndependent`](../Edition/P/Consequences/R/RegularDifferentialsFromTraceDuality.lean#L212-L227)). The powers of $t$ are independent over $k$ because $t$ is transcendental. The dual elements are independent over $k(t)$, since pairing a relation with $\omega_i$ under the trace isolates its $i$-th coefficient ([`trace_dual_linearIndependent`](../Edition/P/Consequences/R/RegularDifferentialsFromTraceDuality.lean#L21-L25)). So the products $t^j\,\mathrm{dual}_l$ are independent over $k$, and $\mathcal B.s$ is this family restricted along the injective map $(l,j)\mapsto(j,l)$.
3. **Regular coefficients lie in the span** ([`regular_coeff_mem_span`](../Edition/P/Consequences/R/RegularDifferentialsFromTraceDuality.lean#L181-L195)). Write $s=\sum_l \mathrm{Tr}(s\,\omega_l)\,\mathrm{dual}_l$ ([`sum_trace_smul_dual_eq`](../Edition/P/Consequences/R/RegularDifferentialsFromTraceDuality.lean#L31-L39)). For regular $s$, [`exists_trace_polynomial_degree_bound`](../Edition/P/Consequences/R/RegularDifferentialsFromTraceDuality.lean#L145-L178) shows that each trace is $p(t)$ for a polynomial $p$ with $p=0$ or $\deg p+2\le d_l$. On the finite chart, $\omega_l$ is integral over $k[t]$ because the multiplication table has polynomial entries ([`omega_is_integral`](../Edition/P/Consequences/R/RegularDifferentialsFromTraceDuality.lean#L55-L62)), so the criterion puts the trace in $k[t]$. On the reciprocal chart, $\omega_l/t^{d_l}$ is integral over $k[t^{-1}]$ by the degree condition on the table ([`scaled_basis_isIntegral_inv`](../Edition/P/Consequences/R/RegularDifferentialsFromTraceDuality.lean#L77-L97)). Since $-(t^2s)\,d(t^{-1})=s\,dt$ is regular, the criterion at $t^{-1}$ gives $t^{2-d_l}p(t)=q(t^{-1})$ for a polynomial $q$. Reversing $q$ and comparing degrees, which uses that $t$ is transcendental, gives $\deg p+2\le d_l$ ([`natDegree_add_two_le_of_inv_chart`](../Edition/P/Consequences/R/RegularDifferentialsFromTraceDuality.lean#L99-L120)). Each term $p_i\,t^i\,\mathrm{dual}_l$ then has $i<d_l-1$, so it is a multiple of $\mathcal B.s(l,i)$.
4. **The genus** ([lines 250–267](../Edition/P/Consequences/R/RegularDifferentialsFromTraceDuality.lean#L250-L267)). By surjectivity and step 3, every regular differential is $s\,dt$ for some $s$ in the span of $\mathcal B.s$. So the genus, the dimension of the regular differentials, is at most the size of `Index2`. When every $\mathcal B.s(a)$ is regular, the regular differentials are exactly the image of that span, and injectivity with step 2 gives equality.

**Valuation and exceptional conditions.** The condition `w534333 O`
([`IsNontrivialWithTranscendentalResidue`](../Edition/P/Arithmetic/R/RationalPolynomialBijectionReductions.lean#L40-L42),
`05/P.M89084:37`) says $O\ne\top$ and some $z$ has
$O.\mathrm{valuation}(p(z))=1$ for every nonzero $p\in\mathbb Q[X]$. Constant
polynomials make every nonzero rational a unit of $O$. A polynomial with
$p(z)=0$ would have valuation $0$, so $z$ is transcendental over
$\mathbb Q$, and no nonzero rational polynomial in $z$ falls into the maximal ideal.
The residue class of $z$ is therefore transcendental over $\mathbb Q$. The
condition `P.w317210 O m φ`
([`RegularAt2`](../Edition/P/Arithmetic/R/RationalPolynomialBijectionReductions.lean#L44-L45),
`05/P.M89084:39–40`) says $\varphi=c\cdot J(u,v)^m$ for some $u,v,c\in O$,
where $J(u,v)=P.D_1u\cdot P.D_2v-P.D_2u\cdot P.D_1v$ is the Jacobian of the
two derivations
([`jacobian4`](../Edition/P/Arithmetic/R/RationalPolynomialBijectionReductions.lean#L36)).
So $\varphi$ is an element of $O$ times the $m$-th power of a Jacobian of
two elements of $O$. The finiteness input asks for this at every $i$ and
every $O$ with `w534333 O`
([hypothesis](../Edition/P/Arithmetic/R/RationalPolynomialBijectionReductions.lean#L79-L81)).
In the cubic route the exponent is $m=3$, and $\varphi$ is the quotient
$A_1A_2B/((f-a)^2(f-b))$ evaluated at $P$
([`CubicCoverRegularity`](../Edition/P/Arithmetic/R/RationalPolynomialBijectionReductions.lean#L203-L206)).
The exceptional condition `w342071 f a b H`
([`CubeTwistFiniteness`](../Edition/P/Arithmetic/R/RationalPolynomialBijectionReductions.lean#L76-L77),
`05/P.M89084:71–72`) says that for each nonzero rational $c$, only finitely
many rational points $z$ with $H(z)\ne0$ satisfy $cs^3(f(z)-b)=f(z)-a$ for
some rational $s$. The case $s=0$ is the fiber $f(z)=a$. Away from that
fiber a solution must have $f(z)\ne b$, so $(f(z)-a)/(f(z)-b)=cs^3$. This is the finiteness
statement the final proof hands to the cube-twist obstruction field.

**The remaining structure fields.** The structure `w836271` has thirty
fields
([`RationalValuesReductionInputs`](../Edition/P/Arithmetic/R/RationalPolynomialBijectionReductions.lean#L236-L266)).
Three of them are the consumption fields named above. The instance
`w652370` fills all thirty by direct reference, with no proof inside the
instance itself
([`rational_values_reduction_inputs`](../Edition/P/Arithmetic/R/RationalPairingExclusionReduction.lean#L42-L72),
`05/P.M37896:37–67`). Most fields take a theorem of the same name. Four do
not: `taylor` takes `derivation_taylor_hom_exists`, `simple` takes
`monic_smooth_derivative_bezout`, `cover` takes
`generic_cubic_cover_exists`, and `independent` takes
`isCompositum_of_pair`. The remaining twenty-seven fields group by route.
Normalization and closedness: `monic_bijection_reduction`,
`local_root_approx`, `short_interval_approximation_bound`,
`rootless_specialization`, `surjectivity_to_closed`. The second-point route:
`wronskian_criterion3`, `generic_fiber_derivation`,
`separating_coeffs_of_wronskian`, `algebraic_residue_at_infinity`,
`intersection_rank_at_infinity`, `taylor`,
`second_point_from_intersection_rank`, `bounded_family_reduction2`. Good
fibers: `finite_singular_fibers`, `simple`,
`finite_exceptional_differential_fibers`, `good_fiber_reduction`. The
derivation frame and the cubic cover: `lift`,
`exists_uniformizer_with_algebraic_generation`, `vertical_expansion`,
`horizontal_expansion_reduction`, `cubic_cover_regularity_reduction`,
`cover`, `independent`. The cube twist: `curve_image_trichotomy`,
`cubic_substitution_rigidity`, `nonbijectivity_reduction`. Each field type
is a named `Prop` in the same module as the structure. The guide traces the
mathematical content of these fields in the two routes above. The proof
behind each named type stays cited by statement here.

**Shear and closedness at the start of the final proof.**
The guide proves the shear normalization and
states the closedness step. In the reading edition the final proof opens by
applying `monic_bijection_reduction` to the supposed bijection, then
`rootless_specialization`, then `surjectivity_to_closed` to get relative
algebraic closedness of $\mathbb Q(g)$ in the fraction field
([`RationalValuesReductionInputs.top`](../Edition/P/Arithmetic/R/RationalPolynomialBijectionReductions.lean#L268-L273),
`05/P.M89084:263–268`).
<!-- passage-translation:end -->

## Why rational injections are compatible

The remaining assertion fixes $U=$ `subspaceConstant` and $A=U(2,1,0)+U(3,1,0)$.
The binder `∀ A, A = c → …` in `05/Statements.FueterPolyaConjecture 272–277` restricts $A$ to this value.
Every odd $n>24+2A$ gives an injection. The preceding theorem then implies that its image misses a rational.

`05/P.M86231 150–158` and `05/P.M48583 31–42` supply the bound. `05/P.M32975 40–51` uses the sum to cover both three-term and four-term primitive zero sums without vanishing proper subsums.
`05/P.M15143 67–71` and `05/P.M15143 184–203` show why large exponents force the primitive coordinates of a collision to have absolute value at most one.
`05/P.M15143 295–331` and `05/P.M15143 340–360` finish the integer and rational reductions.
The [explicit theorem](../EntryPoints/project-03/FueterPolyaExplicit.lean#L16-L24) gives the same kind of injection for odd $n$ at least six iterations of $x\mapsto2^x$ starting at $421$.

### From the subspace constant to $|z|\le1$, then to rational injectivity

Let $U$ be the subspace constant assembled in `05/P.M86231`: the theorem `explicit_kappa40_bound` gives the uniform zero-sum radical bound for $U=\kappa_{40}(\ldots)$ (`05/P.M86231 156–158`,
[bound](../Edition/P/Roth/C/ComputableSubspaceTheoremAssembly.lean#L204-L209); this Edition module records both `project-03` and `project-05`, so it is the correct `project-05` reading for
`05/P.M86231`). Put $S=U(2,1,0)+U(3,1,0)$: in `05/P.M48583`, `importedSumOfTwoBounds A = A 2 1 0 + A 3 1 0` by `rfl`, the scalar is that sum applied to $U$, and `PrimitiveSumRadicalBound` for the
scalar follows from `primitive_radical_bound_of_uniform_zero_sum` in `05/P.M32975` ([assembly](../Edition/P/Arithmetic/R/RationalPairingRadicalInputs.lean#L36-L47), `05/P.M48583 31–42`). From here on
$A$ in `05/P.M15143` is this scalar $S$, and the hypothesis is $24+2A<n$ with $n$ odd — strict inequality, used at exactly one arithmetic step below.

`05/P.M32975` first specializes the uniform estimate. Given `UniformZeroSumRadicalBound A` (the $U$ input above), $2\le n$, $x:\mathrm{Fin}(n+1)\to\mathbb Z$ with $\sum x_i=0$, no nonempty proper
subsum vanishing, and $\gcd x=1$, it proves $|x_i|\le\exp(A\,n\,1\,0)\cdot(\prod_{p\mid\prod x_j}p)^{\binom n2+1}$ over $\mathbb R$
([entry](../Edition/P/Arithmetic/P/PrimitiveZeroSumRadicalEstimates.lean#L23-L39), `05/P.M32975 18–34`); the underlying radical estimate is applied as an input (`w658676` there), while the conversion
of the radical to the displayed prime product is proved. Two elementary lemmas are proved in the same module: $1\le\prod_{p\mid m}p$ (each factor prime, product positive) at `05/P.M32975 12–16`, and
$B\rho^k\le C\rho^4$ from $B\le C$, $0\le B$, $1\le\rho$, $k\le4$ at `05/P.M32975 36–38`. The combining theorem then covers both arities at once: tuples are indexed by $\mathrm{Fin}\,r$ with $r=3$ or
$r=4$ as the *length*, applying the entry lemma at $n=r-1\in\{2,3\}$ (so $\mathrm{Fin}(n+1)=\mathrm{Fin}\,r$), $\exp(U(2,1,0))$ and $\exp(U(3,1,0))$ are both $\le\exp S$ because the other summand is a
nonnegative natural cast to $\mathbb R$, and the radical exponents are $\binom22+1=2$ and $\binom32+1=4$, both $\le4$ against $\rho\ge1$
([combining](../Edition/P/Arithmetic/P/PrimitiveZeroSumRadicalEstimates.lean#L45-L56), `05/P.M32975 40–51`). The common conclusion is the usable form $|x_i|\le\exp(S)\cdot\mathrm{rad}(\prod x_j)^4$
for primitive zero-sum tuples of length $3$ or $4$ with no vanishing proper subsum. That is `PrimitiveSumRadicalBound S`.

Now `05/P.M15143` turns that bound into smallness. Its central theorem assumes $hT$ is that bound for the scalar $A$, $24+2A<n$ (strict), $r=3$ or $r=4$, $s_i\mid3$, $s_i\ne0$, $z_i\ne0$, $\sum_i
s_iz_i^n=0$, no nonempty proper subsum of the terms $s_iz_i^n$ vanishing, and no prime dividing every $z_i$; it concludes $|z_i|\le1$ for all $i$
([statement](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L72-L76), `05/P.M15143 67–71`). Primitivity first gives $\gcd_i(z_i^n)=1$: otherwise a prime divisor of the gcd divides every
$z_i^n$, hence every $z_i$ (`05/P.M15143 74–89`). Let $g=\gcd_i(s_iz_i^n)$. Since each $s_i\mid3$ and $\gcd_i(z_i^n)=1$, $g\mid\gcd_i(3z_i^n)=3$; also $g\ne0$ (terms are nonzero) and $g\ge0$ by
normalization, so $0<g\le3$ (`05/P.M15143 90–107`). Dividing by $g$ gives a primitive tuple $x_i=s_iz_i^n/g$ still summing to zero, still with no vanishing proper subsum, and with $\gcd x=1$
(`05/P.M15143 108–128`).

Suppose some $|z_i|>1$; at a maximal coordinate write $M=|z_{i_0}|$ as a real, so $M\ge2$ (`05/P.M15143 129–139`). The radical bound applied to $x$ at $i_0$ controls $|x_{i_0}|$. Its radical is at
most $3M^4$, not just at most $\prod|z_j|$: a prime dividing $\prod x_j$ divides some $s_jz_j^n$, so it divides $s_j$ (hence $3$) or $z_j$, whence the prime factors of $\prod x_j$ are among those of
$3\prod z_j$; that product of distinct primes divides $|3\prod z_j|\le3M^r\le3M^4$ since $M\ge1$ and $r\le4$ (`05/P.M15143 140–170`). Also $M^n\le3|x_{i_0}|$: from $s_{i_0}z_{i_0}^n=gx_{i_0}$ take
absolute values, $|s_{i_0}|M^n=g|x_{i_0}|$, with $|s_{i_0}|\ge1$ and $g\le3$ (`05/P.M15143 171–183`). Combining, with $\exp A\le4^A$ (from $e^1\le4$), $M^n\le3\exp(A)(3M^4)^4=243\exp(A)M^{16}\le243\cdot4^AM^{16}$
(`05/P.M15143 184–194`): the constants are $3\cdot3^4=243$ and $(M^4)^4=M^{16}$, exactly. In the other direction $n>24+2A$ in integers means $n\ge25+2A$, i.e. $n-16\ge9+2A$; with $M\ge2$,
$2^{9+2A}=512\cdot4^A\le M^{n-16}$, and multiplying by $M^{16}$ gives $512\cdot4^AM^{16}\le M^n$ (`05/P.M15143 195–201`). Since $512>243$ and $4^AM^{16}>0$, this is a contradiction; hence every
$|z_i|\le1$ (`05/P.M15143 202–203`). The strict hypothesis supplies the factor $512$ in Lean. The same comparison at $n=24+2A$ would give $256>243$. An exponent of $5$ on the radical would instead give the power $M^{20}$, so this comparison would no longer suffice at the stated threshold.

For the collision $a^n+3b^n=c^n+3e^n$ the proper-subsum hypotheses are discharged arithmetically. For three nonzero terms summing to zero, no nonempty proper subsum vanishes (a singleton subsum is a
term; a two-term subsum is minus the third) (`05/P.M15143 30–45`), and for four terms one additionally needs the three pair sums $y_0+y_1$, $y_0+y_2$, $y_0+y_3$ nonzero (`05/P.M15143 47–65`). The
primitive collision theorem assumes in addition: $n$ odd, $24+2A<n$, and no prime dividing all of $a,b,c,e$; it concludes $a=c\wedge b=e$ (`05/P.M15143 211–214`). Oddness gives injectivity of
$t\mapsto t^n$ at the start, settling $a=c$ or $b=e$ immediately (`05/P.M15143 215–224`). Two nondegeneracy facts exclude the remaining coincidences: $a^n+3b^n\ne0$ and $a^n\ne3e^n$, for otherwise the
proved $3$-adic lemma — $x^n=3y^n$ with $2\le n$ forces $y=0$, by $\mathrm{padicValNat}_3$ modulo $n$ (`05/P.M15143 16–28`) — gives $b=e=0$ or $e=b=0$, forcing $a=c$ anyway (`05/P.M15143 226–239`).

Case split on which of $a,b,c,e$ vanish. If exactly one vanishes, the collision is a three-term relation $s\cdot z^n$ sum zero — e.g. $a=0$ gives $3b^n-c^n-3e^n=0$ with $z=(b,c,e)$, $s=(3,-1,-3)$; the
other three cases use $s=(1,-1,-3)$, $(1,3,-3)$, $(1,3,-1)$ respectively — and the three-term wrapper (`05/P.M15143 205–209`) gives $|b|,|c|,|e|\le1$ etc. (`05/P.M15143 241–282`). If none vanish it is
the four-term relation $a^n+3b^n-c^n-3e^n=0$ with $s=(1,3,-1,-3)$; the pair-sum conditions are exactly the two nondegeneracy facts and $a^n\ne c^n$ (from $a\ne c$ and odd injectivity), so the
four-term lemma applies (`05/P.M15143 283–294`). In all cases $|a|,|b|,|c|,|e|\le1$, and for odd $n$ each satisfies $t^n=t$ (`05/P.M15143 8–14`, by $t\in\{-1,0,1\}$); the equation is then $a+3b=c+3e$
with all entries in $[-1,1]$, so $a-c=3(e-b)$ forces $a=c$ by `omega`, contradicting the case assumption (`05/P.M15143 295–300`).

Removing primitivity is the integer theorem: extract $G=\gcd(a,b,c,e)$ (`Finset.extract_gcd`), trivial if all four are zero; otherwise $G\ne0$, write $a=Gw_0$ etc., cancel $G^n\ne0$ for a primitive
collision, note no prime divides all $w_i$ (it would divide $\gcd w=1$), apply the primitive theorem, and multiply back by $G$ (`05/P.M15143 302–331`). Rational injectivity is then denominator
clearing: fix $D=u.\mathrm{den}\cdot v.\mathrm{den}\cdot u'.\mathrm{den}\cdot v'.\mathrm{den}\ne0$ in $\mathbb Z$; each denominator divides $D$, so $uD$, $vD$, $u'D$, $v'D$ are integers a, b, c, e
(proved lemma `05/P.M15143 333–338`); the rational collision multiplied by $D^n$ is the integer collision $a^n+3b^n=c^n+3e^n$ (`linear_combination (D:ℚ)^n*h`), the integer theorem gives $a=c$, $b=e$,
and cancelling $D\ne0$ in $\mathbb Q$ gives $(u,v)=(u',v')$ (`05/P.M15143 340–360`, [reading](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L345-L365)). So $x^n+3y^n$ is injective on
$\mathbb Q^2$ for every odd $n>24+2S$. The separate argument above rules out a bijection by finding a missed rational.

`05/P.M15143` uses `PrimitiveSumRadicalBound` and proves the $3$-adic lemma, both subsum lemmas, denominator clearing and the collision cases. The preceding step in `05/P.M32975` combines the three-term and four-term estimates (the tuples have length $n+1$ for $n=2,3$). It uses the uniform bound from `05/P.M86231` together with `radical_estimate_of_explicit_constant`, `primitive_integer_height_radical_bounds` and `primitive_pair_input`.

The [recursive constant comparison](../EntryPoints/project-05/FueterPolyaConjectureB.lean#L178-L188) illustrates the work needed to transport these bounds into the public definitions.
For the final collision on the quadrant, use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics) with the indicated archive present.

```sh
python3 scripts/inventory.py --copies project-07 P.M68029
python3 scripts/inventory.py --read . project-07 P.M68029 | cat -n | sed -n '19,87p'
```
