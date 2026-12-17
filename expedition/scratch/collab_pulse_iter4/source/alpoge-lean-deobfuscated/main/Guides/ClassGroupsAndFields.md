# Counting number fields by their ramified primes

The organizing question is **how many degree-$d$ fields can have all their discriminant primes in a prescribed set?** One bound for that question feeds four others. Class-group torsion enters through adjoining roots, with an extra count for how many ideal classes could lead to the same extension.

This guide follows the Alpöge–Anonymous–Claude project 11 source. The [reading edition](../EntryPoints/project-11/ClassGroupsAndFields.lean#L60-L67) pairs two results with different parameter ranges. The discussion traces their proof text without a fresh build or independent verification of the estimates.

## Two sets of quantifiers

`Statements.ClassGroupsAndFields 30–39` counts finite-degree **subfields of a fixed algebraic closure** of $\mathbb Q$. Distinct conjugate subfields can therefore be counted separately. `AtMost` includes both finiteness and a real upper bound on the cardinality. Put $\Delta_K=|\operatorname{disc}K|$ and $\varepsilon=1/(g+1)$.

| Objects counted | Bound apart from the constant |
| --- | --- |
| Degree-$d$ fields with every prime dividing $\Delta_K$ dividing $m$ | $m^\varepsilon$ |
| Degree-$d$ fields with $\Delta_K=D$ | $D^\varepsilon$ |
| Degree-$d$ fields with $\Delta_K\le X$ | $X^{1+\varepsilon}$ |
| Same discriminant cutoff, every nonzero permutation index at least $a$ | $X^{1/a+\varepsilon}$ |
| Classes $c$ with $c^\ell=1$ in one field $K$ of degree $d$ | $\Delta_K^\varepsilon$ |

Here $m,D,a,\ell$ are positive integers and $X\ge1$. In the last row $\ell$ need not be prime. The field in this row can be any number field of the stated degree.

Let $T_0(u)=u$ and $T_{j+1}(u)=2^{T_j(u)}$ (`Statements.ClassGroupsAndFields 14–16`).

* **Five iterations.** The first four rows use $C(d,g)=T_5(2^{7(d+4)^4}(g+1)^6)$. The last uses $C((d+1)\ell,g)$. The parameter $g$ is independent of $d$ and $\ell$ (`Statements.ClassGroupsAndFields 104–120` and `Statements.ClassGroupsAndFields 129–138`).
* **Six iterations.** All rows use $T_6((g+2)^{27})$ with $d\le g$ and, for the last row, $\ell\le g$ (`Statements.ClassGroupsAndFields 53–68` and `Statements.ClassGroupsAndFields 80–96`).

Both proofs in `P.M24334 6–9` feed `w865362` into different assemblies. The six-iteration argument has its own uniform estimates in `P.M62208 152–161` and `P.M06132 78–96`. The next two sections follow the five-iteration path in `P.M76920 25–51`. [The six-iteration path](#the-six-iteration-path) traces the uniform argument.

## Encode a field by a tuple of generators

Start with the extra condition $\Delta_K\le M$ for an integer $M\ge m$. The intermediate target in `P.M23269 11–13` is a constant times $M^\varepsilon$. The degree-zero family is empty. For $d\ge1$, `P.M15351 84–122` takes $N=d^d$, the number of **all functions** $\pi$ from a $d$-element set to itself.

The generator theorem used here (`P.M41202 11–17`) supplies a tuple $(\alpha_\pi)_\pi$ generating the field. Each entry is zero or has an image in $\mathbb C$ equal to the first coordinate $z_0$ of a specially constrained vector $z$. `P.M50007 11–24` records why such vectors are much more restrictive than arbitrary small algebraic integers.

* $z_0$ is a nonzero algebraic integer. The entries of $z$ run through exactly its conjugates as a set.
* On every fiber of $\pi$ the entries sum to zero. If applying a rational polynomial coordinatewise preserves the fiber sums and integrality at the first coordinate but strictly reduces the norm, the new first coordinate must vanish.
* For a prime $q\nmid m$, integrality of $R(z_0)^{k+1}/q$ implies integrality of $R(z_0)/q$ for every rational polynomial $R$ and $k\ge0$. The discriminant hypothesis supplies this condition through `P.M50007 31–32`.

The tuple determines the embedded subfield because the entries generate it (`P.M15351 123–139`). The hard input is now a **one-coordinate count**. Above a threshold $J_0$, for $m\le \exp(J)$ and $\|z\|\le \exp(cJ)$, a finite set of possible nonzero first coordinates for a fixed $\pi$ has size at most $\exp(J/(e+1))$, where $e$ is an adjustable integer parameter (`P.M41202 19–24`). `P.M41854 93–123` passes to minimal polynomials grouped by degree. `P.M41854 152–164` charges up to $d$ roots per polynomial and absorbs the number of degree choices. The bound for each degree uses a separate estimate on coefficient vectors.

Here is how the proof avoids losing a factor $N$ in the exponent. Choose $e+1=N(g+1)$, set $k=J_0(d-1,c,e)$ and $J=\max(k,1+\log M)$. Reinsert the possible zero in each coordinate and multiply. For every finite collection of the fields, its cardinality is at most

$$
\left(1+\exp\frac{J}{N(g+1)}\right)^N
\le 2^N 3^{k+1} M^{1/(g+1)}.
$$

The first inequality comes from the tuple injection and the Cartesian product of the finite coordinate images. The second uses $J\le k+1+\log M$. See `P.M15351 25–31` and `P.M15351 140–185`.

### The constrained vectors and the one-coordinate count

The two interfaces just used are definitions stating what must be supplied, not theorems proved in their own modules.
In `P.M50007`, the fibre-sum predicate says that, for every value $a$ of $\pi$, the sum of the entries $z_b$ over $\pi
b=a$ is $0$ ([fibre sums](../Edition/P/ExplicitBounds/M/MinimalVectorDefinitions.lean#L17-L18), `P.M50007 11–12`). The
radical-integrality predicate says that, for every rational polynomial $R$, every prime $q\nmid m$ and every $k\ge0$,
integrality of $(R(z_0))^{k+1}/q$ over $\mathbb Z$ implies integrality of $R(z_0)/q$ ([radical
integrality](../Edition/P/ExplicitBounds/M/MinimalVectorDefinitions.lean#L20-L21), `P.M50007 14–15`).

A constrained vector is a structure with six fields ([the six
fields](../Edition/P/ExplicitBounds/M/MinimalVectorDefinitions.lean#L23-L30), `P.M50007 17–24`):

* `integral`: $z_0$ is integral over $\mathbb Z$;
* `conjugate`: for every complex $x$, $x$ is a root of $\operatorname{minpoly}_{\mathbb Q}(z_0)$ if and only if
  $x=z_b$ for some $b$, so the entries are, as a set, exactly the conjugates;
* `fibre`: the fibre sums of $z$ vanish;
* `ne`: $z_0\ne0$;
* `least`: for every $R\in\mathbb Q[X]$, if $R(z_0)$ is integral, if every fibre sum of $(R(z_b))_b$ is $0$, and if
  the strict inequality $\|(R(z_b))_b\|<\|z\|$ holds, then $R(z_0)=0$;
* `radical`: the radical-integrality predicate at $m$ for $z_0$.

Thus a norm-reducing rational polynomial transformation cannot leave a nonzero integral first coordinate with zero
fibre sums.

Two further definitions in the same module are also only stated as inputs. The first transfers radical integrality
through finite places: from the radical hypothesis at $\tau x$, $q$ prime with $q\nmid m$, and $w(q\cdot R(x))<1$ at
every finite place $w$ with $w(q)<1$, it concludes $w(R(x))\le1$ (with $\le$, not $<$), at such places ([place
transfer](../Edition/P/ExplicitBounds/M/MinimalVectorDefinitions.lean#L32-L35), `P.M50007 26–29`). The second is the
discriminant-side interface: if every prime $p$ with $(p:\mathbb Z)\mid\operatorname{disc}K$ divides $m$, then radical
integrality at $m$ holds for every $\sigma x$ ([discriminant-to-radical
interface](../Edition/P/ExplicitBounds/M/MinimalVectorDefinitions.lean#L37-L38), `P.M50007 31–32`). It is this stated
implication, assumed as a hypothesis in the later assembly, whose conclusion is quantified only over primes $q\nmid
m$.

The generator interface `P.M41202 11–17` is likewise a definition ([bounded
generation](../Edition/P/ExplicitBounds/F/FieldGenerationCountingHypotheses.lean#L18-L24)). Assuming radical
integrality for every $x$, it asks for $\alpha$ indexed by all maps $\pi$, with $\operatorname{adjoin}_{\mathbb
Q}(\operatorname{range}\alpha)=\top$ inside $K$, and with each $\alpha_\pi$ either $0$ or the first coordinate $z_0$
of a constrained vector $z$ satisfying the non-strict bound $\|z\|\le\exp(c(n)(1+\log|\operatorname{disc}K|))$ and the
equality $z_0=\sigma(\alpha_\pi)$.

The one-coordinate-count interface `P.M41202 19–24` is the definition ([bounded generator
count](../Edition/P/ExplicitBounds/F/FieldGenerationCountingHypotheses.lean#L26-L31)). For fixed $n,c,g,\pi$ and $J$
with $(J_0(n,c,g):\mathbb R)\le J$, given $0<m$, $(m:\mathbb R)\le\exp J$, and a finite set $T$ every element of which
is $z_0$ for a constrained vector with $\|z\|\le\exp(cJ)$, it concludes $(T.\mathrm{card}:\mathbb R)\le\exp(J/(g+1))$.
The proposed implication from the discriminant interface, bounded generation and this count to the cutoff count is
itself only a definition in `P.M41202 31–32` ([stated
implication](../Edition/P/ExplicitBounds/F/FieldGenerationCountingHypotheses.lean#L38-L39)), with recursive constant
$2^{d^d}3^{J_0(d-1,c(d-1),d^d(g+1)-1)+1}$ ([recursive
constant](../Edition/P/ExplicitBounds/F/FieldGenerationCountingHypotheses.lean#L35-L36), `P.M41202 28–29`). `P.M15351`
proves that implication; see the next subsection.

For the five-iteration proof, `P.M41854` proves the one-coordinate count from four further hypotheses. Its statement
type is $(\text{coefficient bound})\to(\text{linear-form control})\to (\text{minimal-polynomial
rigidity})\to(\text{rigid-point count})\to (\text{bounded generator count})$ at threshold
$T_4\!\left(10^7(2^{(n+4)^4}(c+g+1))^6\right)$ ([parameterized reduction
type](../Edition/P/ExplicitBounds/E/ExplicitTowerConstants.lean#L23-L27), `P.M81583 15–19`). The coefficient-bound
hypothesis bounds the degree by $n+1$ and each coefficient by $\exp((n+1)(L+1))$ when $\|z\|\le\exp L$, $L\ge0$
([coefficient bound](../Edition/P/Vojta/M/MinimalPolynomialCoefficientRigidity.lean#L31-L33), `P.M83433 25–27`). The
linear-form hypothesis supplies, for $d\le g$, a family $\xi$ with $d+\mathrm{card}\,\Phi\le2^{(g+3)^4}$ satisfying
`ControlsLinearForms` ([linear-form
control](../Edition/P/ExplicitBounds/T/TowerCountingReductionFramework.lean#L76-L78), `P.M62208 70–72`). The rigidity
hypothesis concludes rigidity of the coefficient vector under $n<B$, the strict inequality $(B^2)!\,B^B<c$, control of
the linear forms, the constrained-vector hypothesis and $\deg\operatorname{minpoly}(z_0)=d$ ([minimal-polynomial
rigidity](../Edition/P/ExplicitBounds/T/TowerCountingReductionFramework.lean#L90-L95), `P.M62208 84–89`). The
rigid-point hypothesis concludes $(T.\mathrm{card}:\mathbb R)\le\exp(J/a)$ from
$\mathrm{card}\,\sigma+\mathrm{card}\,\Phi\le a$, `Bounded2` at $2^a$, $c\le T_2(a)$, $0<M$, $(M:\mathbb R)\le\exp J$,
$(T_4(10^7a^6):\mathbb N)\le J$, and rigidity plus height $\exp(aJ)$ for every point ([rigid-point
count](../Edition/P/ExplicitBounds/T/TowerCountingReductionFramework.lean#L52-L57), `P.M62208 46–51`). The proof
introduces these four inputs in that order ([introduction of the
inputs](../Edition/P/ExplicitBounds/P/ParameterizedMinimalElementCounting.lean#L57-L61), `P.M41854 52–56`).

Three lemmas proved inside `P.M41854` prepare the arithmetic. First, $y\le T_h(y)$ for all $h,y$ ([tower above its
argument](../Edition/P/ExplicitBounds/P/ParameterizedMinimalElementCounting.lean#L17-L20), `P.M41854 12–15`). Second,
if $2^{x+3}\le a$ then $(T_2(x)^2)!\,T_2(x)^{T_2(x)}+1\le T_2(a)$ ([factorial
bound](../Edition/P/ExplicitBounds/P/ParameterizedMinimalElementCounting.lean#L22-L39), `P.M41854 17–34`). Third, if
$4(g+1)\le a$, $k\cdot2(g+1)\le a$ and $(a:\mathbb R)\le J$, then $(k:\mathbb R)\exp(2J/a)\le\exp(J/(g+1))$
([absorption lemma](../Edition/P/ExplicitBounds/P/ParameterizedMinimalElementCounting.lean#L41-L53), `P.M41854 36–48`).

The main proof unfolds the threshold, then introduces $a_0=2^{(n+4)^4}$, $a=a_0(c+g+1)$ and $B=T_2((n+4)^2)$ by
generalization. The displayed consequences are $(n+4)^2+3\le(n+4)^4$ and $(n+1)(n+2)\cdot2\le(n+4)^4$ (proved there,
not imported), $n<B$, $(n+1)(c+1)\le a$, $4(g+1)\le a$ and $(n+1)(n+2)\cdot2(g+1)\le a$ ([choice of $a$ and
$B$](../Edition/P/ExplicitBounds/P/ParameterizedMinimalElementCounting.lean#L62-L82), `P.M41854 57–77`). It also
derives $(T_2(a):\mathbb R)\le J$, $(a:\mathbb R)\le J$ and $1\le J$, hence $0\le J$ ([threshold
consequences](../Edition/P/ExplicitBounds/P/ParameterizedMinimalElementCounting.lean#L83-L90), `P.M41854 78–85`), and
$((m(B^2)!:\mathbb N):\mathbb R)\le\exp(2J)$ ([factorial modulus
bound](../Edition/P/ExplicitBounds/P/ParameterizedMinimalElementCounting.lean#L91-L97), `P.M41854 86–92`).

Now fix the finite set $T$ of first coordinates. Let $\mathcal P=T.\mathrm{image}(\operatorname{minpoly}_{\mathbb
Q})$. For every $p\in\mathcal P$, the proof records: $p$ is monic; $\deg p\le n+1$; the numerator of each coefficient
satisfies $\mathrm{num}(p_i)=p_i$ as rationals and $|\mathrm{num}(p_i)|\le\exp((n+1)(cJ+1))$; and some constrained $z$
has $\operatorname{minpoly}_{\mathbb Q}(z_0)=p$ ([polynomials from first
coordinates](../Edition/P/ExplicitBounds/P/ParameterizedMinimalElementCounting.lean#L98-L110), `P.M41854 93–105`).
Monicity is `minpoly.monic` applied to integrality of $z_0$; the degree and coefficient bounds are exactly the first
hypothesized input at $L=cJ$.

Group $\mathcal P$ by degree. For each $d\le n+1$, a monic degree-$d$ polynomial is determined by its first $d$
coefficients, because the result in `P.M68020 11–17` proves that two monic rational polynomials of the same natDegree
agreeing below that degree are equal ([monic
determination](../Edition/P/ExplicitBounds/M/MonicPolynomialAndRootCounting.lean#L16-L22)). Hence
$p\mapsto(i\in\mathrm{Fin}\,d\mapsto\mathrm{num}(p_i))$ is injective on the degree-$d$ part. The proof then applies
the rigid-point hypothesis with parameter $2J$ (coordinate height at most $\exp(2aJ)$), modulus $m(B^2)!$, variables $\mathrm{Fin}\,d$ and family $\xi$. The
coefficient estimate needed there is $(n+1)(cJ+1)\le(n+1)((c+1)J)\le a(2J)$, and rigidity is the third hypothesized
input converted at the coefficient vector, with rigidity parameter $c'=(B^2)!\,B^B+1$ forced by `Nat.lt_succ_self` ([per-degree
bound](../Edition/P/ExplicitBounds/P/ParameterizedMinimalElementCounting.lean#L111-L142), `P.M41854 106–137`). The
conclusion, for every $d\le n+1$, is $((\mathcal P_d.\mathrm{card}):\mathbb R)\le\exp(2J/a)$.

It remains to charge roots and degree choices. Every $t\in T$ is a complex root of its minimal polynomial, so $T$ is
contained in the union over $p\in\mathcal P$ of the distinct complex roots of $p$ ([root
covering](../Edition/P/ExplicitBounds/P/ParameterizedMinimalElementCounting.lean#L143-L148), `P.M41854 138–143`). The
result in `P.M68020 19–20` bounds those roots by $\deg p\le n+1$ (proved, not hypothesized) ([root
count](../Edition/P/ExplicitBounds/M/MonicPolynomialAndRootCounting.lean#L24-L25)), giving $T.\mathrm{card}\le\mathcal
P.\mathrm{card}\cdot(n+1)$ ([roots per
polynomial](../Edition/P/ExplicitBounds/P/ParameterizedMinimalElementCounting.lean#L149-L153), `P.M41854 144–148`).
Summing over the $n+2$ possible degrees $0,\dots,n+1$ gives $(\mathcal P.\mathrm{card}:\mathbb R)\le(n+2)\exp(2J/a)$
([degree choices](../Edition/P/ExplicitBounds/P/ParameterizedMinimalElementCounting.lean#L154-L163), `P.M41854 149–158`). Therefore $(T.\mathrm{card}:\mathbb R)\le((n+1)(n+2):\mathbb R)\exp(2J/a) \le\exp(J/(g+1))$, the last step
being the absorption lemma with $k=(n+1)(n+2)$ and the hypotheses $4(g+1)\le a$, $(n+1)(n+2)\cdot2(g+1)\le a$ and
$(a:\mathbb R)\le J$ ([final absorption in
`P.M41854`](../Edition/P/ExplicitBounds/P/ParameterizedMinimalElementCounting.lean#L164-L169), `P.M41854 159–164`).

### From the one-coordinate count to the $M^{1/(g+1)}$ cutoff count

`P.M15351` proves the implication stated in `P.M41202 31–32`: after introducing $c$, $J_0$ and the three inputs named
`discriminant`, `generated` and `count`, its theorem is exactly the cutoff statement for the recursive constant
([statement of the implication](../Edition/P/ExplicitBounds/F/FieldGenerationCountingHypotheses.lean#L38-L39),
`P.M41202 31–32`; [proof introduction](../Edition/P/ExplicitBounds/C/CoreFieldCountFromGenerators.lean#L73-L75),
`P.M15351 68–70`). The target predicate is the one in `P.M23269 11–13`: for $0<m\le M$, the set of fields of degree
$d$ with $|\operatorname{disc}K|\le M$ and every prime divisor of the discriminant dividing $m$ is finite with
cardinality at most $C(d,g)M^{1/(g+1)}$ ([cutoff
target](../Edition/P/Arithmetic/D/DiscriminantAndTorsionCountingBounds.lean#L17-L19), `P.M23269 11–13`). Thus
`P.M15351` is a proved conditional reduction: the discriminant, generation and one-coordinate-count inputs are
hypotheses, while the tuple injection, the product over coordinates and the final exponential estimate are proved in
the module.

For $d=0$ the family is empty. Extensionality reduces membership to $\operatorname{finrank}_{\mathbb Q}K=0$,
contradicted by `Module.finrank_pos`; the empty set is finite, its cardinality is $0$, and positivity discharges $0\le
C\cdot M^{1/(g+1)}$ ([degree zero](../Edition/P/ExplicitBounds/C/CoreFieldCountFromGenerators.lean#L77-L88), `P.M15351 72–83`). Henceforth write the degree as $d=n+1$. Put
$N=\mathrm{card}(\mathrm{Fin}(n+1)\to\mathrm{Fin}(n+1))=(n+1)^{n+1}=d^d$, with $0<N$; the cardinality identity is the
proved lemma at `P.M15351 12–13` ([cardinality of the index
maps](../Edition/P/ExplicitBounds/C/CoreFieldCountFromGenerators.lean#L17-L18)). Set $e=N(g+1)-1$, so $(e:\mathbb
R)+1=N(g+1)$, proved from $0<N$ by `Nat.sub_add_cancel` ([succession
$e+1=N(g+1)$](../Edition/P/ExplicitBounds/C/CoreFieldCountFromGenerators.lean#L20-L24), `P.M15351 15–19`), and set
$k=J_0(n,c(n),e)$ ([choice of $N,e,k$](../Edition/P/ExplicitBounds/C/CoreFieldCountFromGenerators.lean#L89-L95),
`P.M15351 84–90`). Finally set $J=\max(k,1+\log M)$. Since $0<m\le M$, one has $(1:\mathbb R)\le M$, $0\le\log M$ and
$(m:\mathbb R)\le\exp J$, the last by $m\le M=\exp(\log M)\le\exp J$ ([choice of
$J$](../Edition/P/ExplicitBounds/C/CoreFieldCountFromGenerators.lean#L96-L106), `P.M15351 91–101`).

The generation hypothesis is first rescaled from $\log|\operatorname{disc}K|$ to $J$. For $K$ in the cutoff family,
the discriminant input supplies radical integrality for every element for the chosen embedding, because every prime
dividing $\operatorname{disc}K$ divides $m$; the generation input then gives $\alpha$ and constrained vectors. Their
bound $\|z\|\le\exp(c(n)(1+\log|\operatorname{disc}K|))$ is converted, in the non-strict direction printed in Lean, to
$\|z\|\le\exp(c(n)J)$, since $|\operatorname{disc}K|\le M$ gives $\log|\operatorname{disc}K|\le\log M$ and $1+\log
M\le J$ ([rescaled generators](../Edition/P/ExplicitBounds/C/CoreFieldCountFromGenerators.lean#L107-L126), `P.M15351 102–121`).

Choose such an $\alpha^K$ for every $K$ in the family and form the tuple $\pi\mapsto\sigma_K(\alpha^K_\pi)$, where
$\sigma_K$ is the fixed embedding into $\mathbb C$ (zero off the family, by the `if` in the definition). If two tuples
agree in $\mathbb C$, they agree after coercion to $\overline{\mathbb Q}$ by injectivity of the embedding; both
underlying subfields are then the adjoin of the range of their $\alpha$'s, hence equal. This is the injectivity of
`tuple` on the family ([tuple determines the
subfield](../Edition/P/ExplicitBounds/C/CoreFieldCountFromGenerators.lean#L127-L145), `P.M15351 122–139`).

For a finite subfamily $t$, erase $0$ from each coordinate image to get $T_\pi$. Applying the one-coordinate-count
hypothesis with $g$ instantiated by $e$, with $(k:\mathbb R)=J_0(n,c(n),e)\le J$, with $0<m$ and $m\le\exp J$, gives
$((T_\pi).\mathrm{card}:\mathbb R)\le\exp(J/(e+1))$: a nonzero coordinate is $z_0$ for the rescaled constrained
vector, while the zero alternative ($\alpha_\pi=0$, hence its embedding is $0$) contradicts membership in the erased
set $T_\pi$ ([one coordinate](../Edition/P/ExplicitBounds/C/CoreFieldCountFromGenerators.lean#L146-L161), `P.M15351 140–155`). Reinserting $0$ coordinatewise, $t.\mathrm{image}(\mathrm{tuple})$ lies in $\prod_\pi(\{0\}\cup T_\pi)$.
Injectivity gives $t.\mathrm{card}=(t.\mathrm{image}(\mathrm{tuple})).\mathrm{card}$. Containment in the product gives an upper bound on this common cardinality. The lemma `Finset.card_insert_le` bounds each factor by
$(T_\pi.\mathrm{card}:\mathbb R)+1\le\exp(J/(e+1))+1$. The product over the $N$ maps $\pi$ is
$(\exp(J/(e+1))+1)^N$ ([Cartesian product](../Edition/P/ExplicitBounds/C/CoreFieldCountFromGenerators.lean#L162-L184),
`P.M15351 156–178`).

It remains to bound this last quantity without paying $N$ in the exponent. From $J=\max(k,1+\log M)$ one gets $0\le J$
and $J\le k+1+\log M$ by `max_le` (using $k\ge0$ and $\log M\ge0$ as reals). Rewriting $(e:\mathbb R)+1$ as $N(g+1)$
and rewriting the recursive constant at $d=n+1$ as $2^{(n+1)^{n+1}}3^{J_0(n,c(n),(n+1)^{n+1}(g+1)-1)+1}$ ([constant
identity](../Edition/P/ExplicitBounds/C/CoreFieldCountFromGenerators.lean#L64-L69), `P.M15351 59–64`) aligns the goal
with the scalar lemma below ([closing
rewrites](../Edition/P/ExplicitBounds/C/CoreFieldCountFromGenerators.lean#L185-L191), `P.M15351 179–185`).

The scalar lemma is proved in the same module: if $0<N$, $1\le M$, $0\le J$ and $J\le k+1+\log M$, then
$(\exp(J/(N(g+1)))+1)^N\le2^N3^{k+1}M^{1/(g+1)}$ ([scalar lemma
statement](../Edition/P/ExplicitBounds/C/CoreFieldCountFromGenerators.lean#L30-L37), `P.M15351 25–32`). Since
$1\le\exp(J/(N(g+1)))$, the base is at most twice the exponential. Raising to the $N$th power gives
$(2\exp(J/(N(g+1))))^N=2^N\exp(J/(g+1))$: the factor $N$ in the exponent cancels the $N$ in the denominator
([cancellation of $N$](../Edition/P/ExplicitBounds/C/CoreFieldCountFromGenerators.lean#L38-L41), `P.M15351 33–36`).
Next, $\exp(J/(g+1))\le\exp(k+1)M^{1/(g+1)}$, by writing $M^{1/(g+1)}$ as an exponential of $(\log M)/(g+1)$, dividing
$J\le k+1+\log M$ by $g+1\ge1$, and using $((k:\mathbb R)+1)/(g+1)\le k+1$ ([splitting
$J$](../Edition/P/ExplicitBounds/C/CoreFieldCountFromGenerators.lean#L42-L51), `P.M15351 37–46`). Finally
$\exp(k+1)\le3^{k+1}$, from the proved bound $\exp(k)\le3^k$ for natural $k$ ([exponential below
$3^k$](../Edition/P/ExplicitBounds/C/CoreFieldCountFromGenerators.lean#L26-L28), `P.M15351 21–23`), and the calc in
`P.M15351 52–57` combines the three steps ([scalar
calc](../Edition/P/ExplicitBounds/C/CoreFieldCountFromGenerators.lean#L57-L62), `P.M15351 52–57`).

In the five-iteration assembly `P.M76920 25–28`, the inner cutoff count is obtained by applying this theorem with
$c=\mathrm{generatorHeightExponent}$, $J_0=\mathrm{generatorCountThreshold}$ (inferred from the count argument), and
the discriminant and generation fields of the prerequisites structure `k`, before the cutoff-removal wrapper around it
([assembly of the core count](../Edition/P/ExplicitBounds/F/FiveExponentialCountingAssembly.lean#L31-L35), `P.M76920 25–28`). The count argument itself is supplied in `P.M76920 42–51` by `parameterized_minimal_count_reduction` applied
to the coefficient-bound field of `k`, the derived linear-form control, the derived minimal-polynomial rigidity, and
the rigid-point count built from avoidance, cells and clustering ([supplying the
count](../Edition/P/ExplicitBounds/F/FiveExponentialCountingAssembly.lean#L49-L60), `P.M76920 42–51`). Those lines
assemble components; they do not prove the four inputs of `P.M41854` afresh.

**Remove the extra cutoff.** Let $d=[K:\mathbb Q]$ and $\Delta_K=|\operatorname{disc}K|$. Assume $m\ge1$ and every prime $p\mid\Delta_K$ divides $m$. The required divisibility is $\Delta_K\mid m^{d^{2}}$ in absolute value, as stated in the [discriminant divisibility criterion](../Edition/P/ExplicitBounds/D/DiscriminantStatementDefinitions.lean#L30-L31). The exponent $d^{2}$ comes from two local-to-global steps.

First comes a bound at each prime ideal above a ramified prime. If $\mathcal P$ lies over $p$ and $\mathcal P^{n}$ divides the different, then $\mathcal P^{n}$ already divides the principal ideal generated by $p^{d}$ in the ring of integers, by the [local exponent bound](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L145-L148). Thus no prime ideal above $p$ can occur in the different to a higher power than it occurs in $(p^{d})$. Since $p\mid m$ whenever $p\mid\Delta_K$, each of these prime powers also divides $(m^d)$. This gives $(m^d)\subseteq\mathfrak D_{K/\mathbb Q}$, or equivalently [the different divides $(m^d)$](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L226-L229), with the last local step using $p\mid m$ at each ramified $p$ in the [completion of that inclusion](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L247-L249).

The local bound rests on a trace computation. A nonzero matrix $E$ with $E^2=E$ over a local ring has trace equal to a rank $r$ with $1\le r$ and $r$ at most the matrix size ([trace of an idempotent](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L25-L60)).

The matrix acts as a projection onto its range. The range and the kernel are finite projective modules. Over a local ring they are free. The trace of a projection is the rank of its range. The rank is positive since $E\ne0$.

That rank gives a divisibility obstruction. Suppose $x$ in the ring of integers satisfies $x^2-x\in(p^k)$ and $x\notin(p^k)$, with $d<p^k$. Then $p^k$ does not divide the trace of $x$ ([trace obstruction](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L62-L128)). Reduce the multiplication matrix of $x$ modulo $p^k$. The quotient $\mathbb Z/p^k$ is a local ring.

The reduced matrix is idempotent. It is nonzero, since a zero reduction would put every coordinate of $x$ in $(p^k)$ and then $x$ itself in $(p^k)$. Its trace is a rank $r$ with $1\le r\le d$. If $p^k$ divided the trace of $x$, then $r$ would vanish modulo $p^k$. That contradicts $r\le d<p^k$.

Now the local bound itself. Write $J=(p^d)$ and let $a$ be largest with $\mathcal P^a\mid J$ ([local exponent bound](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L145-L224)). Such an $a$ exists since the norm of $\mathcal P$ exceeds $1$. Also $a\ge1$ since $p\in\mathcal P$. Write $J=\mathcal P^aQ$. Maximality gives $Q\not\subseteq\mathcal P$, so $\mathcal P^a+Q$ is the whole ring.

Split $1=u+x$ with $u\in\mathcal P^a$ and $x\in Q$. Then $x\equiv1$ modulo $\mathcal P^a$, and $x^2-x=(x-1)x$ lies in $\mathcal P^aQ=J$. Also $x\notin J$, since $x\in J\subseteq\mathcal P$ with $x-1\in\mathcal P$ would put $1$ in $\mathcal P$. Since $d<p^d$, the trace obstruction applies at $k=d$. The different criterion then gives $\mathcal P^a\nmid\mathfrak D_{K/\mathbb Q}$.

So $\mathcal P^n\mid\mathfrak D_{K/\mathbb Q}$ forces $n<a$, and $\mathcal P^n\mid\mathcal P^a\mid J$.

**Extracting a prime and taking norms.** The rational prime below $\mathcal P$ comes from [`exists_prime_dvd_mem`](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L130-L143) (`w606610`, `P.M79783 124–137`). If a nonzero natural number $N$ lies in the prime ideal $\mathcal P$, then some prime $p\mid N$ lies in $\mathcal P$. The proof is an induction on the factorization of $N$ (`Nat.recOnMul`, [line 133](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L133-L133)). The case $N=0$ is excluded, and $N=1$ would make $\mathcal P$ the whole ring. A prime $N$ is its own witness. For $N=ac$, primality of $\mathcal P$ puts $a$ or $c$ in $\mathcal P$, and a witness for that factor also divides $N$ ([lines 137–143](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L137-L143)).

[`different_dvd_span_pow`](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L226-L249) (`w776094`, `P.M79783 220–243`) applies it with $N=N\mathcal P$, which lies in $\mathcal P$ ([line 241](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L241-L241)). To show that the different divides $(m^d)$, the proof checks each prime power $\mathcal P^n$ dividing the different, by `UniqueFactorizationMonoid.dvd_iff_emultiplicity_le` ([lines 231–234](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L231-L234)), and the exponent $n=0$ is trivial ([lines 235–237](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L235-L237)). For $n\ge1$, $\mathcal P$ divides the different. Taking norms with Mathlib's `absNorm_differentIdeal` gives $p\mid N\mathcal P\mid\Delta_K$ ([lines 242–246](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L242-L246)). The hypothesis on the prime divisors of the discriminant now gives $p\mid m$. The local exponent bound gives $\mathcal P^n\mid(p^d)$, and $(p^d)\mid(m^d)$ finishes ([lines 247–249](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L247-L249)).

The norm computation is [`discr_dvd_pow_holds`](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L258-L266) (`w419242`, `P.M79783 252–260`). Applying `Ideal.absNorm` to the divisibility turns the different into $\Delta_K$ and the principal ideal $(m^d)$ into $|\mathrm N_{K/\mathbb Q}(m^d)|$, by `absNorm_differentIdeal` and `Ideal.absNorm_span_singleton` ([lines 260–261](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L260-L261)). Since $m^d$ comes from $\mathbb Z$ and $\mathcal O_K$ has rank $d$ over $\mathbb Z$, `Algebra.norm_algebraMap` gives $\mathrm N_{K/\mathbb Q}(m^d)=(m^d)^d=m^{d^2}$ ([lines 262–264](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L262-L264)). `Int.natAbs_dvd_natAbs` turns the divisibility of absolute values into $\operatorname{disc}K\mid m^{d^2}$ in $\mathbb Z$ ([lines 265–266](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L265-L266)).

For $m\ge1$ this crude form is then recorded as $\Delta_K\le m^{d^{2}+1}$ in the [absolute discriminant estimate](../Edition/P/ExplicitBounds/R/RamificationCountFromCoreEstimate.lean#L17-L26).

Now feed $M=m^{d^{2}+1}$ into the intermediate tuple count, but first replace $g+1$ by $(d^{2}+1)(g+1)$. With $\varepsilon=1/(g+1)$ the rescaled exponent is $1/((d^{2}+1)(g+1))$, and the two factors of $d^{2}+1$ cancel exactly:

$$
M^{1/((d^{2}+1)(g+1))}
=\left(m^{d^{2}+1}\right)^{1/((d^{2}+1)(g+1))}
=m^{1/(g+1)}=m^{\varepsilon}.
$$

This is the computation in the [rescaled power identity](../Edition/P/ExplicitBounds/R/RamificationCountFromCoreEstimate.lean#L35-L42), applied when the core estimate is used with the larger parameter in [the removal of the cutoff](../Edition/P/ExplicitBounds/R/RamificationCountFromCoreEstimate.lean#L50-L66). Enlarging that constant to the five-fold exponential constant gives the first row, $C(d,g)m^{\varepsilon}$, in the [final assembly](../Edition/P/ExplicitBounds/F/FiveExponentialCountingAssembly.lean#L34-L38).

## How the other four bounds follow

**Fixed discriminant and nearly linear growth.** Fix $D$ and take $m=D$. If $\Delta_K=D$ and $p\mid\Delta_K$, then $p\mid D$ trivially, so the fiber over $D$ is contained in the family counted with modulus $D$, by the [fiber containment](../Edition/P/ExplicitBounds/M/MultiplicityFromRamificationSupport.lean#L16-L20). The first-row bound therefore restricts to this fiber, giving $C(d,g)D^{\varepsilon}$ fields with $\Delta_K=D$ in the [multiplicity bound](../Edition/P/ExplicitBounds/M/MultiplicityFromRamificationSupport.lean#L24-L28).

For the cutoff $\Delta_K\le X$, cover the degree-$d$ fields by the fibers over positive integers $D$. A nonzero discriminant has $\Delta_K\ge1$, so only $1\le D\le\lfloor X\rfloor$ can occur, as in [the union of discriminant fibers](../Edition/P/ExplicitBounds/N/NearlyLinearCountFromMultiplicity.lean#L19-L27). Each fiber costs at most $C(d,g)X^{\varepsilon}$, because $D^{\varepsilon}\le X^{\varepsilon}$ there. Summing the $\lfloor X\rfloor$ terms over the finite interval gives

$$
\#\{K:\Delta_K\le X\}
\le\sum_{D=1}^{\lfloor X\rfloor}C(d,g)X^{\varepsilon}
=\lfloor X\rfloor\,C(d,g)X^{\varepsilon}
\le C(d,g)X^{1+\varepsilon},
$$

which is the [summation over the fibers](../Edition/P/ExplicitBounds/N/NearlyLinearCountFromMultiplicity.lean#L47-L56). The finite union bound over $1\le D\le\lfloor X\rfloor$ suffices without tracking overlaps.

**The Malle-type upper bound.** An automorphism $\sigma$ of $L$ acts on embeddings of $K$ into $L$. Each cycle of length $j$ contributes $j-1$ to its index. At a prime $w$ above $p$, $\sigma$ belongs to inertia if $\sigma x-x$ lies in $w$ for every $x\in\mathcal O_L$. Lean expresses this as $w(\sigma x-x)<1$ using a multiplicative valuation. See the [definitions of index and inertia](../Edition/P/ExplicitBounds/D/DiscriminantStatementDefinitions.lean#L17-L24).

Take $L$ to be the normal closure of $K$ in the fixed algebraic closure, so $L/\mathbb Q$ is Galois. For $p\mid\Delta_K$, choose a height-one prime of $\mathcal O_L$ above $p$. Ramification at $p$ supplies an inertial automorphism of $L$ of some nonzero index $b$ for the embeddings $K\to L$, and inertia forces $p^{b}\mid\Delta_K$. These two inputs are packaged as [ramification, inertia, and the index-power divisor](../Edition/P/ExplicitBounds/D/DiscriminantStatementDefinitions.lean#L33-L44). Lifting the automorphism of $L$ to the algebraic closure does not change the cycle type on embeddings, by the [identification of the two indices](../Edition/P/ExplicitBounds/I/InertiaIndexAssembly.lean#L30-L45), so the assembled statement gives an automorphism $\tau$ with index $b\ne0$ and $p^{b}\mid\Delta_K$ in [the normal-closure assembly](../Edition/P/ExplicitBounds/I/InertiaIndexAssembly.lean#L72-L86).

Assume now that every nonzero index is at least $a$. For each $p\mid\Delta_K$ the corresponding $b$ therefore satisfies $b\ge a$. The powers $p^a$ for distinct primes $p$ are pairwise coprime, so their product divides $\Delta_K$, and with $R_K=\prod_{p\mid\Delta_K}p$ this yields $R_K^{a}\le\Delta_K\le X$:

$$
R_K^{a}\le\Delta_K\le X,
\qquad\text{hence}\qquad
1\le R_K\le\left\lfloor X^{1/a}\right\rfloor.
$$

The radical $R_K$ is therefore an eligible modulus: every $p\mid\Delta_K$ divides $R_K$ by construction. This placement of each field into the restricted family with modulus $R_K$ is the step in the [Malle-type covering](../Edition/P/ExplicitBounds/M/MalleUpperBoundFromRamification.lean#L24-L39).

The count is now a union bound over the possible radicals. Each modulus $m\le X^{1/a}\le X$ contributes at most $C(d,g)m^{\varepsilon}\le C(d,g)X^{\varepsilon}$ fields, by the [per-modulus estimate](../Edition/P/ExplicitBounds/M/MalleUpperBoundFromRamification.lean#L46-L54). Summing over $1\le m\le\lfloor X^{1/a}\rfloor$ gives

$$
\sum_{m=1}^{\lfloor X^{1/a}\rfloor}C(d,g)X^{\varepsilon}
\le C(d,g)X^{1/a+\varepsilon},
$$

as computed in the [final summation](../Edition/P/ExplicitBounds/M/MalleUpperBoundFromRamification.lean#L56-L67). The same argument works for any Galois group whose nonzero indices are at least $a$.

### Counting power classes by adjoining roots

For a class $c$ with $c^\ell=1$, choose an integral ideal $I_c$ representing
$c$ and a nonzero $z_c$ with $I_c^\ell=(z_c)$.
[The generator calculation](../Edition/P/ExplicitBounds/T/TorsionClassGenerators.lean#L24-L66)
shows that the multiplicative valuations of $z_c$ are $\ell$th powers.
If $z_c/z_{c'}$ is an $\ell$th power in $K$, then $c=c'$.

For a positive integer $\ell$, the [general power-class argument](../Edition/P/ExplicitBounds/P/PowerClassCountingByRootExtensions.lean#L135-L154)
starts with nonzero $z_i$ in distinct classes modulo $(K^\times)^\ell$.
It chooses $\theta_i^\ell=z_i$ in a fixed algebraic closure and sends $i$ to
the embedded field $L_i=K(\theta_i)$. This map need not be injective.

**How many indices give the same field?** Fix one field $L$. For two indices in
its fiber, $\theta_i/\theta_j\in K$ would imply $z_i/z_j=(\theta_i/\theta_j)^\ell$
and hence $i=j$. This is exactly the separation hypothesis in the
[bound on radical classes in one extension](../Edition/P/ExplicitBounds/D/DiscriminantStatementDefinitions.lean#L52-L55).

Why does separation give a count? Take an algebraic closure $E$ of $L$ and
fix the inclusion $\sigma_0:L\hookrightarrow E$. For each $i$ in the fiber,
[the proof](../Edition/P/ExplicitBounds/K/KummerRadicalCountBound.lean#L46-L62)
(`P.M70567 40–56`) records a function on the $K$-embeddings $\sigma:L\to E$.

$$
f_i(\sigma)=\frac{\sigma(\theta_i)}{\sigma_0(\theta_i)}.
$$

Each value is an $\ell$th root of unity since both numerator and denominator
have $\ell$th power $z_i\in K^\times$. If $f_i=f_j$, then
[cross multiplication](../Edition/P/ExplicitBounds/K/KummerRadicalCountBound.lean#L63-L71)
gives $\sigma(t)=\sigma_0(t)$ for every $\sigma$, where $t=\theta_i/\theta_j$.
[Every root of the minimal polynomial of $t$ over $K$](../Edition/P/ExplicitBounds/K/KummerRadicalCountBound.lean#L20-L38)
occurs as some $\sigma(t)$. Indeed, sending $t$ to that root defines an
embedding of $K(t)$ that extends to $L$ because $E$ is algebraically closed.
Since the polynomial is separable in characteristic zero, a single distinct
root forces degree one. Thus $t\in K$ and $i=j$.

There are [at most $\ell$ choices](../Edition/P/ExplicitBounds/K/KummerRadicalCountBound.lean#L40-L44)
at each embedding, and [the number of embeddings is at most the degree](../Edition/P/ExplicitBounds/K/KummerRadicalCountBound.lean#L72-L80).
So the injection $i\mapsto f_i$ gives
[at most $\ell^{[L:K]}$ indices](../Edition/P/ExplicitBounds/P/PowerClassCountingByRootExtensions.lean#L91-L115).
Since $\theta_i$ satisfies $X^\ell-z_i=0$, [the degree is at most $\ell$](../Edition/P/ExplicitBounds/P/PowerClassCountingByRootExtensions.lean#L18-L27).
Thus every fiber has size at most $\ell^\ell$.

**How many fields occur?** Let $d=[K:\mathbb Q]$. The possible absolute
degrees are $dj$ with $1\le j\le\ell$. The [discriminant criterion](../Edition/P/ExplicitBounds/D/DiscriminantStatementDefinitions.lean#L46-L50)
puts the discriminant primes among the divisors of $\ell m$ when $m>0$,
the discriminant primes of $K$ divide $m$ and the valuation condition holds
away from $m$. [Group the fields by degree](../Edition/P/ExplicitBounds/P/PowerClassCountingByRootExtensions.lean#L155-L182).
Apply the [unramified field bound](../Edition/P/Arithmetic/D/DiscriminantAndTorsionCountingBounds.lean#L21-L24) to each group. With $\varepsilon=1/(g+1)$ the count of indices is at most

$$
\ell^\ell \sum_{j=0}^{\ell} C(dj,g)(\ell m)^\varepsilon
\le \ell^{\ell+1}\left(\sum_{j=0}^{\ell} C(dj,g)\right)m^\varepsilon.
$$

The $j=0$ fiber is empty. [The last inequality](../Edition/P/ExplicitBounds/P/PowerClassCountingByRootExtensions.lean#L183-L194)
uses $\ell^\varepsilon\le\ell$ and produces `powerClassCountConstant`.
[Apply the bound to the ideal generators](../Edition/P/ExplicitBounds/C/ClassGroupTorsionFromPowerClasses.lean#L15-L30)
with $m=|\operatorname{disc} K|$. The
[final comparison](../Edition/P/ExplicitBounds/F/FiveExponentialCountingAssembly.lean#L43-L47)
absorbs these costs into $C((d+1)\ell,g)$.

## The six-iteration path

The second published family asks for [all five counts with one constant](../Edition/Statements/ClassGroupsAndFields.lean#L80-L82), namely [$T_6((g+2)^{27})$](../Edition/Statements/ClassGroupsAndFields.lean#L90). The common loss for $d\le g$ is
$\varepsilon=1/(g+1)$. The nearly linear and Malle-type exponents are
$1+\varepsilon$ and $1/a+\varepsilon$, respectively. The torsion row requires
$0<\ell\le g$ and $[K:\mathbb Q]\le g$, as in the [torsion predicate](../Edition/Statements/ClassGroupsAndFields.lean#L66-L68). The proof [`field_counts_six_exponentials`](../Edition/P/ExplicitBounds/F/FiveExponentialsCountingConclusions.lean#L11-L13) uses the same [`projective_input`](../Edition/P/ExplicitBounds/P/ProjectiveLevelAndSharpInequalityAssembly.lean#L45) as the five-iteration proof. It reaches [`all_counts_with_towerConst`](../Edition/P/ExplicitBounds/C/ComputableTowerCountingBounds.lean#L101-L105), which passes [the established inputs](../Edition/P/ExplicitBounds/C/ComputableTowerCountingBounds.lean#L72-L83) and [twenty further components](../Edition/P/ExplicitBounds/C/ComputableTowerCountingBounds.lean#L85-L93) to [`all_tower_counts_of_ingredients`](../Edition/P/ExplicitBounds/T/TowerCountingReductionFramework.lean#L163-L174).

`P.M62208` states each reduction as a named `Prop` [before composing them](../Edition/P/ExplicitBounds/T/TowerCountingReductionFramework.lean#L106-L127). Five of them carry the counting argument, read here from the bottom up. The constant $T_6((g+2)^{27})$ is primitive recursive by [`towerConst_computable`](../Edition/P/ExplicitBounds/C/ComputableTowerCountingBounds.lean#L60-L62).

| Statement | Content | Proof |
| --- | --- | --- |
| [`RigidIntegerPointCount`](../Edition/P/ExplicitBounds/T/TowerCountingReductionFramework.lean#L52-L57) | rigid integer points of height at most $e^{aJ}$ number at most $e^{J/a}$ | [`rigid_point_count_reduction`](../Edition/P/ExplicitBounds/C/CountingRigidIntegerPointsByCells.lean#L175-L265) |
| [`MinimalPolynomialRigidity`](../Edition/P/ExplicitBounds/T/TowerCountingReductionFramework.lean#L90-L95) | coefficient vectors of minimal polynomials are rigid | [`minpoly_rigidity_reduction`](../Edition/P/ExplicitBounds/M/MinimalPolynomialCoefficientRigidity.lean#L54-L215) |
| [`MinimalElementCount`](../Edition/P/ExplicitBounds/T/TowerCountingReductionFramework.lean#L97-L100) | the one-coordinate count with an explicit threshold | [`minimal_element_count_reduction`](../Edition/P/ExplicitBounds/M/MinimalElementCountFromRigidPoints.lean#L68-L186) |
| [`CoreTowerCount`](../Edition/P/ExplicitBounds/T/TowerCountingReductionFramework.lean#L102) | the cutoff count with constant $T_6(7(g+4)^4)$ | [`core_tower_bound_of_components`](../Edition/P/ExplicitBounds/C/CoreFieldCountTowerEstimate.lean#L98-L280) |
| [`AllTowerCounts`](../Edition/P/ExplicitBounds/T/TowerCountingReductionFramework.lean#L104) | the five published bounds | [`all_counts_of_core_tower_bound`](../Edition/P/ExplicitBounds/U/UniformFieldCountTowerBounds.lean#L107-L109) |

### Rigid integer points

A point $e\in\mathbb Q^\sigma$ is [rigid](../Edition/P/ExplicitBounds/T/TowerCountingReductionFramework.lean#L19-L21) for a family $\xi$ of integer polynomials, a constant $c$ and a modulus $M$ when $v=0$ is the only direction satisfying two conditions for every $i$:

* $c\,|\partial_v\xi_i(e)|\le|\xi_i(e)|$;
* the $p$-adic directional-derivative bound at modulus $M$.

Here $\partial_v$ is the first-order variation `segmentPoint e v`. The count [`rigid_point_count_reduction`](../Edition/P/ExplicitBounds/C/CountingRigidIntegerPointsByCells.lean#L175-L265) uses $|\sigma|+|\Phi|\le a$, $c\le T_2(a)$, $0<M\le e^J$ and $J\ge T_4(10^7a^6)$.
Each $\xi_i$ must satisfy `Bounded2` at $2^a$, so its total degree is at most $2^a$
and the sum of its absolute coefficients is at most $2^{2^a}$.
For $a=0$, $\sigma$ is empty and there is at most one point. For $a>0$ the proof has
three steps.

1. **Cells.** [`RelativeEvaluationCells`](../Edition/P/ExplicitBounds/T/TowerCountingReductionFramework.lean#L37-L41) partitions the box $|e_l|\le e^{aJ}$ into $C$ cells. Inside one cell every $\xi_i(e)$ agrees with $\xi_i(e')$ up to relative error $e^{-J/(4a^2)}$. The number of cells satisfies $C\le\bigl((4\cdot 2^a(aJ+1)+3)\,e^{J/(4a^2)}\bigr)^{|\Phi|}$ ([applied here](../Edition/P/ExplicitBounds/C/CountingRigidIntegerPointsByCells.lean#L203-L206)).
2. **Few values per coordinate.** Suppose that in one cell some coordinate $i$ takes more than $e^{J/(2a^2)}$ values. [`SmallRelationAvoidance`](../Edition/P/ExplicitBounds/P/ProjectiveFrameCountingReductions.lean#L90-L92) then selects a tuple of $40a^2$ of those values with no [small relation](../Edition/P/ExplicitBounds/P/ProjectiveFrameCountingReductions.lean#L22-L23). [`RigidClusterRelation`](../Edition/P/ExplicitBounds/T/TowerCountingReductionFramework.lean#L43-L50) says that a base point together with $40a^2$ rigid, relatively close points must have a small relation in coordinate $i$. The two statements contradict each other. This step is [`hcell`](../Edition/P/ExplicitBounds/C/CountingRigidIntegerPointsByCells.lean#L207-L256).
3. **Sum over cells.** One cell therefore holds at most $\lfloor e^{J/(2a^2)}\rfloor^{|\sigma|}$ points. [`pow_mul_le_exp_div`](../Edition/P/ExplicitBounds/C/CountingRigidIntegerPointsByCells.lean#L131-L167) absorbs the cell count, giving $e^{J/a}$ in total ([final step](../Edition/P/ExplicitBounds/C/CountingRigidIntegerPointsByCells.lean#L257-L265)).

The projective input enters through the cluster relation. In [the assembly](../Edition/P/ExplicitBounds/T/TowerCountingReductionFramework.lean#L166-L168), `hProjectiveInput2` passes through the frame reductions to `RelationOrControlledColorPair`. `ClusterRelationReduction` turns that dichotomy into `RigidClusterRelation`.

### Why minimal-polynomial coefficients are rigid

Let $z$ satisfy [`MinimalConjugateVector`](../Edition/P/ExplicitBounds/M/MinimalVectorDefinitions.lean#L23-L30) and put $P=\operatorname{minpoly}_{\mathbb Q}(z_0)$. Let $\xi$ [control integer linear forms](../Edition/P/ExplicitBounds/T/TowerCountingReductionFramework.lean#L61-L69) with coefficients up to $n+1$, at a parameter $B>n$. Suppose $c>(B^2)!\,B^B$. Then the vector of the $d=\deg P$ coefficients below the leading term is rigid
with modulus $m\,(B^2)!$. Enumerate the distinct roots as $z^\ast_a$ and write
$z_b=z^\ast_{\iota(b)}$. Different indices $b$ can give the same root. The proof of [`minpoly_rigidity_reduction`](../Edition/P/ExplicitBounds/M/MinimalPolynomialCoefficientRigidity.lean#L54-L215) starts from an admissible variation $v$ and shows $v=0$.

* **Interpolate.** [Choose $R\in\mathbb Q[X]$](../Edition/P/ExplicitBounds/M/MinimalPolynomialCoefficientRigidity.lean#L88-L90) such that the root variation $\beta_a=R(z^\ast_a)$ induces the coefficient variation $v$.
* **Fiber sums vanish.** For a fiber $S$ of $\pi$, take the coefficient of
  variable $a$ to be the number of $b\in S$ with $\iota(b)=a$. The resulting linear form
  vanishes at the roots since $\sum_{b\in S}z_b=0$. Its variation is
  $\sum_{b\in S}\beta_{\iota(b)}$. The archimedean half of rigidity supplies the hypothesis of [`ControlsRootDerivative`](../Edition/P/ExplicitBounds/T/TowerCountingReductionFramework.lean#L61-L65) with $\Lambda=1/c$. Taking $r=B^B/(\text{that sum})$ there would give $1\le\Lambda<1$. The fiber sum is therefore zero ([`hFiberSumZero`](../Edition/P/ExplicitBounds/M/MinimalPolynomialCoefficientRigidity.lean#L128-L148)).
* **Small.** Apply the same control to the coordinate forms with $r=\|z\|^{-1}$. This gives [$|\beta_a|\le B^B\|z\|/c$](../Edition/P/ExplicitBounds/M/MinimalPolynomialCoefficientRigidity.lean#L150-L165).
* **Integral after scaling.** By [`FactorialScaledIntegrality`](../Edition/P/ExplicitBounds/T/TowerCountingReductionFramework.lean#L80-L88), the number $(B^2)!\,R(z_0)$ is an algebraic integer. Here the $p$-adic half of rigidity is used ([`hI`](../Edition/P/ExplicitBounds/M/MinimalPolynomialCoefficientRigidity.lean#L179-L181)).

Put $w=(B^2)!\,R(z)$. It is integral at the first coordinate and has zero fiber sums. Since $(B^2)!\,B^B<c$, it also satisfies [$\|w\|<\|z\|$](../Edition/P/ExplicitBounds/M/MinimalPolynomialCoefficientRigidity.lean#L194-L202). The [`least` field](../Edition/P/ExplicitBounds/M/MinimalVectorDefinitions.lean#L28-L29) of the minimal vector forces $(B^2)!\,R(z_0)=0$.
Cancelling the nonzero factorial gives $R(z_0)=0$. Hence $P\mid R$, so $\beta=0$ and $v=0$ ([conclusion](../Edition/P/ExplicitBounds/M/MinimalPolynomialCoefficientRigidity.lean#L203-L215)). The norm-reducing condition in `P.M50007` thus becomes rigidity of an integer point.

### The one-coordinate count

[`MinimalElementCount`](../Edition/P/ExplicitBounds/T/TowerCountingReductionFramework.lean#L97-L100) is a proved, explicit counterpart of the one-coordinate count in `P.M41202 19–24`. The same constant appears in the norm bound and in the divisor. Put $c=2^{(g+4)^2}$. Assume $n\le g$, $J\ge T_5(6(g+4)^4+24)$ and $0<m\le e^J$.
Fix one map $\pi$ from the $n+1$ indices to themselves. Let $T\subset\mathbb C$ be a
finite set of first coordinates of minimal vectors for this $m,\pi$ with
$\|z\|\le e^{cJ}$. The conclusion is $\#T\le e^{J/c}$. The proof in [`minimal_element_count_reduction`](../Edition/P/ExplicitBounds/M/MinimalElementCountFromRigidPoints.lean#L68-L186) uses

$$
c=2^{(g+4)^2},\qquad a=2^{(g+4)^4},\qquad B=T_2((g+4)^2).
$$

1. [`MinimalPolynomialCoefficientBound`](../Edition/P/Vojta/M/MinimalPolynomialCoefficientRigidity.lean#L31-L33) makes each $\operatorname{minpoly}(t)$ monic of degree at most $n+1$. Its integer coefficients are bounded by $e^{(n+1)(cJ+1)}$ ([`key`](../Edition/P/ExplicitBounds/M/MinimalElementCountFromRigidPoints.lean#L115-L126)).
2. Each polynomial has at most $n+1$ roots, so $\#T\le(n+1)\cdot\#\{\text{minimal polynomials}\}$ ([root count](../Edition/P/ExplicitBounds/M/MinimalElementCountFromRigidPoints.lean#L158-L168)).
3. Group the polynomials by degree $d\le n+1$. A monic polynomial of known degree is determined by its lower coefficients ([injectivity](../Edition/P/ExplicitBounds/M/MinimalElementCountFromRigidPoints.lean#L131-L141)).
4. The coefficient vectors are rigid integer points. Their entries are [at most $e^{a\cdot 2J}$](../Edition/P/ExplicitBounds/M/MinimalElementCountFromRigidPoints.lean#L149-L154) because $(n+1)(c+1)\le a$. The [linear-form family](../Edition/P/ExplicitBounds/M/MinimalElementCountFromRigidPoints.lean#L72-L76) has at most $a$ variables and polynomials combined. Each polynomial satisfies
   `Bounded2` at $2^a$, with sum of absolute coefficients at most $2^{2^a}$. The rigidity constant $(B^2)!\,B^B+1$ is at most $T_2(a)$ by [`factorial_mul_self_pow_add_one_le_tower_two`](../Edition/P/ExplicitBounds/M/MinimalElementCountFromRigidPoints.lean#L22-L39). The modulus $m\,(B^2)!$ is [at most $e^{2J}$](../Edition/P/ExplicitBounds/M/MinimalElementCountFromRigidPoints.lean#L107-L113). The threshold follows from $T_4(10^7a^6)\le T_5(6(g+4)^4+24)$, which is [`tower_four_scaled_pow_le_tower_five`](../Edition/P/ExplicitBounds/M/MinimalElementCountFromRigidPoints.lean#L60-L63). Then `RigidIntegerPointCount` at height $2J$ gives [at most $e^{2J/a}$ polynomials of each degree](../Edition/P/ExplicitBounds/M/MinimalElementCountFromRigidPoints.lean#L127-L157).
5. Since $2c(n+1)(n+2)\le a$ and $4c\le a$, [`mul_exp_two_div_le_exp_div_succ`](../Edition/P/ExplicitBounds/M/MinimalElementCountFromRigidPoints.lean#L41-L53) turns $(n+1)(n+2)\,e^{2J/a}$ into $e^{J/c}$ ([final estimate](../Edition/P/ExplicitBounds/M/MinimalElementCountFromRigidPoints.lean#L169-L186)).

### The core count with a fixed divisor

The five-iteration encoding chose $e+1=N(g+1)$ after fixing $d$. The uniform proof [`core_tower_bound_of_components`](../Edition/P/ExplicitBounds/C/CoreFieldCountTowerEstimate.lean#L98-L280) divides by $c=2^{(g+4)^2}$ for all $1\le d\le g$. Degree zero gives the empty set
of fields (lines 101–109). For $d=n+1$, two inputs make the choice uniform.

* $N=d^d\le g^g$, so $N(g+1)$ is at most [`generatorHeightFactor`](../Edition/P/ExplicitBounds/F/FieldGeneratorHeightFactor.lean#L15) $g^g(g+1)+2g+16(g+1)^3$. That factor is below $c$ by [`generator_factor_lt_two_pow_sq`](../Edition/P/ExplicitBounds/C/CoreFieldCountTowerEstimate.lean#L36-L58), so $N(g+1)<c$ ([here](../Edition/P/ExplicitBounds/C/CoreFieldCountTowerEstimate.lean#L114-L129)).
* The [generator theorem](../Edition/P/Vojta/R/RationalMinorBoundsAndColoredPairs.lean#L39-L43) gives $\|z\|\le\exp\bigl((2d+16(d+1)^3)(1+\log\Delta_K)\bigr)$. The same constant $c$ dominates this factor, so $\|z\|\le e^{cJ}$ with $J=A+\log M$ and $A=T_5(6(g+4)^4+24)$ ([generator bound](../Edition/P/ExplicitBounds/C/CoreFieldCountTowerEstimate.lean#L143-L187)).

The tuple injection and the product over the $N$ coordinates are [the same as before](../Edition/P/ExplicitBounds/C/CoreFieldCountTowerEstimate.lean#L189-L242). With $E=e^{J/c}$ and $R=M^{1/c}$, they give

$$
\#\{K\}\le(E+1)^N\le\bigl((3^A+1)R\bigr)^N\le T_6\bigl(7(g+4)^4\bigr)\,M^{1/(g+1)}.
$$

The middle inequality uses $e^{A/c}\le e^A\le 3^A$ and $R\ge1$ ([here](../Edition/P/ExplicitBounds/C/CoreFieldCountTowerEstimate.lean#L243-L260)). The last inequality has two parts:

* $N/c\le1/(g+1)$ gives [$R^N\le M^{1/(g+1)}$](../Edition/P/ExplicitBounds/C/CoreFieldCountTowerEstimate.lean#L261-L268).
* $(3^A+1)^N\le(3^A+1)^{g^g}\le T_6(7(g+4)^4)$, by [`three_pow_add_one_pow_le_tower_six`](../Edition/P/ExplicitBounds/C/CoreFieldCountTowerEstimate.lean#L60-L90).

For the second part, write $A=2^{T_4(y)}$ with $y=6(g+4)^4+24$. Then $3^A+1\le4^A=2^{2A}$, so

$$
(3^A+1)^{g^g}\le 2^{2\cdot 2^{T_4(y)}\cdot 2^{g^2}}=2^{2^{T_4(y)+1+g^2}}\le 2^{2^{T_4(y')}}=T_6(y'),
$$

where $y'=7(g+4)^4\ge y+1+g^2$. The last step uses $T_h(y)+k\le T_h(y+k)$, which is [`tower_add_le_tower_add2`](../Edition/P/ExplicitBounds/C/CoreFieldCountTowerEstimate.lean#L17-L26). The sixth iteration thus comes from raising a five-fold threshold to a power of size $g^g$.

### From the core count to the five bounds

[`counting_bounds_of_core`](../Edition/P/ExplicitBounds/U/UniformCountingConsequences.lean#L18-L26) starts from [the uniform cutoff count](../Edition/P/AdditionalResults/U/UniformNumberFieldCountingBounds.lean#L13-L15) with constant $G$. Put $C'(g)=G((g+1)^3)$. It gives the first four rows with $C'(g)$ and the torsion row with $(g+1)^{g+3}C'(g^2)$. These are [`shiftedCubicConstant` and `scaledQuadraticConstant`](../Edition/P/AdditionalResults/U/UniformNumberFieldCountingBounds.lean#L34-L36).

**Removing the cutoff for all $d\le g$ at once.** The five-iteration proof cancels $d^2+1$ exactly. [`unramified_outside_of_core`](../Edition/P/ExplicitBounds/U/UniformFieldCountReductions.lean#L44-L61) uses $\Delta_K\le m^{d^2+1}\le m^{g^2+1}$ instead and calls the core count at precision $(g+1)^3$. The exponent comparison is

$$
\frac{g^2+1}{(g+1)^3+1}\le\frac1{g+1}
\iff g^3+g^2+g+1\le g^3+3g^2+3g+2 .
$$

The [fixed-discriminant, nearly linear and Malle-type bounds](../Edition/P/ExplicitBounds/U/UniformFieldCountReductions.lean#L63-L101) repeat the earlier union arguments with the same constant.

**Torsion.** [`local_power_count_of_unramified`](../Edition/P/ExplicitBounds/T/TorsionFromLocalPowerCounts.lean#L42-L97) runs the root-extension count with uniform losses:

* each fiber has at most $\ell^\ell\le(g+1)^g$ indices ([fibers](../Edition/P/ExplicitBounds/T/TorsionFromLocalPowerCounts.lean#L56-L60));
* the absolute degrees are at most $d\ell\le g^2$, so at most $g^2+1\le(g+1)^2$ degree groups occur;
* each group is counted at precision $g^2$ and modulus $\ell m$.

[`scaled_rpow_le`](../Edition/P/ExplicitBounds/T/TorsionFromLocalPowerCounts.lean#L28-L40) gives $(\ell m)^{1/(g^2+1)}\le(g+1)\,m^{1/(g+1)}$, so

$$
(g+1)^g\cdot(g+1)^2\cdot(g+1)\,C'(g^2)\,m^{\varepsilon}=(g+1)^{g+3}C'(g^2)\,m^{\varepsilon}.
$$

[`torsion_bound_of_local_power_count`](../Edition/P/ExplicitBounds/T/TorsionFromLocalPowerCounts.lean#L99-L112) then takes $m=\Delta_K$ as before.

**Absorbing the constants.** The final step compares both constants with $T_6((g+2)^{27})$.

* [`ramification_count_factor_le_tower`](../Edition/P/ExplicitBounds/U/UniformFieldCountTowerBounds.lean#L41-L52) uses $(g+1)^3+4\le(g+2)^3$ and $7\le(g+2)^3$. These give $7((g+1)^3+4)^4\le(g+2)^{15}$.
* [`torsion_bound_le_tower`](../Edition/P/ExplicitBounds/U/UniformFieldCountTowerBounds.lean#L54-L86) puts $x=7((g^2+1)^3+4)^4$, so that $C'(g^2)=T_6(x)$. Since $(g+1)(g+3)\le x\le T_5(x)$, it gets $(g+1)^{g+3}\le2^{(g+1)(g+3)}\le T_6(x)$. Then $T_6(x)^2\le T_6(x+1)$ by [`tower_sq_le_tower_succ`](../Edition/P/ExplicitBounds/U/UniformFieldCountTowerBounds.lean#L33-L39). Finally $(g^2+1)^3+4\le(g+2)^6$ gives $x+1\le8(g+2)^{24}\le(g+2)^{27}$.

The exponent $27=6\cdot4+3$ therefore comes from the torsion row. [`all_counts_of_core_and_bounds`](../Edition/P/ExplicitBounds/U/UniformFieldCountTowerBounds.lean#L88-L101) applies the two comparisons to all five predicates.

## One deeper dependency

The common input `w865362` (`P.M43789 28–37`) concerns rational points with tangent directions and local determinant constraints. Its conclusion gives a nonzero integer polynomial of controlled size vanishing on selected coordinates (`P.M17856 14–38` and `P.M93817 40–41`). The construction in `P.M43789 18–26` uses the same uniform prime-selection result as [Effective Roth](EffectiveRoth.md).

**The tangent height bound.** [`LevelBoundsAllLevels`](../Edition/P/ExplicitBounds/T/TangentDeterminantAndLevelBounds.lean#L42-L43) asks for the bound at every $K,k,L,m$ with $0<k\le2^L$. The size cap is $2^{2^L}$. Writing $e=$ `levelExponent3 K k L`, the relation weight cap is $\kappa=2^{2^e}$ and the threshold is $T=(m+2)^\kappa$.

[`TangentHeightBoundAtLevel`](../Edition/P/ExplicitBounds/T/TangentDeterminantAndLevelBounds.lean#L30-L38) assumes $s,r>0$, $s+r\le K$ and $X\ge2$. The small equations vanish at a rational point with all coordinates nonzero. The dependent Jacobian determinant must be nonzero there, and $V$ must be a basis of the tangent kernel. The height parameter satisfies $T\log X\le J$, the coordinate heights sum to at most $KJ$, and the determinant valuation bound uses $J/k$. It returns a small height relation on the selected coordinates.

[`tangentHeightBound_holds`](../Edition/P/ExplicitBounds/G/GenericSystemTowerArithmetic.lean#L406-L487) proves that bound from three inputs. The inputs are growth estimates, a rescaling step for height relations, and a tangent system relation at an iterated growth bound ([`finalHeightReduction`](../Edition/P/ExplicitBounds/P/PivotedMinorLocalModels.lean#L214-L216)).

The proof replaces the equations by a generic linearized system and applies the tangent system relation to it. It fixes $l=100k(K+1)^2(2L+5K+41)$, the support bound $g=K(2^{2^L}+1)^K+2^{2^L}+1$, and the growth $G$ obtained by iterating `baseGrowth` at $2^{l+1}$ exactly $9^8$ times, and takes the tangent system relation at $2^{l+1}$ with that $G$ ([lines 408–412](../Edition/P/ExplicitBounds/G/GenericSystemTowerArithmetic.lean#L408-L412)). The weight is $E=G(g)$. Each growth step is at least the identity, so $g\le E$ ([lines 414–421](../Edition/P/ExplicitBounds/G/GenericSystemTowerArithmetic.lean#L414-L421)), and the tower estimate for iterated growth gives $E\le2^{2^W}$ with $W=L+K+l+5+2\cdot9^8(l+5)$ ([lines 422–424](../Edition/P/ExplicitBounds/G/GenericSystemTowerArithmetic.lean#L422-L424)).

Tower arithmetic does the rest of the size work. The level parameters give $W+2\le e$ ([lines 425–427](../Edition/P/ExplicitBounds/G/GenericSystemTowerArithmetic.lean#L425-L427)), and squaring the tower bound gives $(K+3)E^2\le2^{2^e}=\kappa$ ([lines 434–439](../Edition/P/ExplicitBounds/G/GenericSystemTowerArithmetic.lean#L434-L439)). The exponent estimate then gives $(m(E+1)^s+2)^E(2+g\,2^{2^L})\le(m+2)^\kappa=T$ ([line 440](../Edition/P/ExplicitBounds/G/GenericSystemTowerArithmetic.lean#L440)). The linearized system has at most $g$ support indices, each of height at most $2^{2^L}\log X$. Since $X\ge 2$ gives $1\le 2\log X$, one plus the sum of these heights is at most $(2+g\,2^{2^L})\log X$ ([lines 441–456](../Edition/P/ExplicitBounds/G/GenericSystemTowerArithmetic.lean#L441-L456)). Multiplying, and using $T\log X\le J$, gives $(m(E+1)^s+2)^E$ times `oneAddSumHeights` at most $J$ ([lines 457–466](../Edition/P/ExplicitBounds/G/GenericSystemTowerArithmetic.lean#L457-L466)).

That is the height hypothesis of the tangent system relation, applied to the linearized system with weight $E$ and size $m(E+1)^s$. Its other hypotheses are the degree bound $2^{2^L}$, the level arithmetic, the generic size bound, and the conductor and tangent generator facts for the generic system ([lines 467–478](../Edition/P/ExplicitBounds/G/GenericSystemTowerArithmetic.lean#L467-L478)). It returns a relation of degree at most $E$ on the selected coordinates, with coefficient heights at most $J/(m(E+1)^s+1)$ ([lines 479–480](../Edition/P/ExplicitBounds/G/GenericSystemTowerArithmetic.lean#L479-L480)). The rescaling step turns this into a relation of weight $E$ and size $m$ at height parameter $J$ ([line 481](../Edition/P/ExplicitBounds/G/GenericSystemTowerArithmetic.lean#L481)). Since $E\le(K+3)E^2\le\kappa$, the weight is under the stated cap ([lines 482–485](../Edition/P/ExplicitBounds/G/GenericSystemTowerArithmetic.lean#L482-L485)). The generic system estimates stay cited by statement.

**The level seven estimate.** [`projective_level_seven_estimate`](../Edition/P/ExplicitBounds/P/ProjectiveLevelAndSharpInequalityAssembly.lean#L24-L33) gives the Laurent frame relation above the level seven bound. It applies [`projective_level_bound_holds_above`](../Edition/P/ExplicitBounds/P/ProjectiveLevelBoundMainTheorem.lean#L21-L40) to assembled inputs.

The inputs include growth estimates, forward step ingredients, prime selection to Witt vanishing, slope one bounds, chart transfer, elimination bounds, and auxiliary height transfer. The prime selection input is `PrimeBounds.uniform_selection`. The assembled tuple then feeds the level seven construction with the prime bound, vanishing reduction, homogenization, elimination, and height lifts.

Those input proofs stay cited by statement.

**The level eight estimate and the assembly.** [`projective_estimate_of_eight_le`](../Edition/P/ExplicitBounds/P/ProjectiveLevelAndSharpInequalityAssembly.lean#L35-L43) gives the tangent system relation at every level from eight on.

Its inputs are model ingredients, filtration laws, polynomial bound properties, growth estimates, a weighted auxiliary polynomial, a tangent condition, a leading coefficient representation, a point model, and the level seven estimate. The point model itself uses relative height inputs, a regular system lift, and two specialization steps.

[`projective_input`](../Edition/P/ExplicitBounds/P/ProjectiveLevelAndSharpInequalityAssembly.lean#L45-L47) then applies the tangent height bound to growth estimates, the integer relation step, and the level eight estimate. The tangent height bound enters through the ingredient record in [`tangent_ingredients`](../Edition/P/ExplicitBounds/T/TangentIngredientsAndSharpInequalities.lean#L21-L33).

What remains at statement level is the helper work behind the three chains. The tuple argument above uses only the assembled conclusion.

To inspect that argument in [MIT archive part 10](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html), use the [inventory instructions](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --read . project-11 P.M15351 | cat -n | sed -n '84,185p'
```
