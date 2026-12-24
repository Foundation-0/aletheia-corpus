# Vojta’s inequality, the exceptional set and the degree of the field

The easiest way to see what changes when you let the point field grow is to look at the **error term**. With a fixed relative degree bound the logarithmic root discriminant enters with coefficient one. Allow all degrees and the exceptional set can be fixed independently of degree, at the cost of a power of a logarithm multiplying the discriminant term.

The [project-06 reading edition](../EntryPoints/project-06/VojtaConjecture.lean#L14-L21) follows `Statements.VojtaConjectureProved 4–5`. The adapter `w873921.iff` in `Statements.VojtaConjectureDefinitions 184–194` uses conversions in both directions. The public result pairs an explicit theorem with a consequence, `Statements.VojtaConjecture 375–386`. This guide traces the Alpöge–Anonymous–Claude source and checks locations and file hashes. It does not report a fresh build or independent verification of the underlying estimates.

## Read the inequality with the same normalizations

Take a number field $k$, an integral smooth proper variety $V/k$ and divisors $K,D,A$ on $V$. Assume $K$ is canonical, $D$ has normal crossings and $A$ is big. The formulation in `Statements.VojtaConjecture 90–108, 118–165` uses local equations differing by units. Canonicity is tested by regularity of multiples of a nonzero rational top form. At closed points, normal crossings allows a flat formally smooth local extension with extended maximal ideal, then a factorization up to a unit into part of a parameter system in the completion. Bigness requires section spaces of dimension at least $c m^{\dim V}$ for some $c>0$ and arbitrarily large $m$.

Let $F/k$ be a number field extension, $d=[F:\mathbb Q]$, $P$ an $F$-point and $S$ a finite set of places of $k$. A point carries a scheme point and a local evaluation on its stalk compatible with constants. For a place $w$ write $n_w=0$ at infinity and $n_w=\log\mathrm N\mathfrak p_w$ otherwise. The infinite norms include the place multiplicity. In `Statements.VojtaConjecture 69–86, 170–186, 322–332` the heights and truncated count are first divided by $[F:k]$ and then by $[k:\mathbb Q]$. Thus write

$$
h_E=\frac1d\sum_w\ell_E(F,P,w),\qquad
N^{(1)}_{D,S}=\frac1d\sum_{w\nmid S}\min\{\ell_D(F,P,w),n_w\}.
$$

Here $w\nmid S$ means $w$ lies over no member of $S$. These are Lean `finsum` expressions. The minimum has no extra lower cutoff at zero. For $\varepsilon>0$ the conclusion is

$$
h_K+h_D\le N^{(1)}_{D,S}+\varepsilon h_A+\mathrm{err}.
$$

## What the explicit theorem chooses

A size $g$ and a package $\Delta$ of data exist. The conclusions apply to **every** such package. In `Statements.VojtaConjecture 22–29, 218–238, 294–308` the package uses $q+1$ nonempty affine charts with $s$ coordinates each, $q+s\le g$. The first tuple generates the function field over $\mathbb Q$. A selected subtuple $\tau$ of length $\dim V$ is algebraically independent over $\mathbb Q$. A scalar $\varphi$ expresses a canonical form as $\varphi\bigwedge_i d\tau_i$. There are equations for all three divisors on each chart, and sections $\sigma_0,\ldots,\sigma_{\dim V}$ of $mA$ with $0<m\le g$, $\sigma_0\ne0$ and independent ratios $\sigma_i/\sigma_0$ for $i>0$ over $k$. The coordinates, scalar, equations and sections each satisfy a nonzero integral polynomial relation with $\tau$ of degree at most $g$ and sum of absolute coefficients at most $2^g$.

For every $e$, the proper closed set $Z_e$ is the union specified in `Statements.VojtaConjecture 312–314`. Exclude the three supports, points missing **any** chart, points where $\sigma_0$ fails to be a unit, and points where $H(\tau)$ fails to be a unit for some nonzero integral $H$ with the same degree and coefficient tests at size $e$. Outside $Z_e$ the evaluated tuple cannot satisfy a relation of size at most $e$.

Write $E_0(x)=x$, $E_{i+1}(x)=2^{E_i(x)}$ and $J=\lfloor1/\varepsilon\rfloor$. The literal functions in `Statements.VojtaConjecture 12–14, 252–262` are

$$
G(g)=E_5(10^{16}(g+1)^5),\qquad
T(b,j)=E_3\left((j+2)^{2^{2\cdot10^{15}(b+1)^5}}\right).
$$

For Weil functions the theorem supplies a common positive integer modulus $N$. It gives the bounds for **any** triple of local heights and $N$ satisfying the modulus conditions (`Statements.VojtaConjecture 172–176, 202, 274–278, 316–320`). Write $b_w(u)=\max(\|u\|_w,\|u\|_w^{-1})$. On each chart off the relevant support, if the coordinates have norms at most $b_w(G(g)!)$, then the local height differs from the negative log norm of the chart equation by at most $\log b_w(N)$. If $\varepsilon>1$ one also requires $h_A\ge-\log N$ off $Z_{G(g)}$.

Set $L=\log|\operatorname{disc} F|$, $R_F=L/d$ and $W=(8+\varepsilon)\log N+2(\log 2+\sum_{v\in S}n_v)$. In both rows require $P$ outside $Z_{\max(G(g),B)}$ (`Statements.VojtaConjecture 327–345`).

| Range | $B$ | $\mathrm{err}$ |
| --- | --- | --- |
| $[F:k]\le r$ | $T(g+r[k:\mathbb Q],J)$ | $R_F+B+W$ |
| All $F$ | $T(g,J)$ | $2^B(B+W)\log(2d)^B(1+R_F)$ |

## How the proof reaches those errors

1. **Construct the data and exclude relations.** `P.M11458 77–93` chooses sections, an atlas for the three divisors, and a form coefficient. Finitely many algebraic descriptions have a common upper bound. In `P.M11458 14–31, 127–163` the bounded polynomials are controlled by a finite box of integer coefficients. Their nonunit loci give a closed union. The generic point lies in every nonempty chart and avoids this union by algebraic independence. Evaluating a unit cannot give zero.
2. **Pass from local equations to local heights.** `P.M44786 26–47` states an alternative between a small polynomial relation and a sum inequality for negative log norms of chart equations with a chart chosen at each place. The two estimates enter through `P.M53072 26` and `P.M07054 18–21`. In `P.M78198 55–66` the proof applies a bound allowing place-dependent divisors to the same $D$ at each selected place, selecting places in the support that lie in the given finite set or have a local term exceeding $n_w$. The two resulting errors before normalization are $L+T(g+d,j)$ and $T(g,j)(d(1+\log d)^{T(g,j)}+L)$, respectively (`P.M23771 7–8` and `P.M45611 7–9`). These arithmetic estimates are substantive inputs.
3. **Account for $S$ and the modulus.** `P.M95354 106–139` uses coordinate control to compare each local term to its Weil function. To bound contributions above $S$, `P.M11458 95–122` takes twice the product of the finite prime norms in $S$. Its logarithm explains the second summand of $W$. `P.M11458 165–195` combines the three moduli with an estimate from the section $\sigma_0$, giving the lower bound needed when $\varepsilon>1$.
4. **Round the coefficient with the correct sign.** In `P.M11458 197–234` the input uses $1/(j+1)$. For $h_A\ge0$, choose $j=J$. For $h_A\le0$, choose $j=0$. In the latter case $h_A\le\varepsilon h_A$ if $\varepsilon\le1$, and otherwise the lower bound gives $h_A\le\varepsilon h_A+\varepsilon\log N$. This explains the extra $\varepsilon\log N$. Avoiding $Z_{\max(G(g),B)}$ eliminates both possible relation exceptions.
5. **Normalize and forget the data.** `P.M11458 242–285, 301–317` uses monotonicity in $j$ and the size parameter, $d=[F:k][k:\mathbb Q]$, and $1+\log d\le2\log(2d)$. These give the two displayed rows. `P.M11458 287–297` chooses one package and uses the corresponding exceptional sets to prove `VojtaBothDegrees` (`Statements.VojtaConjecture 347–359`). For fixed $r$ the error becomes $R_F+C$. For all degrees it becomes $C\log(2d)^B(1+R_F)$. In each case the proper closed set containing the three supports is chosen before $S$ and the Weil functions. The constant $C$ may depend on them.

### Where the terms $8\log N$ and $2\log R$ come from

**Four comparisons.** Outside the two relation exceptions,
`global_height_bound_of_local_bounds` chooses a maximizing chart $c(w)$
by `exists_isMaximizingPair2`. On this chart `hWeightRelation2` supplies
the coordinate bound needed by `HasModulus2`. For each of $K,D,A$, the
point lies off the support. The local lemma `close` shows that the negative
log norms of the chart equations have finite support and differ from their
local heights by at most $\log b_w(N)$
([`P.M95354 106–139`](../Edition/P/Arithmetic/W/WeilFunctionHeightBoundTransfer.lean#L111-L144)).

[`finite_support_and_finsum_error`](../Edition/P/Arithmetic/S/SummedPlaceErrorBounds.lean#L37-L40)
bounds the change in each sum by $2d\log N$. The proof replaces the
$K$ and $D$ sums on the left, the $A$ sum with coefficient $1/(j+1)\le1$
on the right, and the truncated $D$ sum. The fourth comparison works
because taking the minimum with $n_w$ cannot increase the error. After
division by $d$, the four errors cost at most $8\log N$
([`P.M95354 51–79`](../Edition/P/Arithmetic/W/WeilFunctionHeightBoundTransfer.lean#L56-L84)).

**Places above $S$.** The truncated sum keeps $\min\{\ell_D(F,P,w),n_w\}$
at $w\nmid S$. For the other places `transfer_truncated_sum_bound` takes
$T$ to be the part of the finite support of the $D$ equation's negative
log norm lying over $S$. To bound $\sum_{w\in T}n_w$, `exists_modulus_for_places`
takes $p(v)=1$ at infinity and the absolute norm of the maximal ideal
at a finite place. Then $R=2\prod_{v\in S}p(v)$ satisfies $\|R\|_v\ne1$
for every $v\in S$ ([`P.M11458 95–122`](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L101-L128)).
`bound_ne_one_of_liesOver` and `sum_log_bound_le` now give
$\sum_{w\in T}n_w\le2d\log R$. The two normalizations divide by $[F:k]$
and $[k:\mathbb Q]$, leaving $2\log R=2(\log 2+\sum_{v\in S}n_v)$.

<!-- passage-translation:start -->
**Why the factor 2 is needed.** If $S$ consists only of infinite places,
the product of the $p(v)$ is 1. Multiplying by 2 guarantees $R>1$ even in
that case. The [place definitions](../Edition/P/Arithmetic/S/SmoothProperVarietiesAndHeights.lean#L19-L30)
(project-06, `P.M72878 13, 18–24`) keep two quantities separate.
At infinity $p(v)=1$ and the logarithmic weight $n_v$ (`w370835`) is **zero**.

In [the construction](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L103-L109)
(`w414965`, `P.M11458 97–103`), Lean defines $p$, proves positivity by cases,
applies `Finset.prod_pos` and packages $R$ as a positive natural number.
The [norm calculation](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L110-L122)
(`P.M11458 104–116`) goes in opposite directions at the two types of place.

* At infinity $R$ is raised to the positive multiplicity of the place, so
  $\|R\|_v>1$ (106–109).
* At a finite $v\in S$, the ideal norm $p(v)$ divides $R$ (111).
  The equivalence at line 114 reduces $\|R\|_v<1$ to ideal membership.
  The norm belongs to the maximal ideal by `Ideal.absNorm_mem`, so its
  multiple $R$ belongs too (116).

Finally [`Real.log_mul` and `Real.log_prod`](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L123-L128)
(`P.M11458 117–122`) split off $\log 2$ and turn the product into a sum.
For each $v$, $\log p(v)=n_v$ by definition at the finite places and by
$\log 1=0$ at infinity.
<!-- passage-translation:end -->

**Why the common modulus also gives a lower bound.**
[`exists_calibration`](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L171-L201)
(`P.M11458 165–195`) obtains `domainK`, `domainD`, `domainA` from
`bounded_fundamental_domain_modulus2` for $K,D,A$ at `factorialPNat (G g)`,
and $M$ from `local_equation_sum_lower_bound` for $A,a,m,\sigma_0$.
Each modulus divides the common product
`domainK * (domainD * (domainA * (domainA * (M * M))))`.
Reordering these factors gives `HasModulus2` for all three divisors at $N$.

Off the exceptional set, $\sigma_0$ is a unit and $P$ lies off the support
of $A$. Let $x$ be the sum of the negative log norms of $a(c(w))$.
The local equation estimate gives $mx\ge-2d\log M$. If $x\le0$ then
$mx\le x$ since $m\ge1$, so in either sign $x\ge-2d\log M$.
Comparing the sum with the $A$ local heights at `domainA` gives
$h_A\ge-2\log M-2\log(\text{domainA})\ge-\log N$. This explains the two
squared factors in the common product and the bound used below when
$\varepsilon>1$.

### Why the sign of $h_A$ decides the choice of $j$

Write $x$ for the normalized $A$-height $h_A$ above. The rounding step
finds some $j\le J=\lfloor\varepsilon^{-1}\rfloor_+$ such that
$x/(j+1)\le\varepsilon x+\varepsilon\log N$, where $\varepsilon\log N\ge0$
(`P.M11458 205–207`). The coefficient $1/(j+1)$ is what the height bound
supplies, so this inequality is exactly the replacement of that
coefficient by $\varepsilon$, at the price of $\varepsilon\log N$.

If $x\ge0$, take $j=J$. Since $\varepsilon^{-1}<J+1$, we have
$1/(J+1)\le\varepsilon$. Multiplying by $x\ge0$ and then adding the
nonnegative term $\varepsilon\log N$ gives the required inequality
(`P.M11458 210–213`).

If $x\le0$, take $j=0$, so the coefficient is $1$ and the required
inequality is $x\le\varepsilon x+\varepsilon\log N$. When
$\varepsilon\le1$ this follows because $x\le0$ gives
$\varepsilon x\ge x$, and $\varepsilon\log N\ge0$. When $\varepsilon>1$
it needs the modulus clause, which asserts
$-\log N\le x$ for a point outside the exceptional set at level $G(g)$
(`P.M92435 32–36`). Outside $Z_{\max(G(g),B)}$ implies outside that
smaller exceptional set, since these sets grow with the level
(`P.M11458 151–153` and `P.M11458 208`). Then
$\varepsilon x+\varepsilon\log N-x=(\varepsilon-1)(x+\log N)+\log N\ge0$,
which is the case split at `P.M11458 214–218`.

The same $j$ is then fed into the height bound. Its two relation
alternatives are excluded at level $G(g)$ and at a level depending on
$g$, $j$ and $d$ that is at most $B$
respectively, both inside the level $\max(G(g),B)$ already avoided, so
only the height alternative at coefficient $1/(j+1)$ remains
(`P.M11458 219–223`). Dividing the resulting inequality by
$[k:\mathbb Q]$ and using $[F:\mathbb Q]=[F:k][k:\mathbb Q]$ puts the
error term over $[F:\mathbb Q]$, where it is at most the assumed $X$;
the auxiliary $R$ from step 3 is then rewritten by its logarithm and
$W$ and the target inequality are unfolded, leaving a linear consequence
(`P.M11458 224–234`).

### The data package $\Delta$ and the closed exceptional union $Z_e$

**What $\Delta$ records.** In the reading edition, and in `P.M92435 10–24`, a package is a structure with $q+1$ charts
$U_0,\dots,U_q$, $s$ coordinates $t_{ij}$ on each chart, a subtuple $\tau$ of length $\dim V$, a scalar $\varphi$, one
local equation per chart for each of $K,D,A$ (called $\kappa_i,h_i,a_i$), a positive integer $m$, and sections
$\sigma_0,\dots,\sigma_{\dim V}$ of $mA$
([`VojtaTowerData`](../Edition/P/Arithmetic/E/EffectiveHeightInequalityFramework.lean#L16-L30)). The fields also
assert that every chart is nonempty, the atlas has size at most $g$, and $K$ is the
divisor of the top form $\varphi\bigwedge d\tau_i$. The ratios
$\sigma_{\ell+1}/\sigma_0$ are algebraically independent over $k$, and $m\le g$.
The scalar $\varphi$, each chart equation and each section admit polynomial relations
over $\tau$ of size at most $g$. Thus $g$ controls the input descriptions.

**One common $g$ exists.** The existence proof is `setup_exists` (`P.M11458 77–93`; [reading
edition](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L83-L99)). It first obtains $m$ and $\sigma$
from bigness of $A$, then an atlas for the three divisors $K,D,A$ indexed by `Fin 3`, and a coefficient $\varphi$ from
canonicity. The dual-basis input assigns to every element $y$ of the function field a size $sz(y)$ and a nonzero
integral polynomial relation expressing $y$ over $\tau$ at that size. Only finitely many elements occur in the `Sum.elim` range over the
coordinates $t_{ij}$, the three families of chart equations $f_{e,i}$, and the sections $\sigma_\ell$; hence the set
of their sizes is finite and has an upper bound $b$, while $\varphi$ is handled separately by its explicit $sz(\varphi)$ summand. The proof then chooses $g=q+s+m+sz(\varphi)+b$. For a
coordinate, $sz(t_{ij})\le b\le g$; for $\varphi$ the term $sz(\varphi)$ is included explicitly; for an equation or a
section the corresponding size is at most $b$ and $q+s+m+sz(\varphi)\ge0$. The helper `small` upgrades each individual
relation from its own size to size $g$ by monotonicity in the size parameter. The atlas size inequality $q+s\le g$ and
$m\le g$ are immediate from the definition of $g$. This part is conditional on the imported atlas, dual-basis,
canonical-form and bigness inputs; inside `P.M11458` those inputs are hypotheses, and at the end they are supplied by
the named reductions in lines 310–315 of the original file.

The suppliers are assembled in `importedVojtaExplicitProof` (`P.M11458 310–315`;
[reading edition](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L316-L321)).
The atlas input is `atlas_existence_reduction2` applied to `exists_integral_primitive_element`,
`affine_coordinates_exist`, `regular_fraction_on_affine`, and `local_diff_basis_of_fractions` at that same
regular-fraction input. The bigness input is `big_by_reduction`, fed by
`rank_bound_of_denominator_and_aux` at `exists_common_valuation_denominator` and
`trace_is_bounded_polynomial`, together with that atlas, the dual-basis data, and
`valuative_center_exists`. The dual-basis input itself is `absolute_value_and_basis_data.dual`. The rank
and canonical-form inputs are `rank_differentials_eq_dim` and `det_pairing_exists`. In that order, the first five
arguments of [`effective_statement_of_bounds`](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L263-L270) fill the atlas, bigness, dual-basis, rank and form hypotheses of [`setup_exists`](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L83-L84)
(`P.M11458 77–78`).

**Bounded polynomials form a finite box.** By definition
([`Bounded`](../Edition/Statements/VojtaConjecture.lean#L22-L26)), $H$ is bounded at level $e$ when $\deg H\le e$ and
$\sum_{a\in\operatorname{supp}H}|H_a|\le2^e$. Monotonicity is immediate: if $e\le e'$ then $\deg H\le e\le e'$ and
$2^e\le2^{e'}$ (`P.M11458 11–12`;
[`bounded_mono2`](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L17-L18)). Finiteness is the
content of `P.M11458 14–38`
([`bounded_polys_finite`](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L20-L44)). Fix a monomial
exponent $a$ in the support and a variable $i$. The exponent of $i$ is at most the $i$-th partial degree, hence at
most the total degree, hence $<e+1$. Separately, if $a$ is in the support, $|H_a|$ is one nonnegative summand in the
coefficient sum, so $|H_a|\le2^e$; if $a$ is not in the support the coefficient is $0$. Therefore every bounded
polynomial is determined by finitely many integers: its coefficients indexed by exponent tuples in
$\{0,\dots,e\}^{\sigma}$, each lying in the finite interval $[-2^e,2^e]$. The proof makes this an injection into a
finite $\Pi$-box: if two bounded polynomials have the same coefficient function on that box, then at any exponent $a$,
either $a$ lies in one support and the common value is read off from the box, or both coefficients are zero. A subset
of a finite set is finite, so $\{H:\text{$H$ bounded at level $e$}\}$ is finite. In the application
$\sigma=\mathrm{Fin}(\dim V)$ is finite, so no infinite-variable issue arises.

**Definition and closedness of $Z_e$.** For a package $\Delta$,
([`vojtaExceptionalSet`](../Edition/P/Arithmetic/E/EffectiveHeightInequalityFramework.lean#L34-L36); `P.M92435 28–30`)
$Z_e$ is the union of the supports of $K,D,A$, the points missing at least one chart, the points where $\sigma_0$ is
not a unit, and the points where some nonzero $H$ bounded at level $e$ has $H(\tau)$ not a unit. Closedness is proved
in `P.M11458 127–135`
([`exceptionalSet_isClosed`](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L133-L141)) by checking
the pieces separately. Divisor supports are closed: off the support a local equation is a unit, and the unit locus of
a fixed rational function is open, so the support is closed
([`support_isClosed`](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L71-L76)). The missing-chart
locus is a finite union over $i$ of complements of the open charts. The locus where a fixed function is not a unit is
the complement of an open set. Finally, the $H$-locus is a finite union, indexed by the finitely many nonzero bounded
$H$, of complements of unit loci; the code uses finiteness exactly at this point, through `isClosed_biUnion`. A finite
union of closed sets is closed.

**Why $Z_e$ is proper.** The proof that $Z_e\ne X$ is `P.M11458 137–149`
([`exceptionalSet_ne_univ`](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L143-L155)). Suppose
$Z_e=X$. Then the generic point lies in $Z_e$, and every piece of the union must be contradicted there. At the generic
point every nonzero rational function is a unit, because it is regular and its inverse is regular at the generic point
([`generic_point_isUnit`](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L78-L79)). Hence the
generic point is in no divisor support: membership in a support is exactly failure of the local equation to be a unit,
while the relevant chart equations are nonzero by definition of a divisor. It lies in every nonempty chart, because a
nonempty open contains the generic point; nonempty is part of $\Delta$. It also sees $\sigma_0$ as a unit, since
bigness records $\sigma_0\ne0$. The remaining case is the genuinely arithmetic one. If some nonzero bounded $H$ had
$H(\tau)$ not a unit at the generic point, then in fact $H(\tau)=0$ in the function field, for a nonunit at the
generic point must be zero. Mapping coefficients $\mathbb Z\to\mathbb Q$ preserves this vanishing, and algebraic
independence of $\tau$ over $\mathbb Q$ then forces the mapped polynomial over $\mathbb Q$ to be zero. Injectivity of
$\mathbb Z\to\mathbb Q$ gives $H=0$, contrary to the choice of $H$. Thus no piece contains the generic point, so $Z_e$
is a proper closed subset. Properness is therefore reduced to algebraic independence of the chosen $\tau$; it is not
an extra analytic assumption.

**Monotonicity in $e$.** If $e\le e'$ then $Z_e\subseteq Z_{e'}$ (`P.M11458 151–153`;
[`mono`](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L157-L159)). All pieces except the $H$-piece
are independent of $e$. For that piece, boundedness at level $e$ implies boundedness at level $e'$ by `bounded_mono2`,
so the same $H$ witnesses membership in $Z_{e'}$. Consequently avoiding $Z_{\max(G(g),B)}$ implies avoiding both
$Z_{G(g)}$ and $Z_B$, which is used repeatedly below.

**What avoiding $Z_e$ gives for a point.** The lemma `off_exceptional_props` (`P.M11458 155–163`; [reading
edition](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L161-L169)) extracts, for
$P_{\mathrm{pt}}\notin Z_e$, membership in every chart, disjointness from the three supports, $\sigma_0$ a unit at
$P_{\mathrm{pt}}$, and absence of a bounded relation for the evaluated coordinates at every level $e'\le e$. The last
clause is the bridge from scheme theory to the exceptional alternative in the height bounds: if $H$ were a nonzero
polynomial bounded at level $e'$ with $H(P(\tau))=0$, then polynomial evaluation commutes with the point evaluation
(regularity of the $\tau_i$ at a point of a chart is propagated by induction on $H$ in
[`regular_aeval_value`](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L49-L64)), so $H(\tau)$ would
evaluate to $0$ at $P$. A unit cannot evaluate to $0$, so $H(\tau)$ cannot be a unit at $P_{\mathrm{pt}}$; enlarging
$H$ from level $e'$ to level $e$ by monotonicity then puts $P_{\mathrm{pt}}$ in the $H$-piece of $Z_e$, contradiction.
Hence outside $Z_e$ neither exceptional alternative at level $\le e$ can occur.

### From place-dependent divisors to the single divisor $D$

**Two different height statements.** The place-dependent statement is `ParameterizedAtlasPlaceBound` (`P.M12552
11–23`; [reading edition](../Edition/P/Vojta/P/ParameterizedAtlasPlaceBounds.lean#L16-L28)). It has fixed $K$ and $A$
only. Suppose $P$ lies in every chart and the exceptional alternative fails. Choose
maximizing charts $c(w)$ and a finite set $T$ of places of $F$. For each $w\in T$ take
a normal crossings divisor $D_w$ and an equation $h_w$ for it of size at most $g$
on chart $c(w)$. The bound gives $\sum_w\ell_K(c(w))+\sum_{w\in T}(\ell_{D_w}(c(w))-n_w)
\le\frac1{j+1}\sum_w\ell_A(c(w))+\mathrm{err}$. Here $\ell_E$ abbreviates the negative log norm of the chosen chart
equation. The truncated statement instead fixes one divisor $D$ with normal crossings and concludes
$\sum_w\ell_K+\sum_w\ell_D \le\sum_{w\notin S}\min(\ell_D,n_w)+\sum_{w\in S}n_w +\frac1{j+1}\sum_w\ell_A+\mathrm{err}$
(`P.M44786 26–39`;
[`LogDivisorHeightBound`](../Edition/P/Arithmetic/E/ExplicitHypersurfaceAndDivisorHeightBounds.lean#L32-L45)). The
reduction between them is proved in `P.M78198`. The two explicit exponent/error pairs are inputs to that
reduction, not proved there. Their suppliers are traced below.

**The combinatorial splitting lemma.** The heart is the private lemma at `P.M78198 7–39`
([`exists_finset_finsum_sub_le`](../Edition/P/Arithmetic/F/FiniteSupportAndTruncatedPlaceSums.lean#L12-L44)). Let
$l_w=-\log\|P(h(c(w)))\|$ and $n_w$ be the logarithmic place weight, assumed nonnegative. Fix two complementary
predicates $p$ and $q$. If $l$ has finite support, represented by a finset $s$, put $T_1=\{w\in s:p(w)\}$ and
$T=\{w\in s:p(w)\ \text{or}\ n_w<l_w\}$. Then $\sum_w l_w-\sum_{q(w)}\min(l_w,n_w) \le\sum_{w\in
T}(l_w-n_w)+\sum_{w\in T_1}n_w$. The proof is pointwise after rewriting both `finsum`s as sums over $s$. If $p(w)$
holds, the right side contributes $(l_w-n_w)+n_w=l_w$, matching the untruncated term. If $p(w)$ fails but $n_w<l_w$,
the truncated term is $n_w$, so the left contribution is $l_w-n_w$, exactly the term put into $T$. If $p(w)$ fails and
$n_w\ge l_w$, the truncated term is $l_w$, the left contribution is $0$, and no term is needed. Finite support is
essential to turn the infinite sums into these finite case checks.

**Finite support of the chosen local terms.** In the application $l_w$ really has finite support: `P.M78198 41–53`
([`finite_support_selected_neg_log_norm`](../Edition/P/Arithmetic/F/FiniteSupportAndTruncatedPlaceSums.lean#L46-L58))
bounds the support by the union over charts $i$ of the places where the evaluated $h_i$ is nonzero and has norm
$\ne1$. For a fixed nonzero value the product formula makes the latter set finite; for a zero value the set is empty.
This uses the product-formula package `hL`, an input to the reduction, not a new estimate for $h_i$
themselves. Its supplier is traced below.

**Feeding the single divisor $D$ into all places of $T$.** The main reduction (`P.M78198 55–66`;
[`truncated_bounds_from_place_facts`](../Edition/P/Arithmetic/F/FiniteSupportAndTruncatedPlaceSums.lean#L60-L71))
starts from the place-dependent bound for $K,A$. Its exceptional alternative is passed through unchanged. Given charts
$c$ and a finite set $S$ of places of $F$, it applies the splitting lemma with $p(w):=(w\in S)$ and $q(w):=(w\notin
S)$. Thus $T_1$ is the support of $l$ intersected with $S$. The set $T$ adds to $T_1$
the supported places outside $S$ where $n_w<l_w$ and truncation strictly lowers the
local term. For each $w\in T$, take $D_w=D$ and $h_w=h(c(w))$. The normal crossings
hypothesis on $D$ is separate from the package, which supplies the size bound and
the equation on each chart. The place-dependent conclusion becomes
$\sum\ell_K+\sum_{w\in T}(l_w-n_w) \le\frac1{j+1}\sum\ell_A+\mathrm{err}$. Since $T_1\subseteq S$ and all $n_w$ are
nonnegative, $\sum_{w\in T_1}n_w\le\sum_{w\in S}n_w$ by monotonicity of finite sums over subsets. Adding the splitting
inequality and this subset bound, then cancelling the $\sum_{w\in T}(l_w-n_w)$ term, yields precisely the truncated
inequality with the full $\sum\ell_D$ on the left and $\sum_{w\notin S}\min(\ell_D,n_w)+\sum_{w\in S}n_w$ on the
right. No new height estimate has been proved: a place-dependent estimate for $K,A$ plus finite-support bookkeeping
produces the truncated $D$-estimate, with the *same* error term.

**Where the two error shapes come from.** They are the errors of the two imported place-dependent inputs. In the
degree-dependent case the input is `ExplicitAtlasPlaceBound`: $e(g,j,d)=T(g+d,j)$ and
$\mathrm{err}(g,j,d,L)=L+T(g+d,j)$
([`ExplicitAtlasPlaceBound`](../Edition/P/Vojta/P/ParameterizedAtlasPlaceBounds.lean#L36-L37); `P.M12552 30`).
Applying the reduction gives `DegreeDependentLogDivisorBound` (`P.M44786 41–42`), proved at `P.M53072 26`
([`degree_dependent_log_divisor_bound`](../Edition/P/Arithmetic/L/LangBoundsToEffectiveHeightEstimates.lean#L32-L34))
using the explicit place-dependent bound. In the uniform case the input is
`UniformCanonicalHeightBound` (`P.M44786 44–45`). Its two parameters are
$e(g,j,d)=T(g,j)$ and $\mathrm{err}(g,j,d,L)=T(g,j)\bigl(d(1+\log d)^{T(g,j)}+L\bigr)$ ([reading
edition](../Edition/P/Arithmetic/E/ExplicitHypersurfaceAndDivisorHeightBounds.lean#L50-L51)). Applying the same
reduction gives `UniformLogDivisorHeightBound` (`P.M44786 47–48`), proved at `P.M07054 21`
([`uniform_log_divisor_height_bound`](../Edition/P/Arithmetic/U/UniformVarietyHeightEstimates.lean#L26-L28))
using the uniform canonical bound (`P.M07054 18–19`). The Weil-function transfer then
turns these two log-divisor bounds into
global truncated bounds with unchanged $e$ and $\mathrm{err}$: the degree-dependent one is `P.M23771 7–8`
([`main_bound_at_data_size_add_degree`](../Edition/P/Arithmetic/G/GenusShiftedMainBound.lean#L13-L14)), and the
uniform one is `P.M45611 7–9` ([`main_bound_log_power`](../Edition/P/Arithmetic/L/LogPowerMainBound.lean#L12-L14)). At
this stage $d=[F:\mathbb Q]$ and $L=\log|\mathrm{disc}\,F|$ are still unnormalized; normalization is the next step.
The substantive analytic inputs are therefore the two place-dependent bounds and the Weil transfer. `P.M78198` itself
is a reduction that preserves the error term exactly.

**Who supplies the degree-dependent pair.** The pair $e(g,j,d)=T(g+d,j)$ and $\mathrm{err}=L+T(g+d,j)$ is the definition of `ExplicitAtlasPlaceBound` ([reading edition](../Edition/P/Vojta/P/ParameterizedAtlasPlaceBounds.lean#L36-L37), `P.M12552 30`). It is proved, not assumed.

The supplier is `explicit_atlas_place_bound` ([reading edition](../Edition/P/Vojta/E/ExplicitAtlasBoundConclusionsPart3.lean#L60-L62), module `P.M18308`), the first component of `assemble_explicit_atlas_bounds` applied to five inputs: the jump iterate property, the bounded parameter data, the absolute value and basis data, and the atlas arithmetic assembly inputs, and the explicit tangent minor estimate.

Those inputs stay cited by statement here. The call site is `degree_dependent_log_divisor_bound` ([reading edition](../Edition/P/Arithmetic/L/LangBoundsToEffectiveHeightEstimates.lean#L32-L34), `P.M53072 26`), which feeds this bound and the product-formula package into the reduction.

So the degree enters the tower argument as $g+d$ because the supplied place bound is stated at that size. The reduction only preserves it.

**Who supplies the uniform pair.** The pair $e(g,j,d)=T(g,j)$ and $\mathrm{err}=T(g,j)\bigl(d(1+\log d)^{T(g,j)}+L\bigr)$ is the definition of `UniformCanonicalHeightBound` ([reading edition](../Edition/P/Arithmetic/E/ExplicitHypersurfaceAndDivisorHeightBounds.lean#L50-L51), `P.M44786 44–45`).

Its supplier is `uniform_canonical_height_bound` ([reading edition](../Edition/P/Arithmetic/U/UniformVarietyHeightEstimates.lean#L23-L24), `P.M07054 18–19`). That proof has two parts.

First, `explicit_atlas_point_bounds` ([reading edition](../Edition/P/Vojta/A/AtlasHeightAndDiscriminantEstimates.lean#L24-L32), module `P.M26293`) gives the same shape of bound at a smaller auxiliary bound in place of $T(g,j)$.

Second, `height_bounds_of_tower_majorant` ([reading edition](../Edition/P/Arithmetic/T/TowerMajorantForHeightErrors.lean#L39-L40), module `P.M82060`) replaces `auxiliaryBound5` by $T(g,j)$. Its [comparison lemma](../Edition/P/Arithmetic/T/TowerMajorantForHeightErrors.lean#L27-L35) works for any pointwise larger bound. The replacement is safe for three reasons, proved in the same module.

A larger exceptional level only weakens the exceptional alternative, since boundedness at the smaller level implies boundedness at the larger one. The error expression grows with the bound, because $1+\log d\ge1$ and $L\ge0$. The discriminant term is nonnegative because the discriminant is a nonzero integer.

The needed comparison, auxiliary bound at most $T(g,j)$, is `level_step_le_tower_bound` ([reading edition](../Edition/P/Arithmetic/E/ExplicitTowerParameterBounds.lean#L23-L24), module `P.M28852`), proved from the base growth input. The three helper proofs behind this paragraph are traced next.

This is where uniformity in $d$ is bought: the tower argument stays $g$, and the degree moves into the error factor $d(1+\log d)^{T(g,j)}$.

**How the atlas point bound is assembled.** The proof of `explicit_atlas_point_bounds` ([reading edition](../Edition/P/Vojta/A/AtlasHeightAndDiscriminantEstimates.lean#L24-L32)) starts from three inputs. The bounded parameter data gives an implicit derivative height bound after nine iterates of the base growth function, at the trivial growth hypothesis.

The tangent and radical bounds supply the frame estimates. Point bounds from the implicit height bound combine the two. The atlas frame transfer then moves those point bounds onto charts ([reading edition](../Edition/P/Vojta/A/AtlasHeightAndDiscriminantEstimates.lean#L15-L22)). That transfer is itself an assembly.

First `assemble_constraint_reduction` uses the product-formula data and the `reg` and `equation2` fields of `jump_iterate_property`. Its output gives the local place bounds. Then `assemble_atlas_frame_transfer` combines the product-formula and dual basis data with local point realization, integrality, germ membership, the finite cardinality and dual basis weight bounds, the local place bounds, the log Jacobian witness, the parameter height bound and the log Jacobian estimates.

With the transfer applied, the proof unfolds the auxiliary bound and absorbs the linear terms in the error bound. Each transfer input stays cited by statement here. What the passage fixes is the wiring: implicit height plus tangent frames gives point bounds, the transfer gives chart bounds, and absorption gives the stated auxiliary shape. The three helpers behind that wiring are traced next.

The tangent and radical bounds are themselves an assembly ([reading edition](../Edition/P/Arithmetic/P/PointBoundsFinalAssembly.lean#L27-L31)). One frame theorem takes a tuple of stage results. The stages are specialised generators, the kernel alternative, the auxiliary alternative, and the elimination step.

Then come the zero stage height bound, the initial system, and the successive product step. The last stages are iterated descent to the exceptional set, the tangent bound from a determinant bound, the nonvanishing extension, and the main point bound. No new estimate enters at this step. The stage proofs stay cited by statement.

Point bounds from the implicit height bound work in two steps ([reading edition](../Edition/P/Vojta/I/ImplicitCoordinateHeightTransfer.lean#L16-L41)). First, each dependent coordinate has log height at most $G(b)$ times the sum of the field degree and the independent log heights. The implicit bound needs one nonvanishing derivative.

If every coefficient condition failed, the diagonal derivative would vanish at the point. The off diagonal derivatives vanish by specialization. So a whole row of the tangent matrix would be zero. Its determinant would vanish, against the tangent data. Clearing the degree denominator gives the stated bound.

Second, the tangent minor bound is applied at an enlarged parameter ([reading edition](../Edition/P/Vojta/I/ImplicitCoordinateHeightTransfer.lean#L43-L88)). The enlargement is $n+2^\beta(1+2^\beta G(2^\beta))$. It absorbs the number of dependent coordinates and the implicit factor $G(2^\beta)$.

Bounded relations at level $2^\beta$ stay bounded at the enlarged level, since $2^\beta\le2^{2^g}$. Summing the dependent height bounds gives a total height at most $(1+BK)(J+d)$, with $B=2^\beta$, $K=G(B)$, $J$ the independent height sum, and $d$ the degree. Dividing by $g+1$ leaves at most $(J+d)/B$. The leftover degree term is the final $+d$ in the error shape.

Absorption of the linear terms is a comparison of error shapes ([reading edition](../Edition/P/Vojta/D/DivisorHeightEstimateAssembly.lean#L15-L46)). Take natural numbers $X,T,Y,d$ with $X+T\le Y$ and $d\ge1$, and a real number $L\ge0$. The base $1+\log d$ is at least one, so the bracket $d(1+\log d)^X+L$ grows with $X$. The degree $d$ also sits below that bracket.

Hence $X$ times its bracket plus $dT$ is at most $(X+T)$ times the bracket at $Y$, and then at most $Y$ times its bracket. In the main lemma the exceptional alternative only weakens. Both the degree bound and the coefficient bound $2^{\text{level}}$ grow with the level. The extra error terms $d$ and $dT$ combine into $d(T+1)$.

Raising the bound from $X$ to $X+Z+T+1$ absorbs them. Nonnegativity of the log discriminant comes from the discriminant being a nonzero integer.

**How the majorant transfer works.** The replacement lemma `majorant_transfer_of_le` ([reading edition](../Edition/P/Arithmetic/T/TowerMajorantForHeightErrors.lean#L27-L35)) takes any two bound functions with the first below the second at every size and level. It applies the place bound at the smaller bound and keeps the same charts, places, divisors, and equations.

Only two things change. The exceptional alternative weakens: both bounds inside it grow with the parameter, the second by monotonicity of powers of two.

The error term grows: `mul_majorant_mono` ([reading edition](../Edition/P/Arithmetic/T/TowerMajorantForHeightErrors.lean#L17-L25)) shows the product of the bound with the degree and discriminant factor is monotone, since $1+\log d\ge1$, the degree is at least one, and the log discriminant is nonnegative.

That sign fact is `log_abs_discr_nonneg39` ([reading edition](../Edition/P/Arithmetic/T/TowerMajorantForHeightErrors.lean#L14-L15)): a nonzero integer has absolute value at least one, so its log is nonnegative.

The named transfer `height_bounds_of_tower_majorant` ([reading edition](../Edition/P/Arithmetic/T/TowerMajorantForHeightErrors.lean#L39-L40)) is this lemma at the auxiliary bound below and the tower bound above. No new place estimate enters. The same bound is restated at a larger parameter.

**How the level growth bound is proved.** The comparison `level_step_le_tower_bound` is `level_growth_bound` applied to the base growth input. Its proof ([reading edition](../Edition/P/Arithmetic/L/LevelGrowthTowerBound.lean#L45-L69)) first fixes the endpoint weight $W$ at level five.

That weight is at least $10^{15}$, at least $g+1$, and above the level three and level four weights ([reading edition](../Edition/P/Arithmetic/L/LevelGrowthTowerBound.lean#L21-L26)). Next, two raised to the log size budget sits below $(j+2)$ raised to a first-level tower at $W+2$ ([reading edition](../Edition/P/Arithmetic/L/LevelGrowthTowerBound.lean#L28-L40)).

The base growth hypothesis then bounds nine iterates of the growth function at that budget. The proof keeps the height of `expTower 1` fixed in the exponent of $j+2$. Each sum or product increases its argument by one. The fifth power adds three because $5\le 2^3$, and the factor $10^{15}$ adds one more ([reading edition](../Edition/P/Arithmetic/L/LevelGrowthTowerBound.lean#L70-L90)).

The closing steps fold the level three and level four tower terms into the height three tower and use $W+78\le2W$, which holds since $W\ge10^{15}$ ([reading edition](../Edition/P/Arithmetic/L/LevelGrowthTowerBound.lean#L91-L97)). The tower arithmetic lemmas used at each absorption step stay cited by statement here.

The content is bookkeeping: every term in the auxiliary bound is dominated by the tower bound, with room to spare.

**Who supplies the product-formula package.** In the reduction, `hL` has type `ProductFormulaProperties` and is used three times.

It gives finite support of the selected local terms: for a fixed nonzero value, the places where its norm differs from $1$ form a finite set ([reading edition](../Edition/P/Arithmetic/F/FiniteSupportAndTruncatedPlaceSums.lean#L46-L58), `P.M78198 41–53`).

It gives nonnegativity of every place weight $n_w$, by specializing both positive integer arguments to $1$ ([reading edition](../Edition/P/Arithmetic/F/FiniteSupportAndTruncatedPlaceSums.lean#L63-L63)). It also gives [norm zero at zero](../Edition/P/Arithmetic/P/PairToAtlasTransferStatements.lean#L18-L20). Since Lean defines $\log 0=0$, a zero value contributes nothing to the support.

The reduction statement itself takes the package as its first argument ([reading edition](../Edition/P/Arithmetic/V/VarietyHeightReductionStatements.lean#L27-L28), module `P.M53534`).

At both call sites the package is the same packaged field, `arithmetic_proof_inputs.slot_optional_label_card_le` ([reading edition](../Edition/P/Arithmetic/L/LangBoundsToEffectiveHeightEstimates.lean#L32-L34) and [reading edition](../Edition/P/Arithmetic/U/UniformVarietyHeightEstimates.lean#L26-L28)).

That field is filled from `absolute_value_and_basis_data.slot_optional_label_card_le` in the ingredient record ([reading edition](../Edition/P/Arithmetic/A/AssembledIngredientsAndGermBound.lean#L44-L60), module `P.M54961`). Its [type](../Edition/P/Arithmetic/M/MainAtlasBoundsAssembly.lean#L43) identifies it as the product-formula package.

**How the package is proved.** In the project-06 assembly the field is [`rational_places_facts_hold`](../Edition/P/Vojta/A/AtlasAndTranscendenceBasisAssemblyPart3.lean#L66-L68) (`P.M80866 61–63`). Its proof ([reading edition](../Edition/P/Arithmetic/R/RationalPlacesFactsProof.lean#L18-L28), `P.M08817 12–22`) only collects one lemma for each clause of [`ProductFormulaProperties`](../Edition/P/Arithmetic/P/PairToAtlasTransferStatements.lean#L18-L26). A place $w$ is an infinite place $v$, with $\|x\|_w=|x|_v^{m_v}$ and $m_v\in\{1,2\}$, or a finite place with its normalized absolute value. Then $\mathrm{bound}_w(N)=\max(\|N\|_w,\|N\|_w^{-1})$, and the weight $n_w$ is $0$ at infinity and $\log\mathrm N\mathfrak p$ at a finite place ([definitions](../Edition/P/Arithmetic/S/SmoothProperVarietiesAndHeights.lean#L19-L32)).

- **Norm laws** ([reading edition](../Edition/P/Arithmetic/N/NormalizedPlaceNormLaws.lean#L21-L72), `P.M75334 16–67`). Multiplicativity, inverses, nonnegativity and vanishing hold place by place. The weak triangle inequality $\|x+y\|_w\le\mathrm{bound}_w(2)\max(\|x\|_w,\|y\|_w)$ raises $|x+y|_v\le2\max$ to the power $m_v$ at an infinite place, where $\mathrm{bound}_w(2)\ge2^{m_v}$. At a finite place it is the ultrametric inequality, and $\mathrm{bound}_w(2)\ge1$.
- **Integer bounds** ([reading edition](../Edition/P/Arithmetic/I/IntegerPlaceBoundProperties.lean#L32-L81), `P.M32194 18–67`). The bound is $N^{m_v}$ at an infinite place and $|N|_v^{-1}$ at a finite one, so it is at least $1$ and multiplicative in $N$. If it is not $1$ at a finite place, then $\mathfrak p$ divides $N$ to some order $m\ge1$ and $|N|_v^{-1}=\mathrm N\mathfrak p^{m}$. So $n_w=\log\mathrm N\mathfrak p\le\log\mathrm{bound}_w(N)$.
- **Product formula** ([reading edition](../Edition/P/Arithmetic/L/LogarithmicPlaceProductFormula.lean#L27-L45), `P.M70594 22–40`). For $x\ne0$ only finitely many places have $\|x\|_w\ne1$, and $\sum_w\log\|x\|_w=0$ is the logarithm of Mathlib's product formula `prod_abs_eq_one`.
- **The total bound** ([reading edition](../Edition/P/Arithmetic/T/TotalLogarithmicIntegerBound.lean#L58-L84), `P.M07997 42–68`). Here $\log\mathrm{bound}_w(N)=|\log\|N\|_w|$. At the infinite places this is $m_v\log N$, which sums to $[F:\mathbb Q]\log N$. At a finite place $\|N\|_w\le1$, so it is $-\log\|N\|_w$, and the product formula makes that sum $[F:\mathbb Q]\log N$ as well. Together they give $2[F:\mathbb Q]\log N$.
- **Heights as place sums** ([reading edition](../Edition/P/Arithmetic/L/LogHeightAsPlaceSum.lean#L52-L71), `P.M31142 35–54`). Mathlib's `mulHeight_eq` writes the multiplicative height as a product over places. Taking logarithms and moving the power $m_v$ inside the maximum gives $\log H(x)=\sum_w\log\max_i\|x_i\|_w$.

### Normalization and forgetting $\Delta$

**Monotonicity of the tower bound.** The normalization assumes $T$ is monotone in both arguments: $b\le b'$ and $j\le
j'$ imply $T(b,j)\le T(b',j')$ (`P.M11458 257–259`;
[`effective_statement_of_bounds`](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L263-L268)). For
the concrete tower $T(b,j)=E_3\bigl((j+2)^{2^{2\cdot10^{15}(b+1)^5}}\bigr)$ (`P.M12552 28`;
[`atlasPlaceTowerBound`](../Edition/P/Vojta/P/ParameterizedAtlasPlaceBounds.lean#L34-L34)), monotonicity is proved at
`P.M11458 301–307` by induction on the exponential tower height: raising the base $j+2$ and raising the exponent
$2\cdot10^{15}(b+1)^5$ both preserve the inequalities, and exponentiation by $2$ and then threefold iteration preserve
them again. Since the rounding step chooses $j\le J=\lfloor\varepsilon^{-1} \rfloor_+$, monotonicity in $j$ replaces
the unknown $j$ by the fixed $J$ in the final exceptional level. Monotonicity in $b$ is used differently in the two
rows, as follows.

**Removing both exceptional alternatives.** The assembly lemma `height_inequality_of_bound` (`P.M11458 197–234`;
[reading edition](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L203-L240)) takes as hypotheses,
for every $j\le J$, the bounds $e(g,j,d)\le B$ and $\mathrm{err}(g,j,d,L)\le dX$, where $d=[F:\mathbb Q]$. It assumes
$P$ lies outside $Z_{\max(G(g),B)}$. By monotonicity of $Z_e$, this excludes the level-$G(g)$ alternative used for the
coordinate bound and the level-$e(g,j,d)$ alternative, because $e(g,j,d)\le B\le\max(G(g),B)$. Only then can the
global truncated bound be invoked. After dividing by $[k:\mathbb Q]$ and using $[F:\mathbb Q]=[F:k][k:\mathbb Q]$, the
error term becomes $\mathrm{err}/d\le X$. A bound $B$ valid for every $j\le J$
allows the exceptional set to be fixed before the point determines which $j$ to use.

**Bounded-degree row.** Here $e(g,j,d)=T(g+d,j)$ and $\mathrm{err}=L+T(g+d,j)$, with $L=\log|\mathrm{disc}\,F|$.
Assume $[F:k]\le r$ and set $B=T(g+r[k:\mathbb Q],J)$. Then $d=[F:k][k:\mathbb Q]\le r[k:\mathbb Q]$, so $g+d\le
g+r[k:\mathbb Q]$; monotonicity in both arguments gives $T(g+d,j)\le B$ for $j\le J$ (`P.M11458 274–279`). Writing
$R_F=L/d$, one has $dR_F=L$ and $d\ge1$, hence $\mathrm{err}=L+T(g+d,j)\le L+B\le d(R_F+B)$. So one may take $X=R_F+B$
in the assembly lemma, and adding back the Weil error $W$ gives the displayed error $R_F+B+W$. This is exactly the
calculation at `P.M11458 271–279` ([reading
edition](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L277-L291)). The point is that the degree
$d$ is absorbed by the factor $d$ in front of $X$; no logarithmic power of $d$ is needed once $[F:k]$ is bounded by
the fixed $r$.

**All-degrees row and the key logarithm inequality.** Here $e(g,j,d)=T(g,j)$ and $\mathrm{err}=T(g,j)\bigl(d(1+\log
d)^{T(g,j)}+L\bigr)$, still with $d$ now unbounded. Set $B=T(g,J)$. Monotonicity in $j$ gives $T(g,j)\le B$ for $j\le
J$ (`P.M11458 280–285`). Dividing by $d$ and writing $L=dR_F$ gives $\mathrm{err}/d=T(g,j)\bigl((1+\log
d)^{T(g,j)}+R_F\bigr) \le B\bigl((1+\log d)^B+R_F\bigr)$, using $1+\log d\ge1$ to increase the exponent from $T(g,j)$
to $B$. The remaining step is purely real-analytic and is isolated as `P.M11458 242–255`
([`log_power_bound_aux`](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L248-L261)): for $d\ge1$,
$x\ge0$, $c\ge0$, $B\bigl((1+\log d)^B+x\bigr)+c \le2^B(B+c)\log(2d)^B(1+x)$. Its proof starts from $1+\log
d\le2\log(2d)$: indeed $\log(2d)=\log2+\log d$, $\log d\ge0$, and $2\log2>1$, so $1+\log d\le2\log2+2\log d$.
Raising to the $B$-th power gives $(1+\log d)^B\le(2\log(2d))^B=:y$, and $y\ge1$. Writing $u=(1+\log d)^B$, the
desired inequality follows from $Bu\le By$, $Bx\le Bxy$, $c\le cy$, and the remaining nonnegative cross terms
$(B+c)xy$; the Lean proof packages these as the `nlinarith` hints with $y-1\ge0$, $c\ge0$, and $x\ge0$. The factor
$2^B$ is now transparent: it is the $2$ in $2\log(2d)$ raised to the $B$-th power, separated from $\log(2d)^B$ by
multiplicativity of powers. Applying the auxiliary inequality with $x=R_F$ and $c=W$ (which is nonnegative by
`P.M11458 237–239`) gives $\mathrm{err}/d+W\le2^B(B+W)\log(2d)^B(1+R_F)$, which is the all-degrees error. Note the
mechanism: increasing the exponent to $B$ is harmless only because the base $1+\log d$ is at least $1$; replacing
$1+\log d$ by $2\log(2d)$ then creates both the harmless constant $2^B$ and the logarithm that survives in the
statement.

**Forgetting $\Delta$ and the quantifier order.** The final theorem (`P.M11458 287–297`;
[`uniform_of_effective`](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L293-L303)) starts from the
effective statement, which provides, for the given $K,D,A$, some $g$ and a package $\Delta$, together with closedness
and properness of every $Z_e$. It chooses this one $\Delta$ once and for all. It then defines $Z$ to be
$Z_{\max(G(g),B)}$ for the appropriate $B$: in the bounded-degree case, for each fixed $r$, $B=T(g+r[k:\mathbb Q],J)$;
in the all-degrees case $B=T(g,J)$, and $B$ is returned as part of the conclusion. Properness of $Z$ is properness of
$Z_e$ as a closed subset, and the three supports are contained in $Z$ because they are the first three pieces of its
defining union. Only after this $Z$ (and, in the all-degrees case, $B$) has been fixed does the proof quantify over
$S$ and over the three Weil functions: the common modulus $N$ is obtained at that stage, and the constant $C$ is then
$B+W$ in the bounded-degree case or $2^B(B+W)$ in the all-degrees case, with $W$ depending on $S$ and $N$. This is
exactly the quantifier pattern of `VojtaBothDegrees`
([`VojtaBothDegrees`](../Edition/Statements/VojtaConjecture.lean#L347-L359)): $\forall\varepsilon>0$, then (for
bounded degree) $\forall r\,\exists Z$, or (for all degrees) $\exists Z\,\exists B$, and only then $\forall
S\,\forall\,l_K,l_D,l_A\,\exists C\,\forall F\,\forall P\notin Z$. In particular $Z$ may depend on $K,D,A,\varepsilon$
and, in the bounded case, on $r$; it may not depend on $S$, on the Weil functions, on $F$, or on $P$. The constant $C$
may depend on $S$ and the Weil functions (through $N$ and $W$), but not on $F$ or $P$. Forgetting $\Delta$ therefore does not weaken the conclusion with respect to
the point: the exceptional set is fixed before the point field and the point are ever mentioned. The concrete tower
functions are inserted at `P.M11458 310–317` ([reading
edition](../Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean#L316-L323)), giving the proof-side
`uniformHeightStatement`. The adapter described above transfers this result
to `VojtaBothDegrees`.

Use parts 7 and 8 of the [source archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and the [inventory command](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --read . project-06 P.M44786 | cat -n | sed -n '26,48p'
python3 scripts/inventory.py --read . project-06 P.M11458 | cat -n | sed -n '197,234p'
```
