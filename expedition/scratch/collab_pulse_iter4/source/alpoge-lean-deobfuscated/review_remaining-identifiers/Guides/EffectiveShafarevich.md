# Effective Shafarevich for curves

The [entry point](../EntryPoints/project-02/EffectiveShafarevich.lean#L15-L21) gives a plane equation over the original number field. The main step is to replace a spanning family of functions by another whose multiplication coefficients have smaller heights. A separate projection argument turns the improved family into two generators and one equation.

This guide follows project 02 of the Alpöge–Anonymous–Claude source. The references are to original line numbers. It records a reading of the argument without a new Lean build or independent verification.

## What the bound controls

Let $C/F$ be a smooth proper geometrically integral curve of genus $g\ge2$ over a number field of degree $d$. Let $S$ be **any** finite set of finite primes of $F$ outside which $C$ has good reduction. Put

$$
b=g+d,\qquad n=8g-8,\qquad
D(S)=1+\frac{1}{d}\sum_{\mathfrak p\in S}\log N\mathfrak p
+\log|\operatorname{disc}F|.
$$

Only the prime sum is divided by $d$. There are $u,v\in K=F(C)$ and an irreducible polynomial $P\in F[X,Y]$ such that

$$
F(u,v)=K,\qquad P(u,v)=0,\qquad \deg_{\rm tot}P\le n,
$$

$$
\sum_{\alpha\in\operatorname{supp}P}
\frac{\operatorname{logHeight}_1(P_\alpha)}{d}
\le \operatorname{ack}(28,b+5)\,D(S).
$$

The sum treats the coefficients separately. Rescaling an equation can affect it. The conclusion is existential and concerns the function field. The plane curve can have singularities, and the statement requires neither a rational point on $C$ nor a good integral plane equation outside $S$ (`Statements.EffectiveShafarevich 15`, `Statements.EffectiveShafarevich 25–30` and `Statements.EffectiveShafarevich 93–100`).

For example, for a genus-two curve over $\mathbb Q$ with good reduction away from $2,3$, the degree bound is $8$ and the sum is bounded by $\operatorname{ack}(28,8)(1+\log 6)$. The theorem supplies no count of isomorphism classes in this conclusion.

## From a smooth model to a function field

The public genus is the dimension of the intersection, over the points of $C$, of the spaces spanned by $a\,du$ for $a,u$ in the local ring. Good reduction at a prime means a smooth proper scheme over its valuation ring whose generic fiber is identified by a pullback square (`Statements.EffectiveShafarevich 42–57` and `Statements.EffectiveShafarevich 67–81`).

`Statements.EffectiveShafarevichDefinitions 12–37` converts between the two curve structures and checks the height, plane model and conductor definitions. Follow `Statements.EffectiveShafarevichProved 1–4` to `P.M01366 7`. There are two inputs.

* **Transfer of geometry.** `P.M38697 181` supplies the results collected at `P.M65371 172–189`. In `P.M07611 48–72` the proof extends constants to $\overline F$, producing a field $L$ in a pushout with $K$ and $\overline F$. It identifies its genus and transports reduction at each prime outside $S$. A reduction includes a function from $K$ whose residue stays transcendental and preserves the degree of the associated extension. It also preserves genus, and residues from $K$ generate the reduced field over its new constants (`P.M87205 40–56` and `P.M87205 80–83`).
* **A bound for that field data.** `P.M11876 20–27` asks for the plane model over $F$ with generators in $K$, even though the hypotheses involve $L$. `P.M35885 28–35` gives the factor $\operatorname{ack}(28,b+5)$.

One subtlety in the transfer is the genus comparison. For a nonconstant $\phi$ and sufficiently large $m$, a space of functions integral over $k[\phi]$ and, after division by $\phi^m$, integral over $k[\phi^{-1}]$ has dimension $m[L:k(\phi)]+1-g$ (`P.M37681 13–18`). `P.M07611 14–46` identifies this space with the divisor space for $m$ times the pole divisor of $\phi$. Comparing the two large-degree dimension formulas identifies the genera.

### Why the two genus formulas agree

<!-- passage-translation:start -->
The reduction uses [`genus_eq_of_has_genus`](../Edition/P/Curves/S/ShafarevichReductionToGeometricData.lean#L20-L52)
twice, once for each field in the comparison at
[the end of the base change argument](../Edition/P/Curves/S/ShafarevichReductionToGeometricData.lean#L62-L70).
Here is the proof in project 02, `P.M07611:14–46`.

Let $k$ be algebraically closed and $L$ a field over $k$. The theorem
assumes `w739279 : w508443` (properties of integral closure in the two
charts) and the [genus condition](../Edition/P/GeometricBounds/F/FunctionFieldDifferentialBounds.lean#L19-L24)
`w782387 k L g`. The latter supplies a nonconstant $\phi\in L$, proves it
transcendental and gives $d=[L:k(\phi)]<\infty$. For all sufficiently large
$m$ it gives

$$
\dim_k V_m+g=md+1,
$$

where $V_m$ is the **span** of the functions $f$ integral over $k[\phi]$
for which $f/\phi^m$ is integral over $k[\phi^{-1}]$ (`P.M37681:13–18`).

The other definition of genus uses [the dimension of a divisor space](../Edition/P/AdditionalResults/F/FunctionFieldPlacesDivisorsAndMorphisms.lean#L59-L62).
If $D$ has sufficiently large degree, it gives
$\dim_k L(D)+g_{\rm div}=\deg D+1$.
[The genus theorem](../Edition/P/AdditionalResults/F/FunctionFieldGenusAndDivisorSpaces.lean#L159-L161)
unfolds `genus2` to the chosen witness of the `Genus2` property, so it
supplies a threshold $N$ for this formula. In the proof, one $m$ is large
enough for both calculations. The proof combines the eventual
Riemann–Roch formula with $m\ge N^{\rm nat}$
([lines 25–26](../Edition/P/Curves/S/ShafarevichReductionToGeometricData.lean#L25-L26)).
The divisor $D=m\,\operatorname{div}(\phi)^-$ has degree $md$ (line 28).
Since $0<d$ by `finrank_pos` (line 49), $N\le N^{\rm nat}\le m\le md=\deg D$,
so the threshold applies to $D$ (lines 50–52).

**Why is $V_m=L(D)$?** Lines 29–39 compare the two valuation conventions
at one place $P$, through the equivalence of $P$'s valuation with the
valuation of its valuation subring. The coefficient of $D$ at $P$ is
$m\max(-v_P(\phi),0)$, or $m$ times the pole order of $\phi$. If
$v_P(\phi)\ge0$, then $\phi$ has no pole at $P$, the maximum
$\max(1,v(\phi))$ is $1$, and the condition is just $v(f)\le1$. Otherwise
$v_P(\phi)<0$, the maximum is $v(\phi)$, and the bound permits a pole of
order at most $m$ times the pole order of $\phi$. These are exactly the
multiplicities in $D$.

Lines 40–48 lift this calculation to equality of spaces. The integral
closure hypothesis converts membership in the span to a condition over
valuation subrings. In the reverse direction, the top valuation subring
is automatic since its valuation is at most $1$, and any other eligible
valuation subring comes from a place. With the spaces identified, lines
49–52 rewrite the divisor formula using $\deg D=md$ and
$\dim_k V_m$, and `omega` closes the now-identical integer equations, so
$g_{\rm div}=g$.
<!-- passage-translation:end -->

## A family whose products have controlled coefficients

Here is the path through `P.M89177 30–41`. First enlarge $S$ to $S'$ by adding primes dividing $c!$, where $c=8n^4$. Outside $S'$ all integers from $1$ through $c$ are units locally. The cost is

$$
D(S')\le (1+\log(c!))D(S)
$$

by `P.M97651 16` and `P.M08139 51–65`.

Choose a transcendental $x\in K$. Write $V_j$ for the space in $K$ obtained by pulling back the divisor space for $j\,\operatorname{div}(dx)$ in $L$. This is the description of regular $j$-differentials by their coefficients relative to $(dx)^j$ (`P.M77348 24–37` and `P.M28183 16–22`). The proof uses $V_4$, of dimension $7(g-1)$, with a family $e$ of length $(d+1)7(g-1)$. It starts from a basis, chooses local generators agreeing with that basis away from finitely many primes, then constructs a single spanning family matching the required local modules outside $S'$ (`P.M74425 49–78` and `P.M74425 104–117`).

The assertion about $e$ at height $J$ has three parts (`P.M54927 69–91` and `P.M44847 29–31`).

1. Its $F$-span is $V_4$.
2. There is a single linearly independent family $(b_j)$ in $K$ such that each product of $n$ members of $e$, repetitions allowed, can be written $\sum_j T_j b_j$ with each $T_j\in F$ of absolute logarithmic height at most $J$.
3. At each prime outside $S'$ the local span agrees with the prescribed module of integral sections.

The initial construction supplies some $J$. An estimate independent of that first choice is essential.

## Why halving works

Write $H^{[i]}$ for $i$-fold iteration of a function $H$ and $D'=D(S')$. The input `P.M84485 55–57` takes a sufficiently large $J$ and gives lattice and norm estimates at scale $J/m$. These involve both $V_4$ and $V_{4n}$. In particular multiplication sends the product of $n$ elements of the first lattice into the second, with a corresponding norm inequality at infinity (`P.M54927 93–103`).

This input comes from `P.M49663 37–68`. Its arithmetic hypothesis includes a bound on the negative sum of local logarithms of selected nonzero values. The selection may vary with the place. Under the polynomial and height hypotheses the sum is strictly less than $J/s$ (`P.M43401 11–14` and `P.M56052 13–23`). The passage from those hypotheses to the lattice estimates is a substantive input to the descent.

In `P.M07251 63–98` the three iteration counts are $i+20$, $i+24$ and
$i+30$. Take $i=0$ here and write $H$ for the growth function. Set
$C_0=H^{[20]}(b)$, $m=4C_0$ and $B=H^{[24]}(b)D'$. The growth estimates give
$1\le C_0$ and $4C_0\le H^{[23]}(b)\le H^{[24]}(b)$. Since $D'\ge 1$,
every $J\ge B$ satisfies $0<4C_0D'\le J$.

At such a $J$ the uniform threshold hypothesis supplies a lattice pair
at scale $J/(4C_0)$. Converting it back to generators (`P.M07251 19–25`)
gives a new bound of

$$
C_0\left(\frac{J}{4C_0}+D'\right)
=\frac J4+C_0D'\le\frac J2.
$$

The first term uses $C_0>0$ to cancel $C_0$. The second fits into the
remaining $J/4$ because $4C_0D'\le J$.

### The halving step, in detail

The lemma behind the descent (`P.M26877 12–34`) works for any predicate
$P:\mathbb R\to\mathrm{Prop}$ and any positive threshold $B$. Start with
a witness $P(J_0)$. If $P(J)$ and $B\le J$ always imply $P(J/2)$, then
some $J\le B$ satisfies $P(J)$.

The proof keeps two possibilities open by induction on $k$. Either a
witness at or below $B$ has already appeared, or $P(J_0/2^k)$ holds, where
$J_0$ is the first witness. At each successor step, if $J_0/2^k\le B$ the
first alternative applies. Otherwise the halving hypothesis applies at that
value and gives $P(J_0/2^{k+1})$.

Termination is explicit. Choose a natural number $k>J_0/B$. Since
$B>0$ and $k\le 2^k$, we have $J_0<kB\le 2^k B$. Dividing by $2^k>0$
gives $J_0/2^k\le B$, so either alternative at this $k$ supplies a witness.

In the application, $P(J)$ says that some family $e$ satisfies
`IsIntegralSpanningBasis J e` (`P.M07251 81–96`). Increasing the bound keeps
the same family. Only the size estimate changes. The span and local
unit-sublattice conditions stay fixed (`P.M26877 36–38`). This monotonicity
lets us use the displayed estimate to get $P(J/2)$, even if the new bound
is smaller. Once the lemma yields $J\le B$, the same reasoning gives the
looser bound $H^{[30]}(b)D'$ used for projection (`P.M07251 97–98`).

### How power sums bound a norm

One step inside those lattice estimates bounds the size of a function $u$ at an
infinite place. The matrix height $N_v(u)$ is attained at one conjugate
$z_{a_0}$, and every conjugate satisfies $|z_a|\le|z_{a_0}|$. Evaluating the
trace polynomial of $u^{j+1}$ at the scaled evaluation point gives the power
sum $p_{j+1}=z_1^{j+1}+\cdots+z_r^{j+1}$, where $r$ is the frame degree. If
$u$ has pole bound $D$, that trace polynomial has degree at most
$(j+1)D\le nD$ for $0\le j<r\le n$. If every coefficient has absolute
value at most $A$, summing the $nD+1$ possible terms gives
$|p_{j+1}|\le(nD+1)A$
([`P.M23825 19–43`](../Edition/P/Arithmetic/F/FrameHeightFromTraceCoefficients.lean#L25-L49)).
In relative form, a coefficient bound $\delta N_v(u)^j$ therefore gives
$|p_{j+1}|\le(nD+1)\delta\,|z_{a_0}|^j$, and the conclusion below is
$N_v(u)\le n^2\,2^n(nD+1)\delta$
([lines 63–65](../Edition/P/Arithmetic/F/FrameHeightFromTraceCoefficients.lean#L63-L65)).

[`P.M53704 46–93`](../Edition/P/Arithmetic/R/RootBoundsFromPowerSums.lean#L51-L98)
bounds $M=\max_a|z_a|=|z_{a_0}|$ using $\Delta=(nD+1)\delta$.
The power sums now satisfy
$|p_k|\le\Delta M^{k-1}$ for $1\le k\le r$. Let $c_k$ be the coefficient of
$X^{r-k}$ in $\prod_a(X-z_a)$, with $c_0=1$. Newton's identity
([`P.M07400 22–43`](../Edition/P/Arithmetic/L/LinearFactorNewtonIdentities.lean#L28-L49)) is

$$
-k\,c_k=\sum_{i<k}c_i\,p_{k-i}.
$$

Every $|z_a|$ is at most $M$, so expanding $c_i$ as a signed sum of
$\binom{r}{i}\le2^r$ products of $i$ roots gives $|c_i|\le2^rM^i$
([lines 51–70](../Edition/P/Arithmetic/L/LinearFactorNewtonIdentities.lean#L51-L70)).
Each term in Newton's identity therefore has the same bound,
$|c_i\,p_{k-i}|\le(2^rM^i)(\Delta M^{k-i-1})=2^r\Delta M^{k-1}$.
Summing the $k$ terms and cancelling $k>0$ gives $|c_k|\le2^r\Delta M^{k-1}$
([`P.M53704 13–44`](../Edition/P/Arithmetic/R/RootBoundsFromPowerSums.lean#L18-L49)).

Substitute a root of maximum modulus into its monic polynomial. The
coefficient of $X^k$ is $c_{r-k}$, so
$z_{a_0}^r=-\sum_{k<r}c_{r-k}z_{a_0}^k$. Each summand has absolute value at most
$2^r\Delta M^{r-1}$, by the coefficient bound with $M^{r-k-1}\cdot M^k=M^{r-1}$,
so $M^r\le r\,2^r\Delta M^{r-1}$. If $M=0$ the result is immediate.
Otherwise $M^{r-1}>0$ cancels, leaving $M\le r\,2^r\Delta$. The loosening
$r\le r^2$ then records this as $M\le r^2\,2^r\Delta$
([lines 59–98](../Edition/P/Arithmetic/R/RootBoundsFromPowerSums.lean#L59-L98)).

The missing power of $M$ in the hypothesis is what the application supplies.
In [`P.M18073 44–115`](../Edition/P/Arithmetic/F/FrameNormBoundsViaMonomialMatrices.lean#L49-L120),
let $s$ have norm $N$ in a space with a reduced basis $(f_a)_{a<m}$ of
distortion $Q$, rescaled to $g_a=t_a^{-1}f_a$ with $|t_a|\le2\lambda_a$ at the
place. Writing $s=\sum_a y_af_a=\sum_a x_ag_a$ with $x_a=y_at_a$, the reduced
basis coordinate bound gives $|x_a|\le2QN$ for every $a$ (lines 67–75).
The rescaling contributes the factor $2$ and distortion contributes $Q$. In
$s^{j+1}$ only $j$ factors are expanded in the $g_a$. One distinguished
factor stays as $s$ inside the trivialised trace coefficient. The expansion
is a sum over the $m^j$ index maps $\tau:\mathrm{Fin}\,j\to\mathrm{Fin}\,m$.
Each monomial coefficient has absolute value at most $1$ by hypothesis
(and is $0$ when its
index exceeds $nD$, lines 87–93), so the absolute values of the summands are at most
$(2QN)^j$ and the absolute value of their sum is at most $m^j(2QN)^j=(2mQ)^jN^j$ (lines 94–112).
Since $j<n$ and $1\le Q$, this is loosened to $(2(m+1)Q)^{n-1}N^j$
(lines 113–120). That is precisely a relative bound
$\delta N^j$ with $\delta=(2(m+1)Q)^{n-1}$, so the power-sum step above
absorbs the $N^j$ and yields the recorded bound
$N\le n^2\,2^n\big((nD+1)(2(m+1)Q)^{n-1}\big)$ (line 53), with no $N$ on the
right-hand side.

## Projecting to the plane and paying for the constants

Take three linear combinations $s_0,s_1,s_2$ of the improved family, using integer coefficients in $[0,c]$. The two generators are $u=s_1/s_0$ and $v=s_2/s_0$. `P.M51870 118–135` constructs two triples with complementary local properties. The final extraction uses the first. Its monic equation in $Y$ has degree $[K:F(u)]=n$, and each nonzero coefficient of $X^iY^j$ satisfies $i+j\le n$ (`P.M09964 17–18`, `P.M09964 27–28`, `P.M09964 61–73`, `P.M09964 89–91` and `P.M51870 85–105`).

After substituting $u$ the equation is the minimal polynomial of $v$ over $F(u)$. Monicity gives irreducibility back in $F[X][Y]$. The conversion to a two-variable polynomial bounds the support by $(n+1)^2$ and multiplies the individual height bound by that number (`P.M36390 38–75`). The estimate in `P.M47186 19–42` allows $H^{[37]}(b)\max(1,J)$ per coefficient before this multiplication.

To see where the final index comes from, define $\mathcal J(H)(t)=H^{[H^{[99]}(t)]}(t)$ as in `P.M51105 9–11`. Starting with the auxiliary function in `P.M51912 92–93`, the proof uses eight applications of $\mathcal J$ for the arithmetic input (`P.M78841 91–94` and `P.M12818 68`), nine more to reach $H$ for the lattice estimates, and six more for the model, including the cost of $S'$ (`P.M46729 11–14` and `P.M89177 42–57`). `P.M17739 6–8` bounds all 23 applications together by $\operatorname{ack}(28,b+5)$. The last step keeps the same equation and increases the permitted height using nonnegativity of $D(S)$.

To follow the assembly in [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) part 4, use the [source inventory](../CONTRIBUTING.md#trace-the-mathematics).

### The initial family, place by place

`exists_integral_spanning_basis` (`P.M74425 49–57`,
[`IntegralSpanningBasisExistence.lean:55–63`](../Edition/P/Arithmetic/I/IntegralSpanningBasisExistence.lean#L55-L63)) is the starting point of the descent.
Given $F$ of degree $d$, $L$ the pushout of $K$ and $\bar F$ over $F$ and a one-variable function field over $\bar F$ of genus $g\ge2$, and good reduction outside a finite $S$, it produces a
transcendental $x\in K$, reduction data $r$ at every $\mathfrak l\notin S$, a number $J$, and a family $e$ of length
$\mathrm{gridDimension}(g,d)=(d+1)\cdot7(g-1)$ ([`GoodReductionCurveDatum.lean:75–97`](../Edition/P/Arithmetic/G/GoodReductionCurveDatum.lean#L75-L97)) such that $e$ spans the descended
$4$-canonical space in $K$, products of $8g-8$ members of $e$ have coefficients of height at most $J$
([`LocalIntegralSpanAndBasisBounds.lean:34–36`](../Edition/P/Arithmetic/L/LocalIntegralSpanAndBasisBounds.lean#L34-L36)), and at each $\mathfrak l\notin S$ the
locally integral span of $e$ equals the integral-section lattice at $4$. The last condition is `unitSublatticeEq`; the first two are the parent structure
`IsHeightBoundedBasis`.

The proof of this existence theorem is a patching argument. It does not shrink $J$; any $J$ supplied by finiteness will do, because the halving descent above
replaces it later.

**The fixed basis.** Choose $x$ transcendental (`P.M74425 59`). Since $\deg 4K=8g-8>2g-2$, Riemann–Roch gives $\dim_F V_4=7(g-1)$; the code obtains this by
rewriting with `finrank_regularFunctions_eq`, the genus hypothesis, and `regularFunctions_finiteDimensional`
([`IntegralSpanningBasisExistence.lean:65–72`](../Edition/P/Arithmetic/I/IntegralSpanningBasisExistence.lean#L65-L72)). Let $b$ be a basis of $V_4$ and $b'$
its image in $K$. Then $\mathrm{span}_F(b')=V_4$ (`span_range_basis_coe`, lines 32–37 of the same file), $b'$ is linearly independent (lines 73–75), and
$\partial x/\partial x=1$ in $K$: injectivity of $K\to L$ reduces this to `differential_base_change`, `derivative_self`, and separatingness of a transcendental
element (lines 76–78, `P.M74425 70–72`). The value $1$ looks trivial but is load-bearing below: it gives $b'_a/(dx/dx)^4=b'_a$.

**Almost everywhere, $b'$ already works.** The input `exists_good_reduction_almost_all`
([`GoodReductionOfPlaneModels.lean:119–124`](../Edition/P/Arithmetic/G/GoodReductionOfPlaneModels.lean#L119-L124)) says that for a linearly independent family
there is a finite set $T$ of places such that outside $T$ the family reduces independently at a good place with primitive coordinate $x$. This lemma is proved
elsewhere in project 02; here it is used as an input. Applied to $b'$, it gives $T$ and, for $\mathfrak l\notin T$, reductions with `HasIndependentReductions`
for the undivided $b'_a$ ([`IntegralSpanningBasisExistence.lean:79–80`](../Edition/P/Arithmetic/I/IntegralSpanningBasisExistence.lean#L79-L80)).

**The local key.** For every $\mathfrak l\notin S$ the proof chooses reduction data $r_{\mathfrak l}$ and a family $u_{\mathfrak l}$ of length $7(g-1)$ spanning
$V_4$, with $\mathrm{localIntegralSpan}_{\mathfrak l}(u_{\mathfrak l})$ equal to the level lattice, and with $u_{\mathfrak l}=b'$ off $T$
([`IntegralSpanningBasisExistence.lean:81–83`](../Edition/P/Arithmetic/I/IntegralSpanningBasisExistence.lean#L81-L83)). Here
$\mathrm{localIntegralSpan}_{\mathfrak l}(u)$ is the $\mathcal O_F$-module of sums $\sum c_au_a$ with $v_{\mathfrak l}(c_a)\le1$ for all $a$
([`LocalIntegralSpanAndBasisBounds.lean:19–20`](../Edition/P/Arithmetic/L/LocalIntegralSpanAndBasisBounds.lean#L19-L20)). The case split is on $\mathfrak l\in
T$.

*Case $\mathfrak l\in T$.* Good reduction at $\mathfrak l$ is destructured from the hypothesis $h_S$; a separating reduction $z$ is chosen
(`exists_separating_reduction`), and `exists_integral_section_basis`
([`IntegralPluricanonicalSectionReduction.lean:101–106`](../Edition/P/Arithmetic/I/IntegralPluricanonicalSectionReduction.lean#L101-L106)) supplies a basis of
$V_4$ whose divided reductions are independent and for which integrality of $\sum c_ae_a$ is equivalent to every $c_a$ landing in the valuation ring $W$.
Reindexing by `finCongr hr` puts this basis on the index set $\mathrm{Fin}\,7(g-1)$; `Equiv.sum_comp` rewrites sums over the reindexing as sums against
$c\circ\sigma$ ([`IntegralSpanningBasisExistence.lean:85–102`](../Edition/P/Arithmetic/I/IntegralSpanningBasisExistence.lean#L85-L102)).

*Case $\mathfrak l\notin T$.* The data come from $h_T$ with primitive coordinate $x$ itself. Since $dx/dx=1$, $b'_a/(dx/dx)^4=b'_a$, so independence of the
reductions of $b'_a$ transfers verbatim to the divided family, and `integral_sum_iff_coeff_mem` characterizes integral sections by coefficients in $W$
([`IntegralSpanningBasisExistence.lean:103–109`](../Edition/P/Arithmetic/I/IntegralSpanningBasisExistence.lean#L103-L109)).

In both cases the conversion from the coefficient criterion to equality of $\mathcal O_F$-modules is the private lemma `localIntegralSpan_eq_unitSublattice`
([`IntegralSpanningBasisExistence.lean:39–53`](../Edition/P/Arithmetic/I/IntegralSpanningBasisExistence.lean#L39-L53)). One direction uses that a coefficient
integral at $\mathfrak l$ lies in $W$ (`liesOver`); the other writes an integral section in the basis $u$ and converts membership of each coefficient back. The
companion fact that integral sections are stable under scalars of valuation $\le1$ is `smul_mem_unitSublattice` (lines 22–30 of the same file), proved by the
same `liesOver` input.

**Patching the local families.** Choose $r,u$ for all $\mathfrak l\notin S$ at once (`choose`, line 110), and set $U_{\mathfrak l}=b'$ for $\mathfrak l\in S$,
$U_{\mathfrak l}=u_{\mathfrak l}$ otherwise (line 111). The patching lemma `exists_global_local_span_generators`
([`PatchingLocalIntegralSpans.lean:98–103`](../Edition/P/Arithmetic/P/PatchingLocalIntegralSpans.lean#L98-L103)) is now applied with $b'$, $U$, and the
exceptional set $T$: each $U_{\mathfrak l}$ spans $V_4$, and off $T$ its local integral span agrees with that of $b'$
([`IntegralSpanningBasisExistence.lean:114–120`](../Edition/P/Arithmetic/I/IntegralSpanningBasisExistence.lean#L114-L120)). Inside the patching lemma, a common
denominator $N$ is cleared over the finitely many places of $T$ (lines 114–115); the scaled family $Nb'$ then generates the intersection
$\Lambda=\bigcap_{\mathfrak l}\mathrm{localIntegralSpan}_{\mathfrak l}(U_{\mathfrak l})$ up to a factor $N^2$ (`hScaledRep`, lines 164–175), and at each
$\mathfrak l$ a scalar outside $\mathfrak l$ with controlled valuations elsewhere clears sections into $\Lambda$ (`hloc`, lines 176–204) — this is where
`exists_away_prime_valuation_bound` (lines 75–96) is used. The lattice-generator lemma `exists_small_height_lattice_generators` (applied at lines 105,
213, and traced below) outputs $(d+1)n$ global generators, hence the factor $d+1$ in `gridDimension`; `local_integral_span_eq_of_clearing` (lines 46–62) converts "generates
$\Lambda$ after clearing" into equality of local spans.

**Where the $(d+1)n$ generators come from.** `exists_small_height_lattice_generators` (`P.M81005 35–42`,
[`SmallHeightLatticeGenerators.lean:40–47`](../Edition/P/Arithmetic/S/SmallHeightLatticeGenerators.lean#L40-L47)) is a statement about one
$\mathcal O_F$-submodule $\Lambda$ of $K$, in which $K$ is used only as an $F$-vector space. Suppose $f_1,\dots,f_n\in\Lambda$ are linearly independent over
$F$, and a positive integer $N$ satisfies $N\Lambda\subseteq\sum_a\mathcal O_Ff_a$. Then there are $(d+1)n$ vectors $\sum_aP_{ia}f_a$ with $P_{ia}\in F$ that
generate $\Lambda$ over $\mathcal O_F$, span the same $F$-space as the $f_a$, and satisfy $\mathrm{ht}(P_{ia})\le C(1+\log N+\log|\mathrm{disc}\,F|)$. The
constant $C$ depends only on $d=[F:\mathbb Q]$. The proof has three steps.

*Step 1: $dn$ generators over $\mathbb Z$.* Let $\varphi:\mathcal O_F^n\to K$ send $c$ to $\sum_a(c_a/N)f_a$ (lines 57–60). The preimage $\varphi^{-1}(\Lambda)$
is a subgroup of $\mathcal O_F^n$, and $\mathcal O_F^n$ is free of rank $dn$ over $\mathbb Z$ (lines 61–63). A subgroup of a free abelian group of rank at most
$r$ has a basis with at most $r$ members. Padding that basis with zeros gives exactly $r$ generators (`exists_fin_spanning_family`, lines 18–38). So there are
$u_1,\dots,u_{dn}\in\mathcal O_F^n$ that generate $\varphi^{-1}(\Lambda)$ over $\mathbb Z$, and each $\varphi(u_j)$ lies in $\Lambda$ (lines 64–66).

*Step 2: subtract integers from the coefficients.* The vectors $\varphi(u_j)$ have coefficients $u_{ja}/N$, whose heights are not controlled. The input
`exists_uniform_integer_approx_bound`, traced in the next passage, gives for every $x\in F$ an integer $B(x)\in\mathcal O_F$ with $|x-B(x)|_v\le E$ at every
infinite place $v$, where $E=\exp(C_0(1+\log|\mathrm{disc}\,F|))$ (lines 48 and 56). The new family consists of the $n$ vectors $f_i$ and the $dn$ vectors

$$
g_j=\sum_a\bigl(u_{ja}/N-B(u_{ja}/N)\bigr)f_a=\varphi(u_j)-\sum_aB(u_{ja}/N)\,f_a
$$

(lines 67–76). It is indexed by $\mathrm{Fin}(n)\oplus\mathrm{Fin}(dn)$, which line 69 identifies with $\mathrm{Fin}((d+1)n)$. The count comes from two contributions. The first, $dn$, is
the $\mathbb Z$-rank of $\mathcal O_F^n$, and the $n$ extra vectors $f_i$ let us undo the subtraction.

*Step 3: the three conclusions.* Heights ([`SmallHeightLatticeGenerators.lean:80–104`](../Edition/P/Arithmetic/S/SmallHeightLatticeGenerators.lean#L80-L104)).
The coefficients of $f_i$ are $0$ and $1$. For $g_j$ put $x=u_{ja}/N$. Then $x-B(x)=\alpha/N$ with $\alpha=u_{ja}-N\,B(x)\in\mathcal O_F$, and
$|\alpha|_v\le NE$ at every infinite place (lines 91–98). An algebraic integer whose absolute values at the infinite places are all at most $c$, with $c\ge1$,
has $\mathrm{ht}\le\log c$ (`ht_integer_le_log`,
[`NumberFieldHeightsAndLocalBounds.lean:98–102`](../Edition/P/Arithmetic/N/NumberFieldHeightsAndLocalBounds.lean#L98-L102)). So
$\mathrm{ht}(\alpha)\le\log N+C_0(1+\log|\mathrm{disc}\,F|)$. Dividing by $N$ adds at most $\mathrm{ht}(N)\le\log N$ (`ht_div_le` and `ht_nat_cast_le_log4`,
[`NormalizedNumberFieldHeightEstimates.lean:46–47`](../Edition/P/Arithmetic/N/NormalizedNumberFieldHeightEstimates.lean#L46-L47) and lines 66–70 of the same
file, used at lines 99–103). The sum is at most $(C_0+2)(1+\log N+\log|\mathrm{disc}\,F|)$, so $C=C_0+2$ works (lines 49 and 104).

Generation ([`SmallHeightLatticeGenerators.lean:105–129`](../Edition/P/Arithmetic/S/SmallHeightLatticeGenerators.lean#L105-L129)). Every member of the family
lies in $\Lambda$, because $f_i\in\Lambda$, $\varphi(u_j)\in\Lambda$ and $\Lambda$ is an $\mathcal O_F$-module (lines 107–112). Conversely, let $s\in\Lambda$.
By the hypothesis on $N$ there is $c\in\mathcal O_F^n$ with $s=\varphi(c)$ (lines 114–118). Then $c\in\varphi^{-1}(\Lambda)$, so $c$ is a
$\mathbb Z$-combination of the $u_j$. Each $\varphi(u_j)=g_j+\sum_aB(u_{ja}/N)f_a$ lies in the $\mathcal O_F$-span of the family, since every $f_a$ belongs to
the family. Hence so does $s$ (lines 119–129).

The $F$-span (lines 130–137). Each member of the family is an $F$-combination of the $f_a$, and each $f_a$ is a member.

At the call site the lemma is applied to $f_a=Nb'_a$, to $\Lambda=\bigcap_{\mathfrak l}\mathrm{localIntegralSpan}_{\mathfrak l}(U_{\mathfrak l})$, and with
$N^2$ in the place of the lemma's $N$ ([`PatchingLocalIntegralSpans.lean:213–214`](../Edition/P/Arithmetic/P/PatchingLocalIntegralSpans.lean#L213-L214)). Only
the two span statements are used there. The height bound is discarded by the `-` in the pattern at line 213. This agrees with the paragraph on the uncontrolled
height below: no estimate is claimed for the patched family.

**Approximating by an integer at every infinite place.** `exists_uniform_integer_approx_bound` (`P.M33062 87–88`,
[`NumberFieldIntegerApproximation.lean:93–94`](../Edition/P/Arithmetic/N/NumberFieldIntegerApproximation.lean#L93-L94)) says: for each $d$ there is $C_0\ge1$
such that in every number field $F$ of degree $d$, every $c\in F$ has some $b\in\mathcal O_F$ with $|c-b|_v\le\exp(C_0(1+\log|\mathrm{disc}\,F|))$ at all
infinite places $v$. The proof finds a power basis made of small integers and rounds the coordinates.

*A small primitive integer.* `exists_small_primitive_integer2` (lines 36–38) gives $\theta\in\mathcal O_F$ with $\mathbb Q(\theta)=F$ and
$|\theta|_w\le\sqrt{|\mathrm{disc}\,F|}\,2^d+2$ at every infinite place $w$. Put $B=\sqrt{|\mathrm{disc}\,F|}\,2^d+1$ (lines 39–40). Mathlib has two forms of
this consequence of Minkowski's convex body theorem, `exists_primitive_element_lt_of_isReal` and `exists_primitive_element_lt_of_isComplex`. The proof picks one
according to whether a chosen infinite place is real or complex (lines 42–43). Each form needs Minkowski's bound for the unit ideal to be smaller than a factor
times $B$, and the factor is at least $1$ (lines 45–46 and 51–52). `minkowskiBound_lt` (lines 19–34) supplies the inequality: Mathlib's formulas turn the bound
into $2^{-r_2}\sqrt{|\mathrm{disc}\,F|}\,2^d$, with $r_2$ the number of complex places, and this is less than $B$. The real form returns $|\theta|_w<\max(B,1)$
and the complex form $|\theta|_w<\sqrt{1+B^2}$. Both are at most $B+1$ (lines 47–49 and 53–55).

*Rounding in the power basis.* `exists_integer_approx_of_primitive_bound` (lines 57–60) takes such a $\theta$ with $|\theta|_w\le M$ for all $w$ and some
$M\ge1$. Since $\mathbb Q(\theta)=F$, the powers $1,\theta,\dots,\theta^{d-1}$ are a $\mathbb Q$-basis of $F$, and $c=\sum_ir_i\theta^i$ with $r_i\in\mathbb Q$
(lines 62–68). Take $b=\sum_i\lfloor r_i\rfloor\theta^i$, which lies in $\mathcal O_F$ (line 65). Then $c-b=\sum_i\{r_i\}\theta^i$ with fractional parts
$0\le\{r_i\}<1$ (lines 69–75), and the triangle inequality at each infinite place gives $|c-b|_w\le\sum_{i<d}M^i\le dM^d$ (lines 76–91).

*The constant.* Write $D=|\mathrm{disc}\,F|\ge1$ and $M=\sqrt D\,2^d+2$. Then $M\le2^{d+2}D$ (lines 99–110), so $dM^d\le AD^d$ with $A=d\,2^{(d+2)d}$ (lines 95
and 115–116). Finally $A\le e^{A+d+1}$ and $D^d\le D^{A+d+1}$, so $AD^d\le\exp((A+d+1)(1+\log D))$ (lines 113–121). Hence $C_0=A+d+1$ (line 97), and the
constant of the lattice lemma is $C=C_0+2=d\,2^{(d+2)d}+d+3$.

**The uncontrolled height.** Finally `exists_product_height_bound_of_finite` gives some $J$ with bounded product coordinates for the patched family: there are
finitely many products of $8g-8$ members, each has a fixed expansion, and $J$ is a bound for the finitely many coefficient heights
([`IntegralSpanningBasisExistence.lean:121–123`](../Edition/P/Arithmetic/I/IntegralSpanningBasisExistence.lean#L121-L123)). No estimate on $J$ is claimed or
needed. The output is assembled as span $=V_4$ (`he.trans hSpanBasis`), product bound `hJSpec`, and local equality by transitivity through $U$
([`IntegralSpanningBasisExistence.lean:122–123`](../Edition/P/Arithmetic/I/IntegralSpanningBasisExistence.lean#L122-L123)).

Summary of the division of labour in this chain: proved here are the $b'$ basis properties, $dx/dx=1$, the $\in T/\notin T$ dichotomy, the reindexing, and the
patching hypotheses. The three reduction inputs and `exists_small_height_lattice_generators` are traced above and below. Finiteness of product expansions
remains an input. The lattice estimates and the halving descent use only the resulting
`IsIntegralSpanningBasis J e` package.

**Good reduction almost everywhere.** `exists_good_reduction_almost_all`
([`GoodReductionOfPlaneModels.lean:119–152`](../Edition/P/Arithmetic/G/GoodReductionOfPlaneModels.lean#L119-L152))
starts from a plane model with first coordinate $x$ and equation $G$.
The valuation form of the result
([lines 46–110](../Edition/P/Arithmetic/G/GoodReductionOfPlaneModels.lean#L46-L110))
collects a finite set in the constant field. It contains the coefficients
of $G$, finite data preserving irreducibility after reduction, finite data
preserving genus, and the inverse of the degree.

At a valuation subring containing that set, $G$ lifts to the subring.
Its reduction stays monic and irreducible, so it gives a plane model over
the residue field. A point reduction is built from the two models. Powers
of the second coordinate form the frame. The degree stays nonzero in the
residue field because its inverse is integral. That makes the residue of
$x$ separating, and the genus data gives equality of genera.

Each independent family also contributes finitely many denominators.
Those denominators are what independence of the reductions needs.
One finite set of places then makes every collected element integral
outside it. At a remaining place, a valuation subring over the place
receives the reduction. The residues of $x$ and $y$ generate the reduced
field, so the reduction is good over $K$. Independence follows family by
family from the denominator condition.

**A separating coordinate from the smaller field.**
`IsGoodReductionOver.exists_separating_reduction`
([`LiftingSeparatingResidueParameters.lean:53–79`](../Edition/P/Arithmetic/L/LiftingSeparatingResidueParameters.lean#L53-L79))
first takes a separating parameter in the large field. Suppose no element
of $K$ had separating residue. Then the derivative with respect to the
residue parameter would vanish on every residue coming from $K$.

Adjoin induction extends that vanishing to the field those residues
generate. Good reduction says they generate the whole reduced field.
The residue parameter itself is therefore in the adjoin. Its derivative
with respect to itself is $1$, not $0$. That contradiction gives an
element of $K$ whose residue is separating. An integral element with
separating residue then inherits separating reduction
([lines 24–51](../Edition/P/Arithmetic/L/LiftingSeparatingResidueParameters.lean#L24-L51)).
The chain rule writes derivatives in the new parameter as a quotient.
The denominator has valuation $1$, so integrality and reduction of
derivatives both transfer.

**An integral section basis at the chosen coordinate.**
`IsGoodReductionOver.exists_integral_section_basis`
([`IntegralPluricanonicalSectionReduction.lean:101–132`](../Edition/P/Arithmetic/I/IntegralPluricanonicalSectionReduction.lean#L101-L132))
starts with a basis of the section space at parameter $z$ whose reductions
are independent. That basis is an input. Multiplication by
$(dz/dx)^n$ is a linear equivalence, since the derivative is nonzero.

Dividing by the same power identifies the two section spaces
([lines 61–64](../Edition/P/Arithmetic/I/IntegralPluricanonicalSectionReduction.lean#L61-L64)).
So multiplication carries the $z$ space onto the $x$ space. The basis
moves along it, and reindexing matches the two finite ranks. Dividing
each moved basis element by $(dz/dx)^n$ recovers the original element.
Independence of reductions therefore transfers unchanged.

The coefficient criterion is the same division applied to a sum
([lines 83–99](../Edition/P/Arithmetic/I/IntegralPluricanonicalSectionReduction.lean#L83-L99)).
A sum is an integral section exactly when the divided sum lies in the
valuation ring. Independent reductions say that happens exactly when
every coefficient is integral at the place.

### From a height-bounded family to the plane equation

The conversion `has_plane_model_of_bounded_basis` (`P.M47186 19–42`,
[`PlaneModelFromHeightBoundedBasis.lean:24–47`](../Edition/P/Arithmetic/P/PlaneModelFromHeightBoundedBasis.lean#L24-L47)) takes $X.IsHeightBoundedBasis\ J\ e$ —
span and product bound, no local condition — and returns $\mathrm{HasPlaneModel2}\ F\ K\ (8g-8)\ (\mathrm{jump2}^{[4]}G\,b\cdot\max(1,J))$, assuming `Good G`, $2\le g$
and $g,d\le b$. Three inputs are combined: a chart with separating coordinates, a size bound for its equation, and a support count.

**Choosing the chart.** A triple is $s_i=\sum_a(\mathrm{la}\ i\ a)e_a$ with $\mathrm{la}\ i\ a\in\mathrm{Fin}(c+1)$, $c=8(8g-8)^4$
([`PlaneChartsAndHomogeneousEvaluation.lean:33–34`](../Edition/P/Arithmetic/P/PlaneChartsAndHomogeneousEvaluation.lean#L33-L34),
[`PlaneChartsAndHomogeneousEvaluation.lean:95–97`](../Edition/P/Arithmetic/P/PlaneChartsAndHomogeneousEvaluation.lean#L95-L97)), and the chart coordinates are
$u=s_1/s_0$, $v=s_2/s_0$ ([`PlaneChartsAndHomogeneousEvaluation.lean:77–79`](../Edition/P/Arithmetic/P/PlaneChartsAndHomogeneousEvaluation.lean#L77-L79)). The
divisor is $A=4\,\mathrm{div}(dx)$, of degree $4(2g-2)=8g-8$: `fourCanonicalDivisor` is defined as $4$ times the differential divisor, and
`four_canonical_degree` rewrites its degree using `degree_and_dimension_differentialDivisor` and the genus equation
([`FourCanonicalChartDescentAndCover.lean:25–29`](../Edition/P/Arithmetic/F/FourCanonicalChartDescentAndCover.lean#L25-L29),
[`FourCanonicalChartDescentAndCover.lean:68–73`](../Edition/P/Arithmetic/F/FourCanonicalChartDescentAndCover.lean#L68-L73); orig. `P.M51870 63–68`). A
separating chart over $\bar F$ has $s_i\in V_4\otimes_F\bar F$; $s_0$ or $s_1$ attaining the divisor bound at each place; $u$ separating transcendental and $\bar F(u,v)=L$. Its
polynomial $G\in\bar F[X][Y]$ is monic in $Y$ with $G(u,v)=0$, total degree $\le\deg_YG$ and $\deg_YG=[L:\bar F(u)]$
([`PlaneChartsAndHomogeneousEvaluation.lean:67–72`](../Edition/P/Arithmetic/P/PlaneChartsAndHomogeneousEvaluation.lean#L67-L72),
[`PlaneChartsAndHomogeneousEvaluation.lean:81–90`](../Edition/P/Arithmetic/P/PlaneChartsAndHomogeneousEvaluation.lean#L81-L90)). The imported construction
`exists_covering_separating_charts` needs $2g+1\le\deg A$ (which is $2g+1\le8g-8$ for $g\ge2$), nonzero small nat casts, $8(\deg A)^4\le c$, and
$\mathrm{span}(e)=V_A$ ([`CoveringSeparatingPlaneCharts.lean:234–242`](../Edition/P/Arithmetic/C/CoveringSeparatingPlaneCharts.lean#L234-L242)).
`Datum3.exists_covering_chart_pair` (`P.M51870 118–135`) supplies the span equality over $\bar F$ by `span_basis_eq_pluricanonical`, applies that input, and
descends both chart equations from $\bar F[X][Y]$ to $F[X][Y]$ by Galois descent (`exists_chart_equation`,
[`FourCanonicalChartDescentAndCover.lean:79–88`](../Edition/P/Arithmetic/F/FourCanonicalChartDescentAndCover.lean#L79-L88)); the descended plane model
satisfies $F(u,v)=K$ and $\deg_YG=[K:F(u)]$ (`plane_model`, lines 90–96 of the same file), transported back because bivariate base change is injective (lines 45–47). The conversion uses only the first chart and discards the second chart, the covering
property, and the simple-zero bound ([`PlaneModelFromHeightBoundedBasis.lean:27`](../Edition/P/Arithmetic/P/PlaneModelFromHeightBoundedBasis.lean#L27)).
Monicity descends via `plane_model` (`IsPlaneModel.monic`, lines 90–96), while degree descends as `natDegree_eq3`/`total_degree_le`
([`FourCanonicalChartDescentAndCover.lean:98–110`](../Edition/P/Arithmetic/F/FourCanonicalChartDescentAndCover.lean#L98-L110)); nonvanishing of $s_0$, of
$G'(u,v)$, and of $du/dx$ is `ne_zero_of_ne_zero` (lines 112–121 of the same file), and $s_0\ne0$ is what the size bound below divides by.

**Pricing the coefficients.** Good-$G$ arithmetic first bounds the chart parameters by iterates of $G$: $8\le G^{[2]}b$, $8g\le G^{[3]}b$, $n:=8g-8\le
G^{[3]}b$, $n^4\le G^{[4]}b$, hence $c=8n^4\le G^{[5]}b$
([`PlaneModelFromHeightBoundedBasis.lean:28–33`](../Edition/P/Arithmetic/P/PlaneModelFromHeightBoundedBasis.lean#L28-L33)). The size theorem
`lower_bound_projectiveStarNorm_hat_sq` ([`FourCanonicalPlaneEquationSize.lean:25–29`](../Edition/P/Arithmetic/F/FourCanonicalPlaneEquationSize.lean#L25-L29))
is applied at $i=5$. Its proof isolates the top term $Y^n$: monicity gives $\deg_Y(E-Y^n)<n$ (lines 32–38), and homogeneous evaluation at $(s_0,s_1,s_2)$
collapses, using $E(u,v)=0$ and $s_0\ne0$, to $-s_2^{\,n}$ (lines 39–44). The expansion of $s_2$ has coefficient bound $c\le G^{[i]}b$ (lines 45–48); raising to
the $n$-th power costs $nG^{[i]}b\le G^{[i+4]}b$ and the sign is absorbed at $i+5$ (lines 49–55). `size_le_of_bounded_expansion` (imported from the homogeneous expansion file) converts this to a
size bound for $E-Y^n$ at $G^{[i+25]}b$ (lines 56–58), and adding $Y^n$ back costs five more iterates (lines 59–64). At $i=5$ the scaled size of $E$ is at most
$G^{[35]}b$. Extracting a coefficient in $Y$ and then in $X$ costs one iterate each
([`SparsePolynomialSizeFunction.lean:251–260`](../Edition/P/Arithmetic/S/SparsePolynomialSizeFunction.lean#L251-L260)), and `scaled_height_size_le_iff` converts
scaled size to absolute log height. The recorded conclusion is $\mathrm{ht}((E_j)_i)\le G^{[37]}b\cdot\max(1,J)$ for all $i,j$
([`PlaneModelFromHeightBoundedBasis.lean:34–36`](../Edition/P/Arithmetic/P/PlaneModelFromHeightBoundedBasis.lean#L34-L36)).

**Counting the support.** `has_plane_model_of_coeff_heights` (`P.M36390 38–75`,
[`PlaneModelHeightsFromFourCanonicalBases.lean:43–80`](../Edition/P/Arithmetic/P/PlaneModelHeightsFromFourCanonicalBases.lean#L43-L80)) turns a per-coefficient
bound $B$, `IsPlaneModel u v G` and `TotalDegreeLE n G` into $\mathrm{HasPlaneModel2}\ F\ K\ n\ ((n+1)^2B)$. Irreducibility of the bivariate $G$ is transported from the minimal
polynomial of $v$ over $F(u)$: `h.monic.irreducible_of_irreducible_map` reduces to the image of $G$ under $F[X]\to F(u)$, which is the minimal polynomial by
`h.minpoly_eq_map_aeval`, irreducible because $v$ is integral over $F(u)$ by finiteness of $K/F(u)$ (lines 47–51). The support has at most $(n+1)^2$ elements: coefficients
are indexed by $m:\mathrm{Fin}\,2\to_0\mathbb N$, the map $m\mapsto(m_0,m_1)$ is injective on the support, and $m_0+m_1\le n$ forces both coordinates into
$\mathrm{range}(n+1)$ (lines 53–64, using `bivariate_equiv_coeff`, lines 18–41). Total degree of the bivariate polynomial is the same bound read off the support
(lines 72–75), adjoin-top is `h.heightBound22` (lines 65–67), and the height sum is at most $(n+1)^2B$ by summing the constant bound over the support, justified
by $0\le B$ from `ht_nonneg` (lines 52, 76–80). The output package is exactly `HasPlaneModel2`: generators, irreducibility, vanishing, total degree, and height
sum ([`EffectivePlaneModelHeightStatement.lean:18–23`](../Edition/P/Arithmetic/E/EffectivePlaneModelHeightStatement.lean#L18-L23)).

**Absorbing the support factor.** It remains to replace $(n+1)^2G^{[37]}b\max(1,J)$ by $\mathrm{jump2}^{[4]}Gb\cdot\max(1,J)$. The code bounds $n+1\le
G^{[4]}b$, hence $(n+1)^2\le G^{[5]}b$ and $(n+1)^2G^{[37]}b\le G^{[38]}b$; since $38\le10^9$, `le_jump_of_billion_iterates` puts this below one jump, and
`le_jump_iterate_of_le_count` relaxes one jump to four
([`PlaneModelFromHeightBoundedBasis.lean:38–47`](../Edition/P/Arithmetic/P/PlaneModelFromHeightBoundedBasis.lean#L38-L47)). `HasPlaneModel2.mono'` (lines 19–22
of the same file) legitimizes raising the bound. Note where each exponent is spent: $35$ from the chart size at $i=5$, $+2$ for the two coefficient extractions,
and the jump absorbs both the support square and all these iterates at once.

Division of labour: the covering-chart construction, Galois descent of the equation, homogeneous-expansion size theory, and `Good` growth arithmetic are inputs
from other modules. Proved in this chain are the degree identification $\deg A=8g-8$, the $E-Y^n$ collapse, the support count $(n+1)^2$, irreducibility
transport, and the final absorption into $\mathrm{jump2}^{[4]}$.

### Six jumps, nine jumps, and the Ackermann factor

`plane_model_bound_of_six_jumps` (`P.M89177 30–57`, [`SixJumpPlaneModelBound.lean:35–62`](../Edition/P/Arithmetic/S/SixJumpPlaneModelBound.lean#L35-L62)) closes
the loop between the descent and the public bound. Fix $g\ge2$, $d$, $F$, $K$, $L$, $S$, with good reduction outside $S$. The moves are: enlarge $S$, run
the halving descent at $S'$, convert to a plane model, and pay for the enlargement.

**Enlarging $S$.** Let $c=8(8g-8)^4=\mathrm{gridCoefficientBound}\ g$
([`WeightedChartLineFrames.lean:21–23`](../Edition/P/Arithmetic/W/WeightedChartLineFrames.lean#L21-L23)). `exists_enlargement_avoiding_small_ints`
([`ConductorBoundsForSmallPrimeEnlargement.lean:56–88`](../Edition/P/Arithmetic/C/ConductorBoundsForSmallPrimeEnlargement.lean#L56-L88)) takes $S'=S\cup T$,
where $T$ is the finite set of prime ideals dividing $c!$ (lines 61–68). If $\mathfrak l\notin S'$ and $0<i\le c$, then $i\mid c!$ (`Nat.dvd_factorial`), so
$i\in\mathfrak l$ would put $(c!)\in\mathfrak l$, i.e. $\mathfrak l\in T$ — contradiction (lines 69–74). Thus $S'$-outside primes have no small residue
characteristics up to $c$, which is `hasNoSmallResidueChars c`
([`GoodReductionCurveDatum.lean:88–90`](../Edition/P/Arithmetic/G/GoodReductionCurveDatum.lean#L88-L90)), exactly the hypothesis of the uniform threshold. The
cost is $\log$-linear: distinct prime ideals dividing $N=c!$ have product dividing $(N)$, so $\prod N\mathfrak l\le N^d$ and $\sum_{\mathfrak l\in T}\log
N\mathfrak l\le d\log N$ (`sum_log_abs_norm_le_finrank_mul_log4`, lines 19–33); splitting $S\cup T$ by inclusion–exclusion gives $D(S')\le D(S)+\log(c!)$, and
$1\le D(S)$ upgrades this to $D(S')\le(1+\log c!)D(S)$ (lines 75–88; also `one_le_conductor_size`, lines 44–48).

**Descent and conversion at $S'$.** The initial family is built at $S'$ by `exists_integral_spanning_basis`, inheriting good reduction since $S\subseteq S'$
([`SixJumpPlaneModelBound.lean:38–40`](../Edition/P/Arithmetic/S/SixJumpPlaneModelBound.lean#L38-L40)). The threshold $h:\mathrm{UniformDatumThreshold}\ G$,
which for an integral spanning family with $g,d\le b$, $0<m\le b$ and $J\ge G(b)\cdot\mathrm{size}$ supplies a controlled lattice pair at scale $J/m$
([`BoundedRationalBasisRepresentations.lean:60–62`](../Edition/P/Arithmetic/B/BoundedRationalBasisRepresentations.lean#L60-L62)), is applied at $i=0$ together
with the no-small-characteristics hypothesis, producing $\mathrm{IsIntegralSpanningBasis}\ (G^{[30]}(g+d)D(S'))\ e'$ (the halving mechanism is spelled out
above). The plane conversion of the previous subsection, with $b=g+d$, then gives a $\mathrm{HasPlaneModel2}$ bound of
$(\mathrm{jump2}^{[4]}G(g+d)\cdot\max(1,G^{[30]}(g+d)D(S')))$ in degree
$8g-8$, as recorded in the code at that point (see the link below).
([`SixJumpPlaneModelBound.lean:41–45`](../Edition/P/Arithmetic/S/SixJumpPlaneModelBound.lean#L41-L45)).

**Paying for $S'$ inside six jumps.** Since $D(S')\ge1$ and $G^{[30]}(g+d)\ge1$, the $\max$ is the plain product (lines 47–53). Then $D(S')\le(1+\log
c!)D(S)\le((c!)+1)D(S)$, using $1+\log x\le x+1$ (`Real.log_le_self`, lines 50–52), and the resulting upper bound reassociates (by `push_cast`/`ring`, lines 59–61) to
$(\mathrm{jump2}^{[4]}G(g+d)\cdot G^{[30]}(g+d)\cdot(c!+1))\cdot D(S)$. The private arithmetic lemma `jump_mul_iterate_mul_factorial_succ_le`
([`SixJumpPlaneModelBound.lean:22–33`](../Edition/P/Arithmetic/S/SixJumpPlaneModelBound.lean#L22-L33); orig. `P.M89177 17–28`) bounds the bracket by
$\mathrm{jump2}^{[6]}G(g+d)$: with $H=\mathrm{jump2}^{[5]}G$, Goodness gives $\mathrm{jump2}^{[4]}\le H$ (one iterate, lines 25–27),
$G^{[30]}\le\mathrm{jump2}\,G\le H$ because $30\le10^9$ (`le_jump_of_billion_iterates`, lines 28–31), and $c!+1\le H^{[7]}(g+d)$ via `eight_mul_degree_fourth_le_iterate`, `factorial_le_growth`, and `add_one_le_iterate_succ` at
the bound $8(8g-8)^4$ (lines 32–33); `Good` product arithmetic combines the three factors into $H^{[8]}(g+d)$, and `le_next_jump_of_billion_iterates`
promotes $H$ to $\mathrm{jump2}^{[6]}G$ ([`ComputableGrowthJumps.lean:23–28`](../Edition/P/Vojta/C/ComputableGrowthJumps.lean#L23-L28)). `HasPlaneModel2.mono`
then yields the stated bound with $A=\mathrm{jump2}^{[6]}G(g+d)$ (lines 46–62).

**Nine more jumps for the threshold.** The hypothesis `UniformDatumThreshold` is not assumed in the final theorem; it is manufactured nine jumps up.
`chart_transfer_of_nine_jumps` ([`NineJumpChartTransferEstimate.lean:42–73`](../Edition/P/Arithmetic/N/NineJumpChartTransferEstimate.lean#L42-L73)) proves
$\mathrm{UniformDatumThreshold}(\mathrm{jump2}^{[9]}\Gamma)$ from an `IsWittGluingLogBound Γ` (whose first component is `Good Γ`) and chart-tree hypotheses.
Internally it sets $K=\mathrm{jump2}^{[8]}\Gamma$, builds a reduced-basis family at the scales $b_1=\mathrm{jump2}^{[6]}\Gamma b$ and
$b_2=\mathrm{jump2}^{[6]}\Gamma b_1$ (lines 53–57), bounds $Kb_2\le K^{[3]}b\le\mathrm{jump2}^{[9]}\Gamma b$ by monotonicity and one next-jump step (lines
58–64), and bounds the transfer cost $2\cdot\mathrm{transferCost}\cdot m$ by $(b_2+2)^3\le Kb_2$ (lines 65–67). The reduced-basis estimates feeding
`transfer_of_size_and_cost_bounds` (lines 28–40) and `lattice_pair_of_family_statement` (line 52) are inputs proved in the lattice-pair modules. Fifteen jumps
are then just $15=6+9$: `plane_model_bound_of_fifteen_jumps` (`P.M46729 11–14`,
[`ComputablePlaneModelBounds.lean:16–20`](../Edition/P/Arithmetic/C/ComputablePlaneModelBounds.lean#L16-L20)) rewrites $\mathrm{jump2}^{[15]}\Gamma$ as six
jumps of $\mathrm{jump2}^{[9]}\Gamma$ (`Function.iterate_add_apply`), using `h.1.jump_iterate_step_bounded 9` for Goodness of $\mathrm{jump2}^{[9]}\Gamma$ and
the chart transfer for the threshold.

**Eight jumps for the arithmetic input.** The function $\Gamma$ is instantiated as eight jumps of the imported base bound: `planeModelBound` is defined by
$\mathrm{jump2}^{[15]}(\mathrm{jump2}^{[8]}(\mathrm{importedBaseBound}\ \mathrm{importedConstantZero}\ \mathrm{importedBlockSize}))(g+d)$
([`EffectivePlaneModelBounds.lean:16–21`](../Edition/P/Arithmetic/E/EffectivePlaneModelBounds.lean#L16-L21)). The eight-jump input
`negative_local_log_sum_eight_jumps` ([`EffectiveLocalLogSumEstimates.lean:96–99`](../Edition/P/Arithmetic/E/EffectiveLocalLogSumEstimates.lean#L96-L99)) is
assembled from `witt_lift_and_elimination_steps` (lines 54–89 of the same file — Witt, vanishing, and height-transfer components, each an upstream theorem) and the two
`baseBound_properties` components, via `local_log_sum_bound_of_prime_selection`; `.to_projective_filtration_bound` converts it to the `IsWittGluingLogBound`
needed by the fifteen-jump theorem. This is the deepest imported input of the whole proof: the local logarithmic sum estimate at scale $J/m$. Everything after
it in this guide is growth bookkeeping.

**From $23$ jumps to $\mathrm{ack}\,28$.** The final comparison (`P.M17739 6–8`,
[`AckermannBoundForIteratedBaseGrowth.lean:11–14`](../Edition/P/Arithmetic/A/AckermannBoundForIteratedBaseGrowth.lean#L11-L14)) collapses $8+15=23$ jumps of the
base bound into one Ackermann evaluation. By `iterate_amplify_le_ack_iterate`, $23$ jumps of a function dominated by $(\mathrm{ack}\,4)^{[5]}$ are dominated by
$(\mathrm{ack}(4+23))^{[5]}=(\mathrm{ack}\,27)^{[5]}$
([`AckermannBoundsForEffectiveGrowth.lean:49–54`](../Edition/P/Vojta/A/AckermannBoundsForEffectiveGrowth.lean#L49-L54)), the domination being
`imported_base_le_ack_four_iterate`: $\mathrm{importedBaseBound}\ \mathrm{importedConstantZero}\ \mathrm{importedBlockSize}\le(\mathrm{ack}\,4)^{[5]}$
([`AckermannBoundsForEffectiveGrowth.lean:82–94`](../Edition/P/Vojta/A/AckermannBoundsForEffectiveGrowth.lean#L82-L94), proved there from a tower bound for the
blocks). Five iterates of $\mathrm{ack}\,27$ cost one level: $(\mathrm{ack}\,27)^{[5]}b\le\mathrm{ack}\,28\,(5+b)$ by `iterate_ack_le_ack_succ`
([`AckermannBoundsForEffectiveGrowth.lean:12–17`](../Edition/P/Vojta/A/AckermannBoundsForEffectiveGrowth.lean#L12-L17)), and commutativity of addition gives
$\mathrm{ack}\,28\,(b+5)$. Finally `plane_model_bound_ackermann` (`P.M35885 28–35`,
[`EffectivePlaneModelBounds.lean:37–45`](../Edition/P/Arithmetic/E/EffectivePlaneModelBounds.lean#L37-L45)) transports the model: the coefficient-height sum is
monotone in the factor, and $D(S)\ge0$ because $|\mathrm{disc}\,F|\ge1$ (`discr_ne_zero`, line 43) and every $\log N\mathfrak l\ge0$. With $b=g+d$ this is
$\mathrm{PlaneHeightBoundForGenusDegree}\ g\ d\ (\mathrm{ack}\,28\,(g+d+5))$, which is precisely the hypothesis `h` of `shafarevich_bound_of_uniform` at
$A=\lambda b.\,\mathrm{ack}\,28\,(b+5)$
([`ShafarevichReductionToGeometricData.lean:75–78`](../Edition/P/Curves/S/ShafarevichReductionToGeometricData.lean#L75-L78)).

Division of labour: the slope-one/Witt assembly (eight jumps) and the reduced-basis machinery (nine jumps) are the substantive imported inputs. Proved in this
chain are the enlargement cost $D(S')\le(1+\log c!)D(S)$, the six-jump absorption of $\mathrm{jump2}^{[4]}\cdot G^{[30]}\cdot(c!+1)$, the $15=6+9$ split, and
the $23$-jump Ackermann comparison. The constants $28$ and $5$ are therefore not optimized: $28=4+23+1$ counts the base level $4$, the $23$ amplification steps,
and the final passage from five $\mathrm{ack}\,27$ iterates to one $\mathrm{ack}\,28$; $+5$ is the five iterates themselves.

```sh
python3 scripts/inventory.py --copies project-02 P.M89177
python3 scripts/inventory.py --read . project-02 P.M89177 | cat -n | sed -n '30,57p'
```
