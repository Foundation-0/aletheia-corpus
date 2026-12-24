# Trace and relations between fibres

[Uniform Bombieri–Lang](../UniformBombieriLang.md) · [Short deductions](../UniformBombieriLang.md#the-short-deductions-worth-reading-first)

## Preparing the bounded field model for the trace argument

The preparatory theorem [P.M19827 363–514](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L363-L514), original and reading `pre`, supplies the data used by P.M41029 before applying the trace-height result. Retain the notation of the preceding two sections and put $k_0=\overline{\mathbb Q}$. The parameter tuple comes from a finite generating tuple $`e`$ of $\Omega/k_0$, and $F$ is an algebraic closure of $`\Omega`$ inside the algebraically closed ambient field $`K`$. These fields are chosen in [P.M19827 520–529](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L520-L529), original `v929462`; $`\Omega`$ is countable because it is finitely generated over the countable field $`k_0`$. The input to `pre` includes the size-$`s`$ bounded-defect condition on the parameter tuple, $|\iota|+N\le s$, the size-$`s`$ equations $`T`$, the exact generic-point test over $`K`$ for the fibre tuple $\xi$ in an extension $L/K$, and the bounded ratio presentation of size $c$ with a nonzero denominator and a nontrivial general-type ratio field. The budgets $B,g,G$ satisfy the three inequalities displayed in the preceding section.

### The field model, its evaluation kernels and scalar descent

The following details expand the field-theoretic part of `pre` without repeating
the trace-height and coefficient-presentation estimates. Write $k_0=\overline{\mathbb Q}$.
The field symbols in each auxiliary lemma are local to that lemma.

**Evaluation in a field tower.** The first identities in
[P.M19827 19–27](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L19-L27)
(`w468006`, `w441663`, `ev`; [reading lines 24–32](../../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L24-L32))
are used both for constructing the model and for comparing the prime ideals.
For a $k$-embedding $j:L\to E$ and a polynomial $Q$ over $k$,

$$
Q(j\circ x)=j(Q(x)).
$$

This follows from compatibility of polynomial evaluation with composition of
algebra homomorphisms. Since the field homomorphism is injective,
$I_k(j\circ x)=I_k(x)$, as an equality of ideals, not just equality on bounded tests.

For $k\subseteq\Omega\subseteq E$, the parameter tuple $`e`$ is in $`\Omega`$ and
the point tuple $x$ is in $`E`$. The map defining $Q_e$ sends $X_i$ in the
parameter block to the constant $e_i$, and $Y_l$ in the point block to $Y_l$.
Its composition with evaluation at $x$ is a $k$-algebra homomorphism.
The evaluation homomorphism at the combined tuple agrees with that composition
on every variable in either summand of the disjoint index set. The source uses
extensionality on those generators to conclude $Q_e(x)=Q(e,x)$ for every $Q$.

**From closed-field points to arbitrary extension-valued solutions.**
[P.M19827 28–33](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L28-L33)
(`w844245`; [reading `aeval_zero_of_vanishing_over_closed`](../../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L33-L38))
takes an algebraically closed extension $K/\Omega$, a finite variable set,
and a set $`T`$ of polynomials over $`\Omega`$.
If $`P`$ vanishes at all $`K`$-valued common zeros of $`T`$, the vanishing-ideal
identity gives $P\in\sqrt{(T)}$. The zero loci of $`T`$ and of its generated
ideal agree because evaluating a polynomial is a ring homomorphism.
For any field extension $E/\Omega$ and common zero $y$ in $`E`$,

$$
(T)\subseteq I_\Omega(y),\qquad
\sqrt{(T)}\subseteq I_\Omega(y).
$$

The second inclusion uses primeness of the evaluation kernel. Consequently
$P(y)=0$. Neither algebraic closedness of $`E`$ nor finite generation of $`T`$
is required. In `pre` this is the implication used to transfer the
$`K`$-point genericity test to arbitrary extension-valued tuples.

**Nonzero denominators.**
[P.M19827 34–39](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L34-L39)
(`w348245`; [reading `rescaleUnit`](../../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L39-L44))
starts with the fraction representation $a=p(x)/q(x)$ given by membership in
the generated intermediate field. If $q(x)=0$, division in the field as
formalized in Lean gives $a=0$; the proof replaces the numerator and denominator
by $0$ and $1$. Otherwise multiplication by the nonzero $q(x)$ gives
$p(x)=q(x)a$. This is why the resulting representation always has a nonzero
denominator, even before it is used in a finite product of denominators.

**Constructing the two fields rather than postulating them.**
[P.M19827 185–194](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L185-L194)
(`w763651`; [reading `exists_generated_field_tower_lift`](../../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L190-L199))
chooses the intermediate fields $R=\Omega(\xi)$ and $M=F(\xi)$ inside $L$.
The restriction of scalars of $M$ to $`\Omega`$ contains every $\xi_l$ and thus
contains $R$. The map $j:R\to M$ is the inclusion with codomain restricted to
$M$, and $v:M\to L$ is its underlying field inclusion. The model coordinate
$\rho_l$ is $\xi_l$ equipped with its membership proof in $R$.
The $k$-algebra structures are compositions through $`\Omega`$; the two
scalar-tower identities are verified on scalars. To show generation of the
whole field, the proof uses `w887455` in
[P.M57778 21–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M57778.lean#L21-L22)
([reading `adjoin_eq_top_of_le`](../../Edition/P/AdditionalResults/G/GeneralTypeDescentAndProducts.lean#L27-L28)).
This lemma lifts the inclusion of an intermediate field in the field generated
by the underlying values of its proposed generators to an inclusion inside
that intermediate field. Here the underlying values of both tuples are
exactly the original $\xi_l$. It proves the required identities

$$
\Omega(\rho)=R,\qquad F(j\circ\rho)=M,\qquad v(j(\rho_l))=\xi_l.
$$

The first two statements are generation identities in two different ambient
fields; the last is an equality in $L$.

**The monomial bridge used in the general-type descent.**
[P.M84306 45–63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L45-L63)
(`w287700`, `w938328`, `w535553`, `w209985`, `w560915`;
[reading lines 51–69](../../Edition/P/UniformPoints/G/GenericPointAndTensorSpecialization.lean#L51-L69))
defines polynomial independence of a finite coefficient family $(c_n)$
relative to a tuple $x$ by the implication

$$
\sum_n Q_n(x)c_n=0\quad\Longrightarrow\quad Q_n=0\text{ for every }n.
$$

On the vector space of polynomial families $(Q_n)$ use the linear map
$\Phi(Q)=\sum_n Q_n(x)c_n$. Its basis is the product-indexed family with one
monomial in one component and zero in the other components. On the basis
indexed by $(n,m)$ its image is $x^m c_n$. The implication in the definition
is equivalent to injectivity of $\Phi$, hence to linear independence of the
image of this basis. This establishes the equivalence `w938328`.

If $x$ is algebraically independent and $(c_n)$ is linearly independent over
$k(x)$, each coefficient $Q_n(x)$ of a zero sum is zero by field-linear
independence. Algebraic independence gives $Q_n=0$, proving `w535553`.
Conversely `w209985` first proves independence over the generated subalgebra
$k[x]$: write each coefficient as a polynomial evaluation and use polynomial
independence. The fraction-field independence lemma then extends independence
to $k(x)$. No extra algebraic independence hypothesis is imposed in this
reverse implication. Finally with the singleton coefficient family $c=1$,
polynomial independence is precisely algebraic independence of $x$ (`w560915`).
In P.M19827 225–228 the proof uses `w560915` and `w938328` to pass from
algebraic independence to linear independence of the monomials over $F$.
It transfers the latter to $`K`$ via `v341924` and applies the two equivalences
in reverse.

### Why the generic-point test permits descent of the coefficient field

These are the two field properties needed by the preparation theorem `pre`.
The original is project-04 [P.M19827 196–230](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L196-L230) (`toF`, `w177561`, `v341924`, `w877883`) and [232–251](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L232-L251) (`w281695`). Compare the [reading proof](../../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L201-L256).

Write $I_\Omega(x)$ for the evaluation kernel over $`\Omega`$. The finite coordinate tuple $\xi$ lies in an extension $L$ of $`K`$, with $\Omega\subseteq F\subseteq K\subseteq L$ and $F$ algebraically closed. The hypothesis `hK` (line 200) says that every polynomial over $`K`$ vanishing at $\xi$ vanishes at each $x\in K^\nu$ satisfying $I_\Omega(\xi)\subseteq I_\Omega(x)$. This is an implication about relations, not an assertion that every such $x$ has the full kernel of $\xi$.

**Return from the closed field to the generic tuple (`toF`, lines 196–198).** Map the ideal $I_\Omega(\xi)$ into $F[X_i:i\in\nu]$ by mapping its coefficients. The tuple $\xi$ satisfies every polynomial in the resulting image set. If a polynomial $`P`$ over $F$ vanishes at every $F$-valued solution of this set, the earlier vanishing lemma `w844245` implies $P(\xi)=0$. This uses algebraic closedness of $F$, not of $L$. In particular the test applies to a polynomial with arbitrary coefficients in $F$, even though the solution set is defined by relations over $`\Omega`$.

**Apply a linear functional to coefficients (`w177561`, lines 202–209).** Suppose $m_a$ are polynomials over $F$, $c_a\in K$, and for a finite index set $S$,

$$
\sum_{a\in S}c_a m_a(\xi)=0.
$$

For each admissible $x\in F^\nu$, its image in $K^\nu$ still satisfies the kernel inclusion, since the embedding preserves evaluations. The hypothesis `hK` therefore gives $\sum_a c_a m_a(x)=0$ in $`K`$. Now let $\phi:K\to F$ be any $F$-linear map. Applying it to this identity gives

$$
\sum_{a\in S}\phi(c_a)m_a(x)=0.
$$

Apply `toF` to the polynomial with coefficients $\phi(c_a)$ to obtain the same identity at $\xi$. The linear map is applied to a relation evaluated at an $F$-valued solution, not directly to elements of $L$; no multiplicativity of $\phi$ is assumed.

**Clear denominators before extending linear independence (`v341924`, lines 210–220).** Let $(\psi_a)$ be an $F$-linearly independent family in $F(\xi)$. Choose polynomials $p_a,q_a$ over $F$ with $q_a(\xi)\ne0$ and $p_a(\xi)=q_a(\xi)\psi_a$. For a finite relation $\sum_{a\in S}c_a\psi_a=0$ over $`K`$, put

```math
D=\prod_{b\in S}q_b(\xi),\qquad
m_a=p_a\prod_{b\in S\setminus\{a\}}q_b.
```

Then $D\ne0$ and $m_a(\xi)=D\psi_a$ for $a\in S$. Apply `w177561` to the relation $\sum_a c_a m_a(\xi)=0$. Cancellation of $D$ yields $\sum_a\phi(c_a)\psi_a=0$. Independence over $F$ implies $\phi(c_a)=0$ for all $a\in S$. Since this holds for every $F$-linear functional on $`K`$, the dual-separation lemma implies $c_a=0$. This proves independence over $`K`$ without assuming $K/F$ is finite.

**Match the transcendence degrees (`w877883`, lines 221–230).** Assume $F$ has characteristic zero. Let $J:E\hookrightarrow L$ be the given $F$-embedding of the finitely generated extension $E/F$, with image in $F(\xi)$. Corestrict $J$ to $E'=K(J(E))$ and call this map $j$. By construction $K(j(E))=E'$. Choose a transcendence basis $z$ of $E/F$. The monomials in $J(z)$ are linearly independent over $F$ and belong to $F(\xi)$; the preceding lemma makes them linearly independent over $`K`$. Hence $j(z)$ is algebraically independent over $`K`$. The earlier algebraicity lemma `w897264.v784864`, applied to $j$, $z$ and the generation property, gives algebraicity of $E'$ over $K(j(z))$. Thus $j(z)$ is a transcendence basis and

$$
\operatorname{trdeg}_K E'=\operatorname{trdeg}_F E.
$$

The proof invokes the supplied `GeneralTypeDescends` input with this equality and the generation property. This transfers general type of $E'/K$ to $E/F$; it does not establish general-type descent independently of that input.

**Relative algebraic closedness over the smaller field (`w281695`, lines 232–251).** Here characteristic zero is required for $`\Omega`$, and $F/\Omega$ is algebraic as well as algebraically closed. An element $a\in\Omega(\xi)$ algebraic over $`\Omega`$ is represented by $c\in F$: its minimal polynomial over $F$ is irreducible and of degree one. Choose $p,q$ over $`\Omega`$ with $p(\xi)=q(\xi)c$ and $q(\xi)\ne0$. Map the polynomial $p-cq$ to $`K`$ and apply `hK`. Injectivity of $F\hookrightarrow K$ gives

$$
p(x)=q(x)c\quad\text{for every }x\in F^\nu\text{ with }I_\Omega(\xi)\subseteq I_\Omega(x).
$$

There is at least one such $x$ with $q(x)\ne0$: otherwise `toF` applied to the coefficient-mapped polynomial $q$ would imply $q(\xi)=0$. For each $`\Omega`$-automorphism $\sigma$ of $F$, the tuple $\sigma(x)$ satisfies the same kernel inclusion. Since $p,q$ have coefficients over $`\Omega`$, their evaluations commute with $\sigma$, giving both

$$
p(\sigma(x))=q(\sigma(x))c,\qquad
p(\sigma(x))=q(\sigma(x))\sigma(c).
$$

The denominator remains nonzero, so $\sigma(c)=c$. The algebraic closure $F/\Omega$ in characteristic zero is Galois; the fixed-field lemma `InfiniteGalois.mem_bot_iff_fixed` implies $c$ comes from $`\Omega`$. This proves that $`\Omega`$ is relatively algebraically closed in $\Omega(\xi)$.

### How the bounded equations control the model

The following details explain the bounded-coordinate step of `pre`. Use $k_0=\overline{\mathbb Q}$ and retain the model
fields and embeddings of `pre`. The size predicates here are the predicates of
the released proof, rather than logarithmic heights or bounds on extension degrees.

**Transporting a size certificate (P.M19827 259–261, `w064912`).**
[Original](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L259-L261);
[reading `size_at_most_map_iff`](../../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L264-L266).
For a field homomorphism $j:R\to L$, the predicate
$S_g(z,a)$ (`BoundedAlgebraicPresentation z g a`) holds if and only if
$S_g(j\circ z,j(a))$ holds. Its integer-polynomial witness is the same in
both directions. The cardinality condition, nonzero polynomial condition and
size condition are unchanged. With the `none` coordinate denoting $a$, the
identity of evaluations is

$$
H(j(a),j(z))=j(H(a,z)).
$$

The coefficient map is the integer algebra map induced by $j$; injectivity of
$j$ gives the reverse implication for vanishing. No algebraic independence of
$z$ is required for this lemma.

**Why the joint ideal is a minimal prime (P.M19827 262–284, `w750059`).**
[Original](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L262-L284);
[reading `bounded_generators_of_defect_ideal_equations`](../../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L267-L289).
Take $e:\iota\to\Omega$ generating $\Omega/k_0$ and $\rho:\nu\to R$.
Let $g\ge1$, $|\iota|+|\nu|\le g$; the parameter kernel $I_{k_0}(e)$
satisfies `KernelConsequences g`. The family $`T`$ consists of polynomials in the
joint variables satisfying `productCoeff g`. The hypothesis `gen` is the
following equivalence for every field extension $E/\Omega$ and tuple $x$:

$$
I_\Omega(\rho)\subseteq I_\Omega(x)
\quad\Longleftrightarrow\quad
A_e(x)=0\text{ for every }A\in T.
$$

Here $A_e$ is obtained by evaluating just the parameter variables of $A$ at
$`e`$, leaving the other variables indeterminate. In the polynomial ring
$k_0[X_i,Y_l]$ define

```math
J=\big(T\cup\{P(X):P\in I_{k_0}(e),\ \operatorname{productCoeff}(g,P)\}\big),
\qquad I=I_{k_0}(e,\rho).
```

The source uses the injection `Sum.inl` for the parameter-only polynomials.
The reindexing rule preserves their size bound because the injection is
one-to-one and $g\ge1$. Both types of generators lie in $I$: for $`T`$ use
`gen` at $\rho$ and for the parameter-only polynomials use evaluation after
renaming. Thus $J\subseteq I$, and $I$ is prime as an evaluation kernel in a
field. To apply the supplied `tupleAndIdealClosureBounds` input, it remains to
show minimality of $I$ over $J$.

Let $\mathfrak p$ be any prime satisfying $J\subseteq\mathfrak p\subseteq I$.
In lines 271–274 the source realizes $\mathfrak p$ as the kernel of a tuple
$x$ in the field

$$
E=\operatorname{Frac}(k_0[X,Y]/\mathfrak p).
$$

Its coordinates are the images of the residue classes of the variables.
For every joint polynomial $Q$,

$$
Q(x)=0\quad\Longleftrightarrow\quad Q\in\mathfrak p.
$$

Indeed evaluation is the quotient map followed by the injective map into the
fraction field. Write $x_X,x_Y$ for the two restrictions of the tuple.
Pulling $\mathfrak p$ back along the parameter-variable inclusion gives a
parameter ideal contained in $I_{k_0}(e)$, since $\mathfrak p\subseteq I$.
It contains all size-$`g`$ members of $I_{k_0}(e)$ because $`J\subseteq\mathfrak p`$.
The `KernelConsequences` hypothesis gives the reverse ideal inclusion, so
$I_{k_0}(x_X)=I_{k_0}(e)$. This is where bounded generation of the parameter
relations is needed; having just a finite list of arbitrary relations would
not suffice.

The field-lifting lemma `w329800.S.w620623` now supplies a $`k_0`$-embedding
$\phi:\Omega\to E$ sending $e_i$ to $`(x_X)_i`$. The source makes $`E`$ an
$`\Omega`$-algebra using this map and supplies the scalar tower over $`k_0`$.
Thus the combined tuple is $`(\phi(e),x_Y)`$. For $`A\in T`$ the containment
$`J\subseteq\mathfrak p`$ gives $`A(x)=0`$. The identity `ev` turns this into
$`A_e(x_Y)=0`$, so `gen` gives $`I_\Omega(\rho)\subseteq I_\Omega(x_Y)`$.
For every $Q\in I$, its specialization $Q_e$ belongs to $I_\Omega(\rho)$
by `ev`. Hence $Q_e(x_Y)=0$, and applying `ev` again gives $Q(x)=0$.
Consequently $Q\in\mathfrak p$. This proves $I\subseteq\mathfrak p$, and
therefore $I=\mathfrak p$.

The minimal-prime part of the closure input now gives bounded generators for
$I$ at size $U(25,g)$. Along with the coordinate count bound this is precisely
`BoundedDefectTuple (U 25 g) (e,ρ)`. Neither the equality $J=I$ nor a bound on
all elements of $I$ is asserted. The application in `pre` uses $g=2s+2$ here,
and only subsequently invokes the coordinate-size estimate at $U(65,2s+2)$.

**Why bounded generators suffice for recovering the parameter kernel.**
The lemma `w020736.le` in
[P.M99259 14–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99259.lean#L14-L18)
([reading `KernelConsequences.of_dist_le2` and `.le`](../../Edition/P/AdditionalResults/B/BoundedPolynomialMonotonicity.lean#L20-L24))
is an ideal-generation argument. If $I$ is generated by a set of size-$`g`$
polynomials, it equals the ideal generated by all size-$`g`$ members of $I$:
one inclusion follows from containment of the specified generators in this
larger set, and the other follows because all of its members belong to $I$.
Thus to prove $I\subseteq J$ it suffices to prove membership in $J$ of every
size-$`g`$ member of $I$. This is exactly the direction used for the pullback
of the prime $\mathfrak p$ in the preceding argument; no degree bound on
arbitrary ideal combinations is involved.

**Lifting a parameter field from equality of evaluation kernels.**
[P.M99418 47–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99418.lean#L47-L60)
(`w620623`; [reading `exists_algHom_of_same_polynomial_relations`](../../Edition/P/UniformPoints/G/GenericLinearFormSpecialization.lean#L53-L66))
takes a tuple $w$ generating a field $W/k$ and a tuple $r$ in another field $L/k$,
with $I_k(w)=I_k(r)$. The source first shows that $W$ is the fraction field of
$A=\operatorname{im}(\operatorname{ev}_w)$, using field generation to write
each element of $W$ as a fraction of polynomial evaluations.
The range-restricted evaluation map onto $A$ is surjective. The implication
$P(w)=0\Rightarrow P(r)=0$ allows evaluation at $r$ to factor through this
surjection, giving a $k$-algebra map $f:A\to L$ with $f(P(w))=P(r)$.
To prove injectivity, write an element in the kernel of $f$ as $P(w)$ by
surjectivity; $P(r)=0$ implies $P(w)=0$ by the other kernel inclusion.
The fraction-field lift of the injective map $f$ is now defined on all of $W$.
Evaluating this lift on the images of the variable polynomials proves that it
sends $w_i$ to $r_i$ for each $i$. This is the embedding used to equip the
fraction field of the prime quotient with its $`\Omega`$-algebra structure.
The argument needs equality of full kernels. In general, agreement on bounded
tests alone would leave higher degrees open. Here bounded generation and the
known inclusion of kernels supply the other inclusion.

### Assembly of the bounded field model

**Generic relations and the smaller fields (lines 384–420).** Evaluate the parameter variables of each equation $`A\in T`$ at $`e`$, leaving the point variables indeterminate, to obtain a polynomial $A_e$ over $`\Omega`$. The evaluation identity `ev` (P.M19827 24–27) identifies evaluation of $A_e$ with evaluation on the combined tuple. For every field extension $E/\Omega$ and every $x\in E^N$ the proof establishes

$$
I_\Omega(\xi)\subseteq I_\Omega(x)
\quad\Longleftrightarrow\quad
A_e(x)=0\ \text{for all }A\in T.
$$

For the forward implication every $A_e$ belongs to $I_\Omega(\xi)$ by the generic-point test over $`K`$. Conversely every polynomial over $`\Omega`$ vanishing at $\xi$ vanishes on the $`K`$-fibre; the Nullstellensatz over $`K`$ gives the radical-ideal implication at every $`E`$-valued solution (P.M19827 28–33). In particular a relation over $`K`$ holding at $\xi$ holds at every $`K`$-tuple satisfying the $`\Omega`$-kernel inclusion.

Every coefficient of an original ratio polynomial $a_o$ has a polynomial over $`k_0`$ that vanishes at that coefficient and the parameters, but not at some alternative value with the parameters unchanged. The separating-polynomial lemma (P.M19827 40–46) specializes the parameter variables and obtains a nonzero univariate polynomial over their generated field. Each coefficient is therefore algebraic over the image of $`\Omega`$, hence algebraic over the image of $F$. As $F$ is algebraically closed, it lies in the image of $F$ in $`K`$. This yields polynomials $b_o$ over $F$ with $a_o=\operatorname{map}(F\to K)(b_o)$, without increasing degree because the coefficient map is injective. The field-model lemma (P.M19827 185–194) takes $R=\Omega(\xi)$ and $M=F(\xi)$ as fields in $L$, with model coordinates $\rho$, the $`\Omega`$-embedding $j:R\to M$, and the $F$-embedding $v:M\to L$ satisfying $v(j(\rho_i))=\xi_i$. Here $R$ is generated over $`\Omega`$ by $\rho$, and $M$ is generated over $F$ by $j(\rho)$. Evaluation kernels over $`\Omega`$ are unchanged by these embeddings. Thus the generic relation characterization just proved holds also for the model $\rho$.

**Bounding the coordinates and choosing primitive elements (lines 421–467).** Choose a transcendence basis $t$ of $\Omega/k_0$ from $`e`$ and a transcendence basis $y$ of $R/\Omega$ from $\rho$ (P.M19827 47–57). Their combined tuple $z=(t,y)$, with $t$ mapped into $R$, is a transcendence basis of $R/k_0$ with at most $`s`$ coordinates. For brevity write $S_h(z,a)$ for the source's `BoundedAlgebraicPresentation z h a` predicate (an integer-polynomial size condition, not a logarithmic height). To apply the coordinate-size input, the source first bounds the joint evaluation kernel of $(e,\rho)$ using [P.M19827 262–284](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L262-L284). The ideal generated by the fibre equations and the bounded parameter relations lies in that kernel. Any prime between them has exactly the same parameter kernel: realize the prime by a tuple in the fraction field of its quotient ring, use bounded generation to recover the full parameter relations, and identify its parameter field with $`\Omega`$. The remaining coordinates then satisfy the specialized fibre equations, so the generic relation characterization forces every relation of $(e,\rho)$ into the prime. This proves minimality and permits the minimal-prime generator bound. With input $2s+2$, the kernel budget is $U(25,2s+2)$ and the coordinate-size input gives $S_{U(65,2s+2)}(z,a)$ for each coordinate $a$ of $(e,\rho)$.

The coefficient bounds for the $b_o$ follow by applying the separating-polynomial size lemma P.M19827 292–319, transporting the polynomial relations and both evaluation witnesses along the embeddings. The lemma argues by contradiction. If the joint tuple of the proposed coefficient and basis coordinates has no bounded nonzero relation, its bounded relation tests agree with an algebraically independent tuple. Extend this agreement to the parameter tuple and the alternative coefficient value. The transported separating polynomial makes the new distinguished coordinate algebraic over the new parameters, while the bounded relations for those parameters make them algebraic over the new basis coordinates. This contradicts algebraic independence. The resulting size for all coefficients over $j(z)$ is at most $`g`$, by the stated choice of $`g`$.

Each polynomial $b_o$ has at most $(c+1)^s$ monomials in its support, by P.M19827 65–71. There are $N+2\le s+2$ such polynomials. Hence the combined number of support coefficients plus the number of coordinates of $(e,\rho)$ is at most $B$. The primitive-sum lemma (P.M19827 328–338) applies separately to the support coefficients and to $(e,\rho)$. It gives a linear combination $\omega\in F$ of the support coefficients and a linear combination $\theta\in R$ of the coordinates, both with nonnegative integer weights. The images of the former coefficients lie in $k_0(j(z),\omega)$ inside $M$. Every coordinate of $(e,\rho)$ lies in $k_0(z,\theta)$ inside $R$. In particular

$$
R=k_0(z,\theta).
$$

The two combinations satisfy the size-$`U(2,G)`$ predicates over their respective basis tuples. The conversion to a nonzero polynomial relation at size increased by two (P.M19827 287–291) supplies the relation for $\theta$, with total degree at most $U(3,G)+2$. Write the relation as $P(z,\theta)=0$. Since $z$ is algebraically independent, substituting it leaves a nonzero polynomial in the last variable. The minimal polynomial of $\theta$ over $k_0(z)$ divides this polynomial. As $R=k_0(z,\theta)$, its degree is $[R:k_0(z)]$, hence at most $U(3,G)+2$.

**The ratio field after descent (lines 466–514).** The evaluation bound P.M19827 339–349 gives size $`U(2,G)`$ for $b_o(j(\rho))$. Each evaluation belongs to $\Omega(j(R),\omega)$, by the coefficient containment and generation of $R$. Form the ratios $w_i=b_{\mathrm{some}(i)}(j(\rho))/b_{\mathrm{none}}(j(\rho))$. The denominator is nonzero because its image under $`v`$ is the original nonzero denominator. The division lemma (350–352) gives size $U(3,G)$, so the ratios have nonzero polynomial relations of degree at most $U(3,G)+2$ over the basis $j(z)$. The output extends the ratio tuple by repeating $w_0$ at the parameter indices and extends $`e`$ by zeros at the ratio indices. Repeating an entry preserves the generated field, and adjoining zeros preserves $`\Omega`$. This aligns the two index sets in the trace-height input.

Two field properties complete the argument. The relative algebraic closedness of $`\Omega`$ in $R$ is proved using [P.M19827 232–251](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L232-L251). An element algebraic over $`\Omega`$ in $\Omega(\xi)$ lies in the image of $F$, and is represented as $p(\xi)/q(\xi)$ with $`\Omega`$-coefficients and nonzero denominator. The generic-point test transfers the cleared relation to the $F$-valued solutions. There is such a solution where $q$ is nonzero, by the Nullstellensatz. Applying every $`\Omega`$-automorphism of $F$ to that solution shows the element of $F$ is fixed by all these automorphisms, hence is in $`\Omega`$ by the characteristic-zero Galois fixed-field theorem. Injectivity of the model embeddings gives the required assertion in $R$.

The general-type condition descends from $K(v(w))$ to $F(w)$ by P.M19827 196–230. The generic-point test and the Nullstellensatz allow applying any $F$-linear functional $K\to F$ to the coefficients of a polynomial-evaluation relation. After clearing denominators, an $F$-linearly independent family in $F(\xi)$ therefore stays linearly independent over $`K`$. All the resulting coefficients vanish under every such functional, so are zero. Applying this to monomials in a transcendence basis gives algebraic independence over $`K`$, and consequently the equality of transcendence degrees required by the earlier general-type descent theorem. The ratio field over $F$ is nontrivial because otherwise each $v(w_i)$ would belong to the image of $F$ in $`K`$, contradicting the original nontriviality over $`K`$. This supplies the precise field and polynomial data for the call to P.M05357. See the [reading proof](../../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L368-L519) and its [auxiliary model and size lemmas](../../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L190-L357).

### The coordinate-size and ideal-generation inputs

The arithmetic framework distinguishes a bounded algebraic presentation of a coordinate from an equation of bounded degree with unrestricted algebraic coefficients.
The three implications in w511577 of [P.M89610 56–57](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89610.lean#L56-L57) are proved together by w842544 in P.M53525.
Put $F=\overline{\mathbb Q}$, write $I_F(z)$ for the kernel of polynomial evaluation at a tuple $z$, and retain the hierarchy $U$ of the arithmetic framework.
A size-$`g`$ polynomial over $F$ has degree at most $`g`$ and all coefficients exceptional at parameter $`g`$.
A size-$`g`$ tuple has at most $`g`$ coordinates and its full evaluation kernel is generated by its size-$`g`$ polynomials.
A degree-generated ideal, by contrast, is generated by polynomials of bounded total degree without an arithmetic coefficient bound.
For $y$ algebraically independent over $F$, a bounded presentation of $a$ over $y$ means a nonzero integer relation on $(a,y)$ with the integer polynomial size bound and the bound on the length of $y$.
The degree-only presentation permits coefficients in $F$ and imposes the degree bound alone.
The theorem applies in any field extension of $F$ with the joint cardinality bound $|\sigma|+|\kappa|\le g$, where $\sigma$ indexes $a$ and $\kappa$ indexes $y$.
Its three outputs have different sizes:

$$
\begin{gathered}
\text{bounded presentations of all }a_l
\ \Longrightarrow\ \text{size-}U(60,g)\text{ tuple }a,\\
\text{degree-only presentations of all }a_l
\ \Longrightarrow\ I_F(a)\text{ degree-generated at }U(40,g).
\end{gathered}
$$

In the reverse direction, if $a$ is a size-$`g`$ tuple, the range of $y$ is contained in that of $a$, and $a_l$ is algebraic over $F(y)$, then $a_l$ has a bounded presentation over $y$ at $U(40,g)$.
The algebraicity condition is needed only for this last conclusion.
See the [reading statement](../../Edition/P/AdditionalResults/B/BoundedPolynomialAndFieldStatements.lean#L62-L64).

**A common field for exact prime-ideal realizations.**
The field-extension input w710439 is proved in [P.M82457 8–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82457.lean#L8-L61).
For a field tower $k\subseteq\Omega$, take

$$
E=\overline{\operatorname{Frac}(\Omega[X_r:r\in\mathbb R])}.
$$

The variable tuple $y_r$ in $`E`$ is algebraically independent over $`\Omega`$ by independence of the polynomial variables. The polynomial ring embeds into its fraction field, which in turn embeds into its algebraic closure.
This proves w463343.
Its injectivity as a tuple gives uncountability of $`E`$.
The composite algebra map supplies the required scalar tower $k\to\Omega\to E$.
Restrict the real-indexed tuple to the natural-number indices to obtain an infinite independent sequence over $`\Omega`$, and hence also over $k$.
The construction does not require either original field to be countable.

In w411789, let $L$ be a field, let $A$ be a finite-type domain over $L$, and let an algebraically closed extension $E/L$ contain an infinite independent sequence.
Noether normalization supplies an injective $L$-algebra map

$$
h:L[X_1,\ldots,X_s]\longrightarrow A
$$

with $A$ finite as a module over the polynomial ring.
Evaluation at the first $`s`$ independent coordinates gives another injective map from that ring into $`E`$.
The source installs both as algebra structures and uses injectivity to obtain faithful scalar actions.
The algebraically closed lifting theorem then supplies a homomorphism

$$
\phi:A\longrightarrow E
$$

over the polynomial ring.
Its restriction to the normalization ring is the specified evaluation map.
The proof checks separately that $\phi$ respects the original $L$-algebra structure.
For injectivity it considers $\ker\phi$.
Its contraction under $`h`$ is zero because evaluation of the independent coordinates is injective.
The finite integral domain extension over the normalization ring has the property that an ideal with zero contraction is zero, which the source invokes in the kernel argument.
Thus $\phi$ is injective, not merely a map into an algebraic closure.

In w649646 take $A=L[X_i:i\in\sigma]/p$ for an arbitrary prime ideal $p$ and finite index set $\sigma$.
It is a finite-type domain because $p$ is prime.
Apply w411789 to get an injective $\phi$ on the quotient.
Define the tuple by

$$
z_i=\phi(X_i\bmod p).
$$

Evaluation at $z$ equals the composition of the quotient algebra map and $\phi$: the two maps agree on all polynomial variables.
Hence

$$
P(z)=0\ \Longleftrightarrow\ P\bmod p=0
\ \Longleftrightarrow\ P\in p.
$$

In w154650 this argument is used over each of $k$ and $`\Omega`$ inside the same field $`E`$ constructed above.
The result realizes arbitrary prime ideals over both fields as exact evaluation kernels in $`E`$.
It does not merely realize the zero sets of their bounded generators.
This exactness is used when applying the self-instance of the framework condition to a realized prime.
See [reading common field and prime realizations](../../Edition/P/AdditionalResults/C/CommonFieldForPrimeIdealRealizations.lean#L13-L66).

**Minimality forced by coordinate relations.**
The direct prerequisite in [P.M53140 9–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53140.lean#L9-L49) works over an arbitrary field $k$.
Let $z$ be a tuple indexed by $\kappa\sqcup\sigma$, independent on its $\kappa$ block.
For each $l\in\sigma$, let $H_l\ne0$ be a polynomial over $k$ in variables indexed by $\operatorname{Option}(\kappa)$.
The extra variable is the coordinate at $`l`$.
The renaming $e_l$ of e721402 sends that variable to the $`l`$th variable of the second block and the other variables to the first block.
It is injective (w671434).
The evaluation identity w455453 gives

$$
(\operatorname{rename}(e_l)H_l)(z)
=H_l(z_l,z|_\kappa).
$$

The separate identity w788286 evaluates the same expression by viewing $H_l$ as a polynomial in the distinguished variable with polynomial coefficients in $\kappa$.

Suppose $p$ is a prime ideal containing every $\operatorname{rename}(e_l)H_l$ and contained in $I_k(z)$.
The lemma min proves the reverse inclusion.
Let $A=k[X_{\kappa\sqcup\sigma}]/p$ and write $\pi$ for the quotient map.
Give $A$ its algebra structure over $R=k[X_\kappa]$ by the first block.
Every element of $A$ is algebraic over $R$:
constants and first-block variables lie in the image of $R$;
a second-block variable is a root of the nonzero polynomial $H_l$, regarded as a polynomial over $R$ in one variable.
The polynomial remains nonzero in $R[Z]$ because the option-variable equivalence is injective.
Its evaluation is zero in $A$ by membership of the renamed relation in $p$.
Induction on polynomial expressions and the closure of algebraic elements under addition and multiplication prove the claim for every $\pi(f)$.

Now suppose $f(z)=0$ but $f\notin p$.
Then $\pi(f)$ is nonzero in the domain $A$.
The algebraic-element divisibility lemma applied to $\pi(f)$ gives a nonzero $r\in R$ and an element $c\in A$ such that

$$
r=\pi(f)c
$$

after applying the algebra map to the left-hand side.
This does not use an integral equation or require the coordinate relation to be monic.
Lift $c$ to a polynomial $C$ in the original variables by surjectivity of the quotient.
Then $\operatorname{rename}(\mathrm{inl})r-fC$ belongs to $p$.
Since $p\subseteq I_k(z)$, evaluation gives

$$
r(z|_\kappa)=f(z)C(z)=0.
$$

Independence of the first block contradicts $r\ne0$.
Therefore $I_k(z)=p$.
In particular the evaluation kernel is minimal among primes containing the individual coordinate relations.
The lemma is used with both integer-coefficient relations mapped into $F$ and relations originally over $F$.
See [reading min](../../Edition/P/AdditionalResults/M/MinimalPrimeLiftingAndCoefficientDescent.lean#L14-L54).

**Coefficient descent for the full generated ideal.**
In [P.M53140 51–97](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53140.lean#L51-L97), let $k\subseteq E$ be a field extension.
For any $k$-linear functional $\mu:E\to k$, apply it to the coefficients of a polynomial $f$ over $`E`$:

$$
L_\mu(f)=\sum_{\alpha\in\operatorname{supp}f}
\mu(f_\alpha)X^\alpha.
$$

The coefficient identity w548012 holds for every exponent, including those outside the support since $\mu(0)=0$.
In particular $\operatorname{supp}L_\mu(f)\subseteq\operatorname{supp}f$, and w092504 gives

$$
\deg L_\mu(f)\le\deg f.
$$

The map is additive and commutes with multiplication by a variable, by w637150 and w187366.
For multiplication by a scalar $a\in E$ one instead has

$$
L_\mu(af)=L_{\mu\circ m_a}(f),
\qquad m_a(b)=ab.
$$

Here $m_a$ is $k$-linear.
The source does not assert that $L_\mu$ is a ring homomorphism.
For a tuple $c$ over $k$, polynomial induction using these identities proves w300726:

$$
L_\mu(f)(c)=\mu(f(\iota(c))).
$$

In the variable multiplication step the evaluated coordinate is a scalar from $k$, so it can be pulled out through $\mu$.

Let $N\subseteq k[X]$ be an ideal, and let $S\subseteq E[X]$ be a set such that $L_\mu(f)\in N$ for all $f\in S$ and all $\mu$.
The lemma v105279 extends this condition to every element of the ideal generated by $S$.
For a generator it is the hypothesis.
For sums it follows from additivity.
For a polynomial multiple, induct on the multiplying polynomial.
Scalar multiplication changes the functional to $\mu\circ m_a$, which is allowed because the hypothesis quantifies over every functional.
Multiplication by a variable preserves membership because $`N`$ is an ideal.
This is why a single fixed functional would not suffice for the induction.
Finally choose a linear left inverse $\lambda:E\to k$ to the coefficient-field inclusion.
Such a left inverse exists since the inclusion is an injective linear map.
For $P\in k[X]$ one then has

$$
L_\lambda(\iota_*P)=P.
$$

Consequently $\iota_*P\in (S)$ implies $P\in N$.
This statement concerns membership in the whole ideal, not only vanishing at its zero set.
See [reading coefficient functionals and descent](../../Edition/P/AdditionalResults/M/MinimalPrimeLiftingAndCoefficientDescent.lean#L56-L102).

**Lifting the appropriate minimal prime.**
Now suppose $k$ is algebraically closed, the variables $\tau$ are finite, and $p$ is a prime ideal minimal among primes containing the finite family $(H_l)$ under consideration.
The lemma lift in [P.M53140 99–124](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53140.lean#L99-L124) constructs a minimal prime $q$ of the vanishing ideal over $`E`$ of the common zeros of $(H_l)$, with two properties:

$$
\iota_*(p)\subseteq q,\qquad
f\in q\ \Longrightarrow\ L_\mu(f)\in p\ \text{for every }\mu.
$$

For this purpose take $q_0$ to be the vanishing ideal in $E[X_\tau]$ of the image of the $k$-valued zero locus of $p$.
By the Nullstellensatz for the prime $p$, a polynomial over $k$ is in $p$ exactly when it vanishes on that zero locus.
Use the evaluation identity for the coefficient functionals to obtain

$$
f\in q_0\quad\Longleftrightarrow\quad
L_\mu(f)\in p\quad\text{for all }\mu.
$$

The forward implication evaluates the functionals on zero.
The reverse implication uses that the linear dual of $`E`$ over $k$ separates points: an element on which every functional vanishes is zero.
The preceding ideal-descent lemma also implies

$$
\iota_*P\in q_0\ \Longrightarrow\ P\in p.
$$

It follows that $q_0$ is proper, since otherwise this implication applied to $1$ contradicts properness of $p$.

To prove primality, suppose $fg\in q_0$ but $f\notin q_0$.
Choose a functional $\mu$ with $L_\mu(f)\notin p$.
For any other functional $\nu$, the product $L_\mu(f)L_\nu(g)$ vanishes on the $k$-valued zero locus of $p$.
Indeed at every such point the evaluated product $fg$ is zero in the field $`E`$, so at least one factor evaluates to zero.
The corresponding functional of that factor is also zero.
The Nullstellensatz puts $L_\mu(f)L_\nu(g)$ in $p$.
By primality of $p$, $L_\nu(g)\in p$.
Since this holds for every $\nu$, the functional characterization gives $g\in q_0$.

All $k$-valued zeros of $p$ are common zeros of the $H_l$, so the vanishing ideal of the common $`E`$-valued zeros is contained in $q_0$.
Choose a minimal prime $q$ of that ideal below $q_0$.
Its contraction to $k[X_\tau]$ is prime and contains each $H_l$.
The contraction lies in $p$ by the descent implication for $q_0$.
Minimality of $p$ gives equality of this contraction with $p$, proving the first required property of $q$.
The second property follows from $q\subseteq q_0$ and the functional characterization.
The source does not require $q_0$ itself to be a minimal prime.
See [reading lift](../../Edition/P/AdditionalResults/M/MinimalPrimeLiftingAndCoefficientDescent.lean#L104-L129).

**A degree bound for a minimal prime of equations with arbitrary coefficients.**
The theorem w319400 in [P.M53525 22–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53525.lean#L22-L45) takes $k=F$, a family $(H_l)_{l\in\sigma}$ of polynomials on $\tau$ with $|\sigma|,|\tau|\le g$ and $\deg H_l\le g$, and a prime $p$ minimal over that family.
No size-$`g`$ bound on the coefficients of the $H_l$ is assumed.
Use w710439 to obtain an uncountable algebraically closed field $`E`$ extending $F$, and lift to $q$ by the preceding lemma.

Each support has at most $(g+1)^g$ elements by w919638.
Introduce a variable $Y_{l,\alpha}$ for each member of the disjoint union

$$
J=\coprod_{l\in\sigma}\operatorname{supp}H_l.
$$

Thus $|J|\le g(g+1)^g$.
The generic polynomials of gen in P.M53140 are

$$
G_l(Y,X)=\sum_{\alpha\in\operatorname{supp}H_l}Y_{l,\alpha}X^\alpha.
$$

They specialize to $H_l$ on putting $Y_{l,\alpha}=(H_l)_\alpha$, by w105499.
The coefficients of $G_l$ are controlled independently of the actual coefficients of $H_l$.
In the size calculation, each renamed monomial of coefficient one is first controlled at $g+2$ and then multiplied by a new variable.
The auxiliary lemma w679965 raises the polynomial size by one for this multiplication: its degree increases by at most one, and each coefficient is an old coefficient or zero.
The cardinality inequality v952775 is

$$
(g+1)(g+1)^g+2g+9\le U(1,g).
$$

After expanding the first product, this covers the variable block $J$, the variables $\tau$ and the index set of summands for each $G_l$.
The sum clause of the polynomial closure input w316072 applies at $U(1,g)$ and gives

$$
\text{size}(G_l)\le U(1,U(1,g)).
$$

The common zero set of all $G_l$ is therefore invariant under agreement on polynomials at this parameter.
Fix the coefficient variables at the actual coefficients of the $H_l$.
The fibre-ideal input w955294 applies with this fixed parameter tuple and with the uncountable field $`E`$.
Its conclusion on the minimal prime $q$ gives generators of total degree at most

$$
U(9,U(1,U(1,g))).
$$

Every coefficient-functional image of such a generator belongs to $p$ by lift.
Its degree does not increase under the functional.
The hierarchy inequalities in the source enlarge the displayed parameter to $U(11,g)$.
Let $`N`$ be the ideal generated by the elements of $p$ of degree at most $U(11,g)$.
The coefficient-functional descent lemma, applied to the generators of $q$, shows that $P\in p$ implies $P\in N$ because $\iota_*P\in q$.
The reverse inclusion is immediate from the choice of generators.
Thus $p=N$, proving the degree-generated bound.
This argument introduces coefficient variables only for the actual supports, not for the full space of polynomials of a given degree.
See [reading generic coefficient equations](../../Edition/P/AdditionalResults/M/MinimalPrimeLiftingAndCoefficientDescent.lean#L131-L144) and [reading degreeGenerated_of_minimal_prime](../../Edition/P/AdditionalResults/C/CoordinateSizeAndIdealGeneration.lean#L18-L50).

**The three coordinate implications.**
In [P.M53525 47–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53525.lean#L47-L85) write $z=(y,a)$.
Its evaluation kernel is prime because evaluation takes values in a field.
For the first clause, choose for each $a_l$ a nonzero integer relation $H_l$ of size $`g`$ on $(a_l,y)$.
The source maps it into $F[X]$ and renames the distinguished variable into the position $`l`$.
The map on integer coefficients is injective, so the relation remains nonzero before evaluation.
Use the polynomial closure input at $g+1$ (with the option-indexed variables and an empty auxiliary block), obtaining the algebraic coefficient size bound from its integer-map clause.
The size is enlarged to $U(1,g)$, and the injective renaming preserves that bound.
Let $`E`$ now be the common field supplied by w710439 for the original field $`K`$ and $F$.
The image of $z$ in $`E`$ satisfies every renamed equation because field embedding commutes with evaluation.

The common zero set of these equations is invariant under agreement at $U(1,g)$.
Apply the bounded prime-witness input w720146 to this set and the image of $z$.
It returns a prime $p$ generated in size $U(20,U(1,g))$ with

$$
p\subseteq I_F(z),
$$

and the following property (P.M33179 29). Take any tuple $z'$ in $`E`$
with $p\subseteq I_F(z')$. If every polynomial of size at most $U(1,g)$
that vanishes at $z'$ belongs to $p$, then $z'$ lies in the common zero set.
Here the kernel of the image of $z$ agrees with $I_F(z)$ by injectivity of $K\to E$.
Use w710439 to realize $p$ as the exact evaluation kernel of a tuple $z'$ in $`E`$.
The framework condition holds at $z'$ by its self-instance, so all renamed equations belong to $p$.
Apply the minimality lemma min, with the algebraically independent block $y$ of the original tuple.
It gives $p=I_F(z)$.
Thus the combined tuple $(y,a)$ has bounded evaluation kernel at $U(20,U(1,g))$.
The tuple-and-ideal closure input w314714 now applies to its projection onto $a$.
The coordinate functions are bounded rational expressions with denominator one.
This gives the tuple bound $U(35,U(20,U(1,g)))$, which the source enlarges to $U(60,g)$.
This first branch uses arithmetic coefficient size throughout.

For the second clause start instead with nonzero degree-$`g`$ relations $H_l$ over $F$ on $(a_l,y)$.
Their injective renamings still have total degree at most $`g`$.
They belong to $I_F(z)$.
The minimality lemma min shows that $I_F(z)$ is a minimal prime among primes containing these equations.
Apply w319400 directly to these renamed equations and obtain a degree-generated bound $U(11,g)$ on $I_F(z)$.
Use the degree-only coordinate-projection clause of w314714 on the second block.
This yields $U(20,U(11,g))$, which is enlarged to $U(40,g)$.
The proof does not first convert these arbitrary coefficients to bounded algebraic numbers.

The third clause starts with a size-$`g`$ tuple $a$, independent $y$ with range contained in the range of $a$, and a selected coordinate $a_l$ algebraic over $F(y)$.
Form the tuple $(a_l,y)$ by projection from $a$.
Each projected entry has a coordinate-polynomial expression, with denominator one; for entries of $y$ the range inclusion supplies the corresponding index of $a$.
At parameter $U(1,g)$ apply the tuple-closure clause of w314714 to get a bounded evaluation kernel for $(a_l,y)$ at

$$
h=U(35,U(1,g)).
$$

This kernel must contain a nonzero polynomial of size $`h`$.
Otherwise the generating set of size-$`h`$ elements of the kernel would consist only of zero, so the entire kernel would be zero.
The tuple $(a_l,y)$ would then be algebraically independent over $F$.
By the option-coordinate independence criterion, $a_l$ would be transcendental over $F(y)$, contrary to its assumed algebraicity.
The vanishing-tuple clause of w316072 at $`h`$ converts the resulting nonzero size-$`h`$ polynomial over $F$ into a nonzero integer relation at $U(1,h)$.
The cardinality requirement for this application is supplied by the size-$`h`$ tuple bound.
Finally enlarge $U(1,U(35,U(1,g)))$ to $U(40,g)$ and enlarge the bound on the number of independent coordinates to the same parameter.
This is the bounded presentation of $a_l$ over $y$ required by the third clause.

All three branches are combined in w842544, using the polynomial closure, prime-witness, fibre-ideal, tuple-closure and common-field inputs.
These are separate previously proved framework statements; the theorem does not assume the desired coordinate-size implications themselves.
In P.M69090 42 the source supplies the five preceding inputs and obtains w511577.
See [reading coordinate_size_and_ideal_bounds2](../../Edition/P/AdditionalResults/C/CoordinateSizeAndIdealGeneration.lean#L52-L90).

### Specializing valuation domination to algebraic tuples

The coordinate-size theorem also enters the proof of the valuation-specialization input w563564 in [P.M89610 62–65](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89610.lean#L62-L65).
Its proof is [P.M51661 13–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M51661.lean#L13-L53), original w347055.
Put $F=\overline{\mathbb Q}$.
Take tuples $a:\sigma\to K$ and $b:\kappa\to K$ in an $F$-field with bounded defect of $(a,b)$ at $`g`$.
The dimension assumption is $|\sigma|+|\kappa|\le g$.
The valuation hypothesis is domination of the maximum valuation of the coordinates of $a$ by that of $b$, for every valuation subring containing $F$.
In this statement the maximum is over the coordinates alone, without adjoining the value one.
The theorem transfers this hypothesis to algebraic tuples $(\alpha,\beta)$ satisfying inclusion of the full evaluation kernels over $F$.
It produces one positive integer $N\le U(90,g)$ for all such specializations.
The archimedean conclusion has the multiplier $`N`$, the finite valuation conclusion has the factor $v(N)$ on the left, and the bound on the normalized projective logarithmic height of the tuple has additive error $U(91,g)$ when $\alpha\ne0$.
The proof obtains a polynomial relation with nonzero constant coefficient for every tuple of ratios $b_l/a_i$ with $a_i\ne0$.
A general nonzero relation would not suffice for the local estimates below.

**Why the nonzero constant term exists.**

For a field of characteristic zero, write $\mathcal V(u)$ for w518530 in [P.M47174 89–99](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L89-L99).
This asserts that for every valuation subring containing the image of $\mathbb Q$, some coordinate of $u$ has valuation at least one.
The trivial valuation ring is included, so this assertion excludes the empty tuple.
Let $f:\mathbb Q[X_\sigma]\to L$ be evaluation at $u$.
Consider the image in the range ring of $f$ of the ideal of polynomials with zero constant term.
If that ideal image is the whole range ring, its element one has a preimage $`P`$ with constant term zero.
Then $1-P$ vanishes at $u$ and has constant term one.
Clear rational denominators with the nonzero integer multiplier supplied by the source.
The resulting integer polynomial still vanishes and has nonzero constant term.
If the ideal image were proper, the valuation-subring existence theorem would put its image in the nonunits of a valuation subring of $L$ containing the range ring.
That ring contains the images of every rational number, since they are evaluations of constant polynomials.
All coordinate images belong to the image ideal, as they are evaluations of variables with zero constant term.
Their valuations would all be strictly less than one.
This contradicts $\mathcal V(u)$.
Thus the source obtains an integer relation with nonzero constant term without a quantitative bound at this step.

The projection lemma [P.M47174 100–125](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L100-L125) preserves $\mathcal V$ while eliminating one coordinate.
Fix $j$ and a polynomial $\mu$ vanishing at the tuple $`(u_k/u_j)_{k\ne j}`$.
Take an integer tuple $`v`$ on the remaining indices with $`\mu(v)\ne0`$.
Then the shorter tuple $`(u_k-v_k u_j)_{k\ne j}`$ satisfies $\mathcal V$.
For the proof, fix a valuation ring containing the rationals and suppose all the shorter coordinates have valuation strictly below one.
If $v_O(u_j)<1$, every original coordinate also has valuation below one.
For $k\ne j$, use $u_k=(u_k-v_k u_j)+v_k u_j$ and the fact that every integer belongs to the valuation ring.
The ultrametric inequality contradicts the original domination property.
In the other case $v_O(u_j)\ge1$, so $u_j\ne0$.
Division gives $v_O(u_k/u_j-v_k)<1$ for each remaining index.
Polynomial induction proves that evaluation of every integer polynomial at the ratio tuple differs from its integer evaluation at $`v`$ by an element of valuation below one.
Constants give difference zero.
For addition apply the strict ultrametric bound.
For multiplication by a variable, expand the difference as a sum involving the preceding polynomial difference and the coordinate difference.
The integer evaluations and the coordinates of $`v`$ have valuation at most one.
This gives the strict bound for each term and hence their sum.
Apply the conclusion to $\mu$.
Its ratio evaluation is zero, so the nonzero integer $\mu(v)$ would have valuation strictly below one.
Its inverse is rational and belongs to the valuation ring.
Multiplying the strict inequality by the valuation of that inverse would give $v_O(1)<1$, a contradiction.
This proves the shorter tuple assertion without assuming in advance that $u_j$ is a unit in every valuation ring.

The bounded integer tuple used in this step comes from [P.M47174 126–130](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L126-L130).
A nonzero integer polynomial $\mu$ cannot vanish at every point of the product of the grids $`\{0,\ldots,\deg\mu\}`$.
Each grid contains strictly more points than the degree in its individual variable.
The polynomial grid uniqueness theorem therefore gives a point of nonvanishing.
Every entry at that point has absolute value at most $\deg\mu$.
This is the exact size control used for the integer coefficients of the shorter tuple.

**Extracting a suitable prime factor.**

In [P.M47174 131–151](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L131-L151), a nonzero integer polynomial $`P`$ vanishing at a field tuple has a prime factor $W$ vanishing there.
The proof uses unique factorization: a unit cannot evaluate to zero, and a product evaluates to zero only if one factor does.
Suppose now the tuple is written $(x,y)$ and $y$ is algebraically independent over the integers.
For a prime polynomial $W$ vanishing at $(x,y)$, the source proves that $W$ divides every integer polynomial $R$ vanishing there.
Separate the distinguished variable $x$ using the option-variable polynomial equivalence.
The prime polynomial gives a domain quotient of the univariate polynomial ring over $\mathbb Z[Y]$ by its principal ideal.
If the residue class of $R$ in this quotient were nonzero, it would be a non-zero-divisor.
It is algebraic over the parameter polynomial ring, since the quotient is generated by the root of the nonzero polynomial defining it.
The algebraic-element divisibility lemma supplies a nonzero parameter polynomial divisible by that residue class.
Map the quotient to the field by sending its root to $x$ and its parameters to $y$.
The residue class of $R$ maps to zero, and therefore the parameter polynomial maps to zero.
Independence of $y$ makes that impossible.
Thus $R$ belongs to the principal ideal and the required divisibility follows.

Apply this argument in [P.M47174 215–225](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L215-L225) to a tuple $u:\operatorname{Option}(\sigma)\to L$ satisfying $\mathcal V(u)$ whose some-coordinate subtuple is independent.
The relation with nonzero constant term obtained above proves that the full tuple is dependent.
For any nonzero vanishing polynomial $`P`$, choose its vanishing prime factor $W$.
This factor divides the relation with nonzero constant term.
Consequently its own constant coefficient cannot be zero.
Furthermore, if every polynomial $p_i$ has zero constant coefficient, then

$$
\operatorname{constantCoeff}(W(p_i))=\operatorname{constantCoeff}(W)\ne0.
$$

Indeed the constant-coefficient homomorphism commutes with substitution, and each substituted constant coefficient is zero.
The factor need not be the whole original polynomial $`P`$; extracting it is essential to preserve the nonzero constant term.

The estimate [P.M47174 251–305](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L251-L305) controls the coefficient sum of a factor.
If $P\ne0$, $W\mid P$, and $\deg P\le e$, put $D=(e+1)^{|\sigma|}$.
The bound proved is

```math
\|W\|_1\le 2^{3D}\|P\|_1,
\qquad \|Q\|_1=\sum_m|Q_m|.
```

Choose an enumeration of the variable type and substitute $X^{(e+1)^i}$ for the variable indexed by $i$.
On the supports of degree-at-most-$`e`$ polynomials the resulting exponents are distinct, by uniqueness of base-$`(e+1)`$ digit representations.
They all belong to the range of length $D$.
The coefficient formula for the substituted polynomial is the sum over original exponents mapping to the given exponent.
On the bounded support this sum consists of the original coefficient alone.
The support of the substituted polynomial has size at most $D$.
The same digit injection bounds the original support by $D$.
Since total degree of a divisor of a nonzero polynomial cannot exceed the original degree, these facts apply to $W$ as well as $`P`$.
The substituted $`P`$ is nonzero because its nonzero coefficients survive.
Write $P=WQ$.
The substituted $Q$ is nonzero by multiplicativity and the nonvanishing of the substituted $`P`$.
The Mahler measure of a nonzero integer polynomial is at least one.
By multiplicativity, the Mahler measure of the substituted $W$ is at most that of the substituted $`P`$.
The latter is at most $`D\|P\|_1`$, using its support count and the triangle bound on each coefficient.
The coefficient bound in terms of Mahler measure and a binomial coefficient bounds each substituted coefficient of $W$ by $`2^D D\|P\|_1`$.
Transfer this bound to each original coefficient by the digit identity.
Summing at most $D$ of these bounds and using $D\le2^D$ gives the stated $2^{3D}$ factor.
This is why the degree bound on the factor alone is not the only quantitative information used in the next lemma.

**The quantitative induction for a constant-term certificate.**

The structural data w889322 in [P.M19391 37–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19391.lean#L37-L38) are given in a field of characteristic zero.
The parameter tuple $y$ is algebraically independent over $\mathbb Q$, $|\tau|+|\kappa|\le g$, and each entry of $w$ has an integer algebraic presentation of size at most $`g`$ over $y$.
The dependence theorem [P.M70710 59–70](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70710.lean#L59-L70) supplies a nonzero integer relation for a tuple $u$ of bounded rational expressions in $w$ with $|\sigma|\le g$ that is algebraically dependent over $\mathbb Z$.
If the structural budget is $`g`$ and the rational-expression budget is $k>g$, its size is bounded by the certificate bound w429958 at $(3g,k+2)$.
The proof of that input uses the dimension bound for a tuple of rational expressions in the algebraic extension of the independent parameter field.
It first adjoins an independent subfamily of parameters to the dependent tuple until the larger tuple exceeds the parameter transcendence degree.
The bounded elimination result then gives a relation in the combined variables.
The selected parameters are algebraically independent over $\mathbb Z[u]$ by [P.M47174 71–72](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L71-L72).
Consequently, when we separate their variables, each coefficient vanishes at $u$. A nonzero coefficient polynomial gives the required relation.
In the following induction this dependence theorem is used with its original size bound, not an unrestricted dependence assertion.

In [P.M43937 10–34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43937.lean#L10-L34), put

$$
H=8(3g+2)^3+1.
$$

The numerical estimate w609506 shows that the certificate bound w429958 at $(3g,k+2)$, plus $k+1$, is at most $k^H$ when $3g+5\le k$.
The base in the definition of the certificate bound is $(k+2)+3g+3=k+3g+5$. Since $3g+5\le k$, it is at most $2k\le k^2$.
The remaining sum is absorbed by multiplying the larger power by $k$.
Let $p_i$ be integer polynomials in the $w$ variables of size at most $k$ and zero constant coefficient.
Assume the evaluations $u_i=p_i(w)$ satisfy $\mathcal V(u)$.
In the case of an option-indexed tuple with independent some-coordinate evaluations, the previous prime-factor theorem gives full dependence.
Apply the quantitative dependence theorem to the evaluations, viewed as rational expressions with denominator one.
This supplies a nonzero vanishing polynomial $`P`$ of the stated certificate size.
The preceding factor theorem produces $W\mid P$ vanishing on $u$ such that substitution of the $p_i$ into $W$ has nonzero constant term.
The factor coefficient estimate and $\deg W\le\deg P$ bound the size of $W$ at

$$
3(K+1)^{|\operatorname{Option}(\sigma)|}+K,\qquad K=k^H.
$$

For size $`s`$, the total degree is at most $`s`$ and the sum of the absolute values of the coefficients is at most $2^s$.
The integer-polynomial substitution estimate applies to $W$ and the $p_i$.
The source's tower inequalities place the resulting size within $T(8,K)$.
The composite polynomial vanishes at $w$ by composition of evaluation.
Its constant coefficient is nonzero by the prime-factor conclusion.
This is the independent-subtuple branch of the induction.

The complete induction in [P.M43937 35–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43937.lean#L35-L61) uses the number $n$ of polynomials $p_i$.
Its conclusion is a relation in the $w$ variables at budget $T(8,k^{H^n})$, vanishing at $w$ and with nonzero constant coefficient.
The initial conditions include $n\le g$, $3g+5\le k$, and the zero constant coefficient of every $p_i$.
At $n=0$, applying $\mathcal V$ to the top valuation subring would produce an index in the empty type.
For $n+1$, use the same valuation ring to choose an index $j$.
The complement of this index has cardinality $n$, by the option/complement equivalence.
Test whether the ratios $p_i(w)/p_j(w)$ for $i\ne j$ are algebraically independent over $\mathbb Z$.
If they are, the transcendence-degree argument in P.M47174 226–231 gives an index $j'$ such that the evaluations with that coordinate omitted are independent.
Reindex the tuple by the option/complement equivalence for $j'$.
Apply the independent-subtuple result at the current budget.
Monotonicity increases its bound $T(8,k^H)$ to $T(8,k^{H^{n+1}})$.

If the ratio tuple is dependent, use the quantitative dependence result to obtain a nonzero integer polynomial $\mu$ vanishing on it.
For nonzero denominator, the rational-expression certificates are provided by the numerator $p_i$ and denominator $p_j$.
The source also treats a zero denominator explicitly, using the zero numerator and denominator one for the value zero under the field division convention.
The bounded grid lemma chooses integers $v_i$ with $|v_i|\le\deg\mu$ and $`\mu(v)\ne0`$.
Replace the polynomial family by

$$
p'_i=p_i-C(v_i)p_j,\qquad i\ne j.
$$

Every new polynomial has zero constant coefficient, since both original polynomials did.
The product and subtraction bounds, followed by w609506, give size at most $k^H$.
The valuation projection lemma proves $\mathcal V$ for the evaluations of this shorter family.
Invoke the induction hypothesis at the new budget $k^H$.
The identity $(k^H)^{H^n}=k^{H^{n+1}}$ gives exactly the asserted bound for this step.
Thus no extra iteration is inserted in the dependent branch.

In [P.M43937 63–69](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43937.lean#L63-L69), specialize to the family of coordinate variables $p_i=X_i$, with $k=3g+5$.
The structural-data hypothesis gives $|\kappa|\le g$.
Each variable has zero constant coefficient and the initial integer size bound.
The original valuation property is precisely that for their evaluations.
Apply the induction and use the tower and power comparison in lines 67–69 to obtain a polynomial at size $T(20,g)$.
This proves w095070, the bounded valuation-integral-relation input used in P.M51661.
It retains the nonzero constant coefficient in addition to the vanishing identity.

**Transporting integer ratio relations through the full evaluation kernel.**

For [P.M84046 8–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84046.lean#L8-L31), take a distinguished index $i$ and an index map $`e`$ selecting the numerator coordinates.
For any integer polynomial $R$, induction constructs an exponent $n$ and a polynomial $`P`$ over the base field such that, on every tuple $z$ with $z_i\ne0$,

$$
P(z)=z_i^n R((z_{e(l)}/z_i)_l).
$$

For a constant use exponent zero.
For addition of two relations with exponents $n,m$, use exponent $n+m$ and multiply their numerators by the missing powers of $X_i$.
For multiplication by a variable increase the exponent by one and multiply the cleared polynomial by the selected numerator variable.
The identity follows by cancellation of the nonzero denominator.
The specialization lemma spec assumes inclusion of the evaluation kernels of $z$ and $z'$.
If $z'_i\ne0$ then $z_i\ne0$, since otherwise $X_i$ would vanish at both.
Given a ratio relation at $z$, its cleared polynomial vanishes at $z$.
Kernel inclusion transfers that vanishing to $z'$.
Cancel the nonzero factor $(z'_i)^n$ to recover the same integer relation on the specialized ratio tuple.
The constant coefficient of $R$ is unchanged.
The proof uses inclusion of the full evaluation kernels, not merely agreement of bounded tests.

**From a nonzero constant coefficient to local inequalities.**

In [P.M84046 33–57](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84046.lean#L33-L57), fix a valuation ring $O$ of a field and a positive integer $`N`$ whose image is nonzero.
Suppose the constant coefficient of $`P`$ divides $`N`$ and $`P(t)=0`$.
Assume for contradiction that all coordinate valuations are strictly below $v_O(N)$.
Every integer has valuation at most one, and $v_O(N)\le1$.
Polynomial induction proves simultaneously that $v_O(Q(t))\le1$ and

$$
v_O(Q(t)-Q(0))<v_O(N)
$$

for every integer polynomial $Q$.
For constants the difference is zero, strictly below the positive value of $`N`$.
For addition use the weak and strict ultrametric inequalities respectively.
For multiplication by a variable the evaluated product is strictly below $v_O(N)$, using the weak bound for the preceding factor and the hypothesis on the coordinate.
Its constant coefficient is zero.
Apply the strict bound to $`P`$.
Since $`P(t)=0`$, the result is $v_O(P(0))<v_O(N)$.
Divisibility expresses $N=P(0)m$ with integer $m$.
The valuation of $m$ is at most one, contradicting the strict inequality.
Hence some coordinate satisfies $v_O(t_l)\ge v_O(N)$.

For an archimedean absolute value $|\cdot|$ agreeing with ordinary absolute value on the integers, [P.M84046 59–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84046.lean#L59-L85) gives a different estimate.
Suppose $`\|P\|_1\le N`$, $`P(0)\ne0`$, and $`P(t)=0`$.
If $`N|t_l|<1`$ for every coordinate, then $`|t_l|\le1`$ since $`N\ge1`$.
Every nonconstant monomial has a variable with positive exponent.
The product of the other factors has absolute value at most one, and the selected power is at most the selected coordinate's absolute value.
Thus $`N`$ times the absolute value of each nonconstant monomial is at most one.
Separate the constant term from the vanishing evaluation and apply the triangle inequality.
This gives $`N|P(0)|\le\sum_{m\ne0}|P_m|`$.
But the right side is at most $N-|P(0)|$, while $|P(0)|\ge1$.
This is impossible.
Some coordinate therefore satisfies $1\le N|t_l|$.

The combined lemma both in [P.M84046 87–111](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84046.lean#L87-L111) applies these estimates to a tuple of ratios for each nonzero $\alpha_i$.
Assume the integer relations have coefficient sums at most $`G`$ and nonzero constant coefficients.
Use the common integer $N=G!$.
The absolute constant coefficient of each relation is positive and at most $`G`$, so it divides $G!$.
Also $G\le G!$, which permits the same integer in the archimedean estimate.
The integer is nonzero in characteristic zero.
At an infinite place the absolute value on integer scalars is the ordinary absolute value, by the embedding formula for that place.
For each nonzero $\alpha_i$, the archimedean estimate gives an index $`l`$ with $|\alpha_i|\le N|\beta_l|$ after multiplying by the denominator.
For a zero $\alpha_i$ the inequality with the maximum is immediate.
Taking the supremum over $i$ gives the archimedean conclusion.
For an arbitrary valuation subring the divisibility estimate instead yields $v_O(N)v_O(\alpha_i)\le v_O(\beta_l)$.
The finite supremum over $i$ gives the valuation conclusion, using a separate zero-coordinate case and the fact that multiplication preserves order.
The argument does not assume that the valuations of the integers are all one for these specialized finite places.

**Assembly with the exact uniform budgets.**

The final proof in [P.M51661 13–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M51661.lean#L13-L53) starts by choosing a transcendence basis $y$ from the coordinates of $(a,b)$.
The auxiliary matroid-basis construction in P.M84046 133–142 ensures the index cardinality is at most $|\sigma|+|\kappa|$.
It gives independence over $F$, containment of the range in the full coordinate range and algebraicity of each coordinate over $F(y)$.
The third coordinate-size implication applies at $U(1,g)$, which admits both the combined tuple and the basis index type.
It yields bounded algebraic presentations of all the coordinates at $U(40,U(1,g))=U(41,g)$.
Characteristic zero follows from the embedding of $F$ into $`K`$.
For a fixed $i$ with $a_i\ne0$, the ratios $b_l/a_i$ are bounded rational expressions in the original tuple: use the corresponding two coordinate-variable polynomials as numerator and denominator.
The integer relation-elimination input P.M69567 62–83 converts these into bounded algebraic presentations over the same independent parameters at $T(20,U(41,g))$.

The valuation assumption in the framework ranges over valuation subrings containing $F$.
To use the certificate theorem, fix any valuation subring containing $\mathbb Q$.
By P.M84046 121–128, the image of $F$ lies in that subring: each element is integral over the rational field, hence over the subring, which is integrally closed.
The original domination assumption applies.
Since $a_i\ne0$, its valuation is positive.
The finite maximum of the valuations of $b$ is at least that positive value.
A coordinate realizes the required inequality, as in P.M84046 113–119.
Dividing by $v_O(a_i)$ gives $1\le v_O(b_l/a_i)$.
Thus the ratio tuple satisfies $\mathcal V$.
Independence of the parameter tuple over $\mathbb Q$ follows by restricting scalars from $F$ (P.M84046 130–131).
Apply w095070 with the structural budget $T(20,U(41,g))$.
For each nonzero $a_i$ the resulting relation has size

$$
T(20,T(20,U(41,g)))\le U(43,g).
$$

It vanishes on the ratio tuple and has nonzero constant coefficient.
The inequality is obtained by two applications of the tower-to-uniform-bound comparison, at indices 41 and 42.

Put $G=2^{U(43,g)}$ and $N=G!$.
The integer-polynomial size predicate bounds the coefficient sum by $`G`$.
The factorial estimate at line 34 gives $2N\le U(44,g)$.
Monotonicity then gives $N\le U(90,g)$, and factorial positivity gives $N>0$.
For any algebraic specialization with the required kernel inclusion and $\alpha_i\ne0$, the specialization lemma ensures $a_i\ne0$ and transfers its integer relation to the specialized ratios.
The coefficient sum bound and nonzero constant term survive unchanged.
Apply both to all the specialized ratios.
This proves the two local conclusions with the single chosen $`N`$, independently of the specialization.

For the final bound on normalized projective logarithmic height, defined in [P.M80446 21–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80446.lean#L21-L22), assume $\alpha\ne0$.
The source applies the local-to-global theorem w200416 in [P.M04073 134–141](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M04073.lean#L134-L141) with the unit family and the auxiliary exponents both zero.
The archimedean and finite-place hypotheses reduce exactly to the two inequalities just proved.
The extra terms multiplied by the zero exponents vanish, leaving the inequality between the images of the heights in the extended nonnegative reals with additive error $2\log N$.
The height on the right is nonnegative, as is $\log N$.
This permits conversion back to the real inequality.
Using $\log N\le N$ and $2N\le U(44,g)\le U(91,g)$ gives the stated additive error.
The source does not claim that the original function-field valuations themselves equal the arithmetic valuations of the specialization.
It transfers their domination through integer polynomial certificates.
This is the input assembled at P.M69090 44, with the coordinate-size theorem as its only explicit argument.

See the [reading denominator clearing and local estimates](../../Edition/P/AdditionalResults/L/LocalBoundsFromPolynomialRelations.lean#L14-L152),
[quantitative relation induction](../../Edition/P/AdditionalResults/B/BoundedValuationRelations.lean#L16-L75),
and [specialization assembly](../../Edition/P/AdditionalResults/V/ValuationBoundsUnderSpecialization.lean#L19-L59).

## Bounded generators of linear relations and support-preserving coefficient replacement

The next arithmetic input is w013658 in [P.M89610 58–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89610.lean#L58-L61), obtained from w082931 in P.M22779.
Write $F=\overline{\mathbb Q}$ and let $K/F$ be an arbitrary field extension.
The first assertion applies to a tuple $a\in K^\sigma$ of size $`g`$ in the evaluation-kernel sense.
If $c\in F^\sigma$ satisfies $\sum_i c_i a_i=0$, it belongs to the $F$-linear span of vectors satisfying that same relation whose entries are all exceptional at $U(30,g)$.
It is a statement about generators of a vector space, not an assertion that the coefficients of every vector in that space are bounded.
The second assertion concerns a polynomial $P\in F[X_\sigma]$ of total degree at most $`g`$.
The joint tuple consisting of $P(a)$ and $a$ is assumed to have size $`g`$.
The conclusion is a polynomial $P'$ satisfying

$$
\operatorname{supp}P'\subseteq\operatorname{supp}P,\qquad
P'(a)=P(a),\qquad \mathcal B_{U(70,g)}(P').
$$

By [P.M33179 18–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M33179.lean#L18-L25), $\mathcal B_h$ (v071449) requires total degree at most $`h`$ and every coefficient exceptional at $`h`$.
The joint tuple is indexed by $`\mathrm{Option}\,\sigma`$, so its size-$`g`$ condition w179820 also requires $|\sigma|+1\le g$.
Neither the original coefficients of $`P`$ nor its value are assumed exceptional at $`g`$.
Both assertions have the common cardinality hypothesis $|\sigma|+|\kappa|\le g$; the auxiliary index type $\kappa$ is retained from the framework quantifier.
See the [reading statement](../../Edition/P/AdditionalResults/B/BoundedPolynomialAndFieldStatements.lean#L64-L67).
The proof uses the earlier equivalence-extension and invariant-subspace inputs, w126738 and w955294, and the following elementary calculus.

### The calculus of bounded tests and coordinate embeddings

In [P.M99259 13–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99259.lean#L13-L25), increasing a polynomial size parameter preserves both its degree condition and its exceptional-coefficient conditions.
A boundedly generated evaluation ideal is therefore still boundedly generated at every larger parameter.
The argument w020736.le explained above allows containment of an entire ideal to be tested on all of its bounded members.
In contrast, w009786 uses only the degree condition: from arithmetic bounded generation one obtains degree generation, but the reverse implication is not part of this lemma.
Increasing the parameter of a bounded-degree algebraic presentation retains its nonzero witness and its evaluation identity.
Increasing the parameter of a bounded tuple retains both its coordinate count and its ideal-generation property.
For a rational expression, monotonicity increases the bounds on the same numerator and denominator; it preserves the nonzero denominator and the equation relating the expression to the element.

The comparison lemmas in [P.M99259 26–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99259.lean#L26-L40) use the relation $z\sim_h z'$ defined by agreement on the zeros of all $\mathcal B_h$ polynomials.
The implication $z\sim_{h'} z'\Rightarrow z\sim_h z'$ for $h\le h'$ restricts the test family by the polynomial monotonicity lemma.
Symmetry reverses each equivalence of vanishing conditions.
Transitivity composes those equivalences for the same polynomial, including when the three tuples lie in different field extensions.
For an $F$-algebra embedding $j:K\to K'$, evaluation at $j\circ z$ agrees with $j$ applied to evaluation at $z$.
Since $j$ is injective, zero is preserved and reflected, giving w943200.map.
Thus $z\sim_h j\circ z$ at every parameter.
Invariance of a subset under $\sim_h$ likewise implies invariance under $\sim_{h'}$ for $h'\ge h$.
These directions are important: increasing the parameter makes the equivalence stronger, not weaker.

The separate predicate w997872 for an ideal $p$ and a tuple $z$ means

$$
p\subseteq I_F(z),\qquad
\forall Q\in I_F(z),\quad \mathcal B_h(Q)\Rightarrow Q\in p.
$$

Weakening the parameter retains the first inclusion and weakens the quantifier in the second.
If two tuples satisfy this predicate with the same $p$ and parameter, they are equivalent at that parameter by w997872.w942729.
Indeed a bounded polynomial vanishing at the first tuple belongs to $p$ and therefore vanishes at the second; exchange the tuples for the reverse implication.
Every tuple satisfies the predicate for its own evaluation ideal, as both inclusions are then reflexive.
No equality of the full evaluation ideals of the two tuples is required.
The proof of invariance of the zero set of a boundedly generated ideal, w020736.w309973, uses the same restriction to bounded tests.
If $I\subseteq I_F(z)$ and $z\sim_h z'$, every size-$`h`$ member of $I$ vanishes at $z'$, and w020736.le gives $I\subseteq I_F(z')$.
The valuation comparison predicate w734571 has a corresponding weakening lemma for pairs of bounded polynomials; it is not needed to compare coefficients in w082931.
See [reading monotonicity and comparison lemmas](../../Edition/P/AdditionalResults/B/BoundedPolynomialMonotonicity.lean#L19-L46).

For the coefficient estimates in [P.M99259 41–56](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99259.lean#L41-L56), w431187 is the consequence of the earlier exceptional-number theorem that any integer $m$ with $|m|<h$ gives an exceptional scalar at $`h`$.
The source starts with the certificate bound at $|m|+1$ and uses monotonicity.
In particular $0$ is exceptional for $1\le h$ and $1$ for $2\le h$.
For a monomial $cX^\nu$, assume $1\le h$, $c$ exceptional at $`h`$, and $\deg\nu\le h$.
Its total degree is at most $\deg\nu$.
At exponent $\nu$ its coefficient is $c$ and at every other exponent the coefficient is zero.
This proves w229669, including the case $c=0$.
Taking the zero exponent yields the bounded constant-polynomial lemma.
Taking the appropriate single-variable exponent and coefficient one yields w913296.
The latter requires $2\le h$; the proof does not assign size one to an algebraic-coefficient variable at every parameter.

Renaming variables along an injection preserves the polynomial size at positive parameter, by w876644.
For every target exponent there are two cases.
If it is the image of an exponent $\nu$ under the variable injection, the coefficient of the renamed polynomial equals the old coefficient at $\nu$.
Injectivity is used for this coefficient identity.
If it is not an image, its coefficient is zero.
The total degree cannot increase under renaming.
The positive parameter ensures that the zero coefficients introduced in the second case satisfy the exceptional-number condition.
This same-size conclusion is stronger than the general polynomial-closure estimate for arbitrary renamings, since noninjective renamings can add coefficients.
For $h\ge 2$, w858610 and w677186 represent bounded polynomial evaluations and coordinates by rational expressions with denominator one.
See [reading constants, monomials and renaming](../../Edition/P/AdditionalResults/B/BoundedPolynomialMonotonicity.lean#L47-L62).

### Finite sums of unit monomials

The lemma w530893 in [P.M22779 12–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22779.lean#L12-L17) takes a finite index type $\tau$ and a family $M_i=X^{\nu_i}$ of coefficient-one monomials on $\sigma$.
Assume $\deg M_i\le h$ for every $i$ and $|\tau|<h$.
The total-degree bound for a finite sum gives $\deg(\sum_i M_i)\le h$.
For any exponent $\alpha$, the coefficient of the sum is the integer

```math
n_\alpha=\big|\{i\in\tau:\nu_i=\alpha\}\big|.
```

This follows by expanding coefficients of the sum and evaluating each coefficient of a monomial as a zero-one indicator.
The coefficient computation does not require the exponents $\nu_i$ to be distinct.
The inequality $0\le n_\alpha\le|\tau|<h$ puts this scalar in the exceptional set at $`h`$ by w431187.
In particular it also covers exponents absent from the family, for which $n_\alpha=0$.
The result is $\mathcal B_h(\sum_i M_i)$ with no invocation of the general sum-closure budget $U(1,h)$.
This sharper conclusion is specific to a sum of unit monomials and its strict count bound.

In w839670, [P.M22779 18–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22779.lean#L18-L21), take the index type Bool of cardinality two.
The two monomials are one and $X_i$.
Their degrees are bounded by $`h`$ when $3\le h$, and the strict inequality $2<h$ meets the count hypothesis.
The preceding sum lemma gives $\mathcal B_h(X_i+1)$.
The source will use this exact polynomial as the test preserving the coefficient $-1$, rather than normalize a coefficient by a new division operation.
See [reading the monomial sum and linear test](../../Edition/P/AdditionalResults/B/BoundedLinearRelationsAndEvaluations.lean#L18-L27).

### Invariance of the coefficient vectors of a vanishing combination

In [P.M22779 23–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22779.lean#L23-L38), w309973 fixes $a\in K^\sigma$ and assumes that $I_F(a)$ is generated by its size-$`h`$ members.
Let $M_i$ be unit monomials on $\sigma$ indexed by a finite type $\tau$, with

$$
\deg M_i<h,\qquad |\tau|+|\sigma|<h.
$$

For $c\in F^\tau$ write $R_c(X)=\sum_i c_iM_i(X)$.
The set to be proved invariant at $U(9,h)$ is

```math
S=\{c\in F^\tau:R_c(a)=0\}.
```

It is a subset of the coefficient space over $F$, even though $a$ itself is a tuple in the extension $`K`$.
The extension theorem will be applied inside $F$, not inside the possibly non-algebraically-closed field $`K`$.

Introduce the joint polynomial in coefficient variables $C_i$ and point variables $X_j$:

```math
R(C,X)=\sum_i C_i\,\operatorname{rename}_{\mathrm{inr}} M_i.
```

The renaming places the original variables in the second block.
Multiplication by $C_i$ increases the total degree by at most one.
Each product is still a unit monomial, by the multiplication rule for monomials, since both coefficients are one.
The hypotheses give degree at most $`h`$ and $|\tau|<h$.
The sum lemma therefore proves $\mathcal B_h(R)$.
The evaluation identity in line 28 is

$$
R(c,z)=R_c(z)\qquad(z\in F^\sigma).
$$

It follows from the rules for evaluation of sums, products, scalar multiples and renamed polynomials.
The identity is valid for every choice of the coefficient tuple, including one with zero entries.

Suppose $c\in S$ and $c\sim_{U(9,h)}c'$.
We must prove $R_{c'}\in I_F(a)$.
This ideal is prime as the kernel of evaluation into a field, and hence radical.
By the Nullstellensatz over the algebraically closed field $F$, it suffices to prove that $R_{c'}$ vanishes at every $F$-valued common zero of $I_F(a)$.
This step allows the argument to use point tuples over $F$ even when the original tuple $a$ is not over $F$.
Fix such a zero $z\in F^\sigma$.
Use the equivalence extension w126738 with the coefficient tuple $c'$ on the source side, the tuple $c$ on the target side, and the additional tuple $z$.
The cardinality condition holds by the strict bound in the hypothesis.
The source uses symmetry of the given equivalence.
The extension supplies $w\in F^\sigma$ such that

$$
(c',z)\sim_h(c,w).
$$

There is no requirement that $w=z$, or that the original full evaluation ideals of $c,c'$ coincide.

Let $Q\in I_F(a)$ satisfy $\mathcal B_h(Q)$.
Rename its variables into the second block; the injection preserves $\mathcal B_h$ by w876644, and positivity of $`h`$ follows from the strict cardinality inequality.
Since $z$ is a common zero of $I_F(a)$, this renamed polynomial vanishes at $(c',z)$.
By equivalence it vanishes at $(c,w)$.
The evaluation identity for renaming gives $Q(w)=0$.
This proves membership in $I_F(w)$ for every bounded member of $I_F(a)$.
The bounded-generation hypothesis and w020736.le give

$$
I_F(a)\subseteq I_F(w).
$$

As $c\in S$, the polynomial $R_c$ belongs to $I_F(a)$.
The inclusion just proved implies $R_c(w)=0$.
Crucially, $R_c$ need not itself have bounded coefficients: it is the joint polynomial $R(C,X)$ that is bounded.
Thus $R(c,w)=0$ by its evaluation identity.
Transfer this zero using the other direction of the bounded equivalence of joint tuples.
We obtain $R(c',z)=0$ and therefore $R_{c'}(z)=0$.
The argument works for every $z$ in the zero locus of $I_F(a)$.
The radical equality puts $R_{c'}$ in $I_F(a)$, establishing membership of $c'$ in $S$.
This is the full invariance assertion w673381 at $U(9,h)$.
See [reading sectionDefect_of_kernelConsequences](../../Edition/P/AdditionalResults/B/BoundedLinearRelationsAndEvaluations.lean#L29-L44).

### The two cardinality estimates

The arithmetic allowance in [P.M22779 39–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22779.lean#L39-L46) is

$$
(g+1)^g+2g+9\le U(1,g).
$$

The proof v952775 uses the indexed tower rules at base $T(0,U(0,g))$.
The parameter $`g`$ is bounded at every indexed level by monotonicity and the inequality $g\le T(0,U(0,g))$.
The power rule is applied to the base $g+1$ and exponent $`g`$.
The addition rules combine the resulting power with $g+g+9$; the resulting indexed bound is at level four.
The conversion w839805 at $c=0$, tower index four, bounds it by $U(1,g)$.
Write $h=U(1,g)$ for the remainder of the proof.
In particular $`h`$ is positive, larger than $g+1$, and larger than the monomial count plus the tuple counts and the extra option indices below.
These strict inequalities are obtained from the displayed allowance, not from assuming that $`g`$ itself is large.

For v928440, suppose $`P`$ has total degree at most $`g`$ and $|\sigma|\le g$.
Each exponent $\alpha$ in its support is sent to the function $\sigma\to\operatorname{Fin}(g+1)$ whose value at $i$ is $\alpha_i$.
Indeed the exponent in the support is bounded by the degree in that variable, which is at most the total degree.
Equality of the images implies equality of every coordinate of the exponents, hence equality of the finitely supported exponents and of the support elements.
This defines an injection.
The function space has cardinality $(g+1)^{|\sigma|}$, so

$$
|\operatorname{supp}P|\le(g+1)^{|\sigma|}\le(g+1)^g.
$$

The second inequality uses $|\sigma|\le g$ and positivity of $g+1$.
The source counts possible exponent vectors in a box; it does not claim all vectors in that box have total degree at most $`g`$.
The larger box is sufficient for the auxiliary-variable count.
This bound also holds for the zero polynomial, whose support is empty.
See [reading the growth and support estimates](../../Edition/P/AdditionalResults/B/BoundedLinearRelationsAndEvaluations.lean#L45-L52).

### The generators of a linear relation space

For the first branch of w082931 in [P.M22779 48–58](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22779.lean#L48-L58), assume the bounded tuple hypothesis at $`g`$.
Let $V=\ker L_a$, where $L_a:F^\sigma\to K$ is the $F$-linear map $c\mapsto\sum_i c_i a_i$.
Use the unit-monomial family $M_i=X_i$.
For every $c$, evaluation of $\sum_i c_iX_i$ at $a$ is exactly $L_a(c)$ by the sum and scalar evaluation rules.
Consequently membership in $V$ is the vanishing condition of w309973.
The bounded-generation hypothesis increases from $`g`$ to $`h`$.
The family has degree one and the two index blocks have combined count $2|\sigma|$.
The allowance gives $1<h$ and $2|\sigma|<h$.
Thus $V$ is invariant at $U(9,h)$.
Apply the subspace clause of w955294 to $V$ over $F$ at that parameter.
The framework's cardinality condition is satisfied because $|\sigma|+|\kappa|\le g\le h\le U(9,h)$.
The field $F$ is algebraically closed, as required by the framework.
The subspace theorem returns the equality

```math
V=\operatorname{span}_F
\{c'\in V:\forall i,\ c'_i\text{ exceptional at }U(15,U(9,h))\}.
```

This use of w955294 is its subspace clause, not its bound for the generators of vanishing ideals over an uncountable field.
Using $U(a,U(b,g))=U(a+b,g)$ gives the coefficient budget $U(25,g)$.
The source enlarges it to $U(30,g)$ through the two uniform-composition comparisons with inner budget $U(10,g)$.
Monotonicity of exceptional coefficients gives inclusion of the smaller generating set in the one with the stated bound.
Monotonicity of span therefore proves the first assertion for the given vector $c\in V$.
The argument makes no boundedness claim about arbitrary scalar coefficients used in expressing $c$ as a linear combination.
See [reading the linear relation clause](../../Edition/P/AdditionalResults/B/BoundedLinearRelationsAndEvaluations.lean#L54-L64).

### Replacing polynomial coefficients while fixing the evaluated value

For the second branch in [P.M22779 59–89](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22779.lean#L59-L89), let $b=P(a)$ and $S=\operatorname{supp}P$.
The bounded-generation hypothesis now belongs to the evaluation ideal of $t=(b,a)$, indexed by $\operatorname{Option}(\sigma)$.
It does not need to hold separately for $a$.
Take a family of monomials indexed by $\operatorname{Option}(S)$:

$$
M_{\mathrm{none}}=X_{\mathrm{none}},\qquad
M_{\mathrm{some}(\alpha)}
=\operatorname{rename}_{\mathrm{some}}(X^\alpha).
$$

The first monomial records the evaluated value $b$.
The second family contains only monomials from the original support, so no new exponent can be introduced later.
They have coefficient one; the degree of the first is one and the degrees of the remaining monomials are at most $`g`$.
Thus every degree is strictly less than $`h`$.
The total of the two index-block sizes in w309973 is

$$
(|S|+1)+(|\sigma|+1)\le(g+1)^g+g+2<h.
$$

Together with the increased bounded-generation hypothesis this verifies the invariance lemma for the coefficient space of the family.

For a coefficient vector $c:\operatorname{Option}(S)\to F$, define

$$
P_c(X)=\sum_{\alpha\in S}c_{\mathrm{some}(\alpha)}X^\alpha.
$$

The evaluation identity in lines 60–66 is

$$
\left(\sum_o c_o M_o\right)(t)=c_{\mathrm{none}}b+P_c(a).
$$

To see the identity as in the source, split the sum into its distinguished index and the sum over the support.
The first term evaluates to $c_{\mathrm{none}}b$ by evaluation of the variable.
In the second term, evaluation after renaming by some equals evaluation at $a$.
Multiplying the unit monomial by its coefficient is exactly the monomial with that coefficient.
The map rules for scalar multiples and finite sums give the remaining identity.
Denote by $W$ the set of coefficient vectors for which this expression is zero.
The invariance lemma just proved shows that $W$ is invariant at $U(9,h)$.

Define the original coefficient vector $c^0$ by

$$
c^0_{\mathrm{none}}=-1,\qquad
c^0_{\mathrm{some}(\alpha)}=P_\alpha.
$$

Expansion of $`P`$ over its support gives $P_{c^0}=P$.
Hence $c^0_{\mathrm{none}}b+P_{c^0}(a)=-b+P(a)=0$.
In particular $c^0\in W$ even though its coefficients may have no given arithmetic bound.
Use the bounded-representative clause of w126738 over the algebraically closed field $F$, at parameter $H=U(9,h)$.
Its cardinality condition is $|\operatorname{Option}(S)|+|\kappa|\le H$.
The support count and $|\kappa|\le g$ imply this condition since $(g+1)^g+1+g<h\le H$.
It gives $c\in F^{\operatorname{Option}(S)}$ such that

$$
c^0\sim_H c,\qquad
c_o\text{ exceptional at }U(9,H)\quad\text{for all }o.
$$

The invariance of $W$ gives $c\in W$.
At this point its defining relation is $c_{\mathrm{none}}b+P_c(a)=0$, but the coefficient $c_{\mathrm{none}}$ has not yet been identified.
The representative must retain the special value $-1$ in order to give the exact evaluation rather than a scalar multiple.

Apply the bounded test $X_{\mathrm{none}}+1$, whose size bound at $H$ follows from $3\le H$ and w839670.
Its evaluation at $c^0$ is zero.
Equivalence implies that its evaluation at $c$ is zero as well.
This yields $c_{\mathrm{none}}=-1$ exactly.
Consequently the relation defining membership of $c$ in $W$ becomes $-b+P_c(a)=0$.
Thus $P_c(a)=P(a)$.
The proof has not divided by $c_{\mathrm{none}}$, so there is no extra inverse or multiplication budget for the new coefficients.

Finally calculate the coefficients of $P_c$ at every exponent $\nu$:

```math
(P_c)_\nu=
\begin{cases}
c_{\mathrm{some}(\langle\nu,\nu\in S\rangle)},&\nu\in S,\\ 0,&\nu\notin S.
\end{cases}
```

For $\nu\in S$, in the finite coefficient sum the summand indexed by the corresponding support element is the only possible nonzero term.
Any different index has a different exponent because the support type is a subtype of the exponent type.
For $\nu\notin S$, every summand has coefficient zero.
This proves the identity cf in lines 79–83.
If a member of $\operatorname{supp}P_c$ were not in $S$, this identity would force its coefficient to be zero, contradicting support membership.
Therefore $\operatorname{supp}P_c\subseteq S$.
The total degree of $P_c$ is at most that of $`P`$ by the support inclusion; in particular the original bound $`g`$ is retained, not merely the larger size bound.
For an exponent in $S$, the coefficient of $P_c$ is exceptional at $U(9,H)=U(19,g)$.
The two uniform-composition comparisons in the source enlarge this budget to $U(70,g)$.
For every other exponent the coefficient is zero.
The zero-coefficient lemma applies at $U(70,g)$ because the growth inequality $g+65536\le U(70,g)$ supplies its positivity.
Combining the degree estimate and both coefficient cases proves $\mathcal B_{U(70,g)}(P_c)$.
Take $P'=P_c$.
Its support may shrink, which is allowed; no equality of coefficient vectors or of supports is asserted.
If $P=0$, the support index set is empty and the same construction returns the empty sum, hence the zero polynomial.
The source does not need a nonzero hypothesis on $`P`$ for this conclusion.
See [reading the coefficient replacement clause](../../Edition/P/AdditionalResults/B/BoundedLinearRelationsAndEvaluations.lean#L65-L95).
In [P.M69090 43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69090.lean#L43-L43), w137093 assembles these two results by applying w082931 to w409865 and w842139, the already proved fibre-ideal/subspace and equivalence-extension inputs.

## Choosing bounded primitive elements in the two field models

The primitive-sum step above uses [P.M19827 72–118](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L72-L118), original `v418731`. For a finite family $(c_l)_{l\in I}$ integral over a characteristic-zero field $k$, suppose each minimal polynomial has degree at most $`g`$. The proof constructs nonnegative integer coefficients $n_l\le g^{|I|}$ such that every $c_l$ lies in the field generated over $k$ by $\sum_l n_lc_l$.

Embed the ambient field into an algebraic closure $A$ by $\phi$. In $A^I$ form the finite set $S$ of tuples of roots of the respective minimal polynomials, deleting the tuple $\phi(c)$ itself. Each root set has at most $`g`$ elements, so $|S|\le g^{|I|}$. For every $\rho\in S$ the linear polynomial

$$
L_\rho(X)=\sum_l(\phi(c_l)-\rho_l)X_l
$$

is nonzero: some coordinate differs from $\phi(c_l)$. The proof chooses the coefficients simultaneously outside the zero sets of all these polynomials. If every tuple in the grid $`\{0,\ldots,g^{|I|}\}^I`$ were a zero of at least one $L_\rho$, their product would vanish on the grid. Its degree in each variable is at most its total degree $|S|$, which is strictly less than the grid size in that variable. The grid lemma would give a zero polynomial. Since $A$ is a field, some factor would be zero; evaluation at each coordinate unit vector would then give $\rho_l=\phi(c_l)$ for every $`l`$, contrary to the deletion of $\phi(c)$.

Fix a tuple of integers outside these zero sets. Let $M=k(c_l:l\in I)$ and $a=\sum_l n_lc_l$. The extension $M/k$ is finite because the family is finite and algebraic. Any $k$-embedding of $M$ into $A$ agreeing with $\phi$ on $a$ gives a tuple of roots of the original minimal polynomials. If this tuple differed from $\phi(c)$, the chosen coefficient tuple would separate the two images of $a$. It therefore agrees on every generator, hence agrees on $M$. By the characteristic-zero primitive-element criterion used in the source, this implies $M=k(a)$. The final inclusions in lines 113–118 transport this generation statement back along the inclusion of $M$ in the original ambient field.

In [P.M19827 328–338](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L328-L338), the base field for this argument is instead $\overline{\mathbb Q}(z)$. Assume $z$ is algebraically independent and $|z|+1\le g$. A bounded algebraic presentation of size $`g`$ for each $w_l$ then yields a nonzero relation of total degree at most $g+2$ with $z$, hence an algebraic element with minimal polynomial degree at most $g+2$ over this base. The primitive-element lemma gives weights at most $(g+2)^{|I|}$. The condition

$$
(g+2)^{|I|}+2|I|+g+1\le G
$$

allows these integers to be used as bounded coefficients in the sum-evaluation lemma at size $`G`$. Each summand is the monomial of degree one in its corresponding coordinate with the chosen integer coefficient; the coefficient bound follows strictly from the displayed budget. Applying the sum-evaluation lemma (P.M19827 322–327) yields a bounded algebraic presentation at $`U(2,G)`$ for the chosen primitive element. The inclusion of every original $w_l$ in $\overline{\mathbb Q}(z,a)$ is transported from the primitive-element theorem by the inclusion of the base field and of the chosen sum.

This explains the separate uses of the primitive-element lemma in `pre`: it is applied to the actual coefficient family in $F$ and to the joint tuple $(e,\rho)$ in $R$. The natural-integer weights ensure size control in the presentation predicate. The later relative-generator lemma in P.M86469 51–74 only needs a primitive element in a $k$-linear span and does not impose these same integer-weight bounds. See [reading `exists_scalar_mul_integral_poly`](../../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L77-L123).

## Why a separating polynomial bounds the size of a coefficient

The preparatory field model uses a stronger statement than algebraicity of its coefficients over the parameter field. In [P.M19827 287–319](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L287-L319), the size predicate $S_g(z,a)$ requires a nonzero integer polynomial of bounded size vanishing at the option-indexed tuple $(a,z)$, together with $|z|\le g$. The integer coefficients are part of this predicate; a relation over an arbitrary coefficient field with small degree alone is not sufficient.

When $|z|+1\le g$, `w176594` converts a witness for $S_g(z,a)$ to a nonzero polynomial over $\overline{\mathbb Q}$ with `productCoeff` bound $g+2$, still vanishing at $(a,z)$. The integer-to-algebraic-number coefficient map is injective. The bounded polynomial input gives the new coefficient bound and the evaluation identity ensures the relation is unchanged.
For the separating-polynomial lemma `w215399`, write $k_0=\overline{\mathbb Q}$ and assume $|z|+|\eta|+1\le g$, $S_g(z,\eta_i)$ for every $i$, and a size-$`g`$ polynomial $`P`$ over $`k_0`$ with

$$
P(c,\eta)=0,\qquad P(c',\eta)\ne0.
$$

The second condition shows that the specialized univariate polynomial $P(T,\eta)$ is nonzero. The conclusion is $S_{U(10,g+2)}(z,c)$.

Put $g'=g+2$. To obtain the integer relation, line 294 starts from a nonzero relation over $`k_0`$ of size at most $U(9,g')$. Converting it to an integer polynomial costs one more application of the growth bound, giving $U(1,U(9,g'))=U(10,g')$. Why does the input need nine applications? This is the hypothesis of the extension step in `P.M89610 36–37`.

Suppose no nonzero relation over $`k_0`$ of size at most $U(9,g')$ vanishes at $(c,z)$. In an algebraically closed extension $`E`$ choose an algebraically independent tuple $y$ indexed by the same option type as $(c,z)$. The proof takes an algebraic closure of the fraction field of a polynomial ring and uses its variables. The two tuples agree on vanishing for every polynomial of size at most $U(9,g')$. Only the zero polynomial within that bound can vanish at either tuple.
Apply the equivalence-extension input to this agreement, adjoining the extra tuple $(c',\eta)$ on the first side. The variable-count inequality follows from $|z|+|\eta|+1\le g$, with one further coordinate for $c'$. This produces $w$ in $`E`$ indexed by the same option type as $(c',\eta)$ and agreement at the smaller bound $g'$ for the joint tuples

$$
((c,z),(c',\eta))\quad\text{and}\quad(y,w).
$$

The local lemma in lines 302–308 obtains the corresponding bounded vanishing equivalence on every injectively reindexed subtuple. It uses the polynomial bound for renaming along an injection, rather than an assumption that all full evaluation kernels are equal.

Apply this equivalence first to the coordinates occupied by $c,\eta$, and then to those occupied by $c',\eta$. It transfers both the vanishing and the nonvanishing:

$$
P(y_{\mathrm{none}},w_{\mathrm{some}})=0,\qquad
P(w_{\mathrm{none}},w_{\mathrm{some}})\ne0.
$$

By the specialization lemma [P.M19827 40–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L40-L46), the first distinguished coordinate $y_{\mathrm{none}}$ is algebraic over $k_0(w_{\mathrm{some}})$. That lemma views the multivariate polynomial as univariate in the distinguished coordinate, evaluates the other coefficients, and uses the nonvanishing at the alternative value to establish a nonzero polynomial after specialization.

For each $\eta_i$, the conversion from its integer presentation gives a size-$`(g+2)`$ nonzero polynomial $Q_i$ over $`k_0`$ vanishing at $(\eta_i,z)$. Reindex the joint tuples again to transfer $Q_i$ to $(w_{\mathrm{some}(i)},y_{\mathrm{some}})$. The polynomial itself remains nonzero; independence of $y_{\mathrm{some}}$ ensures its specialization in the distinguished coordinate is nonzero. Thus each $w_{\mathrm{some}(i)}$ is algebraic over $k_0(y_{\mathrm{some}})$.
Every element of the field generated by these $w_{\mathrm{some}(i)}$ over $`k_0`$ is algebraic over $k_0(y_{\mathrm{some}})$, as follows by field-generation induction. Transitivity of algebraicity now makes $y_{\mathrm{none}}$ algebraic over $k_0(y_{\mathrm{some}})$, contradicting the independence of the whole tuple $y$. This is the contradiction in lines 316–319. It gives the required bounded relation without bounding the alternative value $c'$.
See [reading `size_at_most_of_separating_polynomial`](../../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L297-L324).

**Evaluating a polynomial with bounded coefficients.** The sum-evaluation lemma [P.M19827 322–327](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L322-L327) requires that the number of variables plus the number of summands plus $|z|+2$ be at most $`G`$. The bounded polynomial input then sums the size-$`G`$ polynomials with resulting bound $U(1,G)$. The coordinate sizes can also be increased to this budget. The quotient/evaluation closure input then gives size $`U(2,G)`$ for the evaluation of the sum. Independence of the reference basis $z$ is required in that input.

In `w824522` (lines 339–349) let $a$ be a polynomial over $F$ and $\xi$ its evaluation tuple in the extension. The proof represents its evaluation using separate variables for every coefficient indexed by $\operatorname{supp}(a)$ and for every coordinate of $\xi$. In particular the new polynomials have the forms

$$
A_m(C,X)=C_m X^m,\qquad m\in\operatorname{supp}(a).
$$

They have degree at most $1+\deg a$ and coefficients zero or one. Their evaluations at the combined tuple sum to $a(\xi)$, with the coefficients embedded from $F$. The sum-evaluation lemma applies to the combined variable count and the summand count under the exact sufficient inequality

$$
2|\operatorname{supp}(a)|+|\nu|+|\tau|+\deg a+2\le G,
$$

where $\nu$ indexes $\xi$ and $\tau$ indexes $z$. This explains why the support cardinality occurs twice: once in the new variables and once in the finite family of summands. The conclusion is $S_{U(2,G)}(z,a(\xi))$.
For division (lines 350–352), the same quotient closure input at size $`G`$ is applied directly to the pair $(a,b)$ and the two coordinate polynomials, with the explicit hypothesis $b\ne0$ and the variable-count bound $|\tau|+2\le G$. It gives $S_{U(1,G)}(z,a/b)$, not $S_G(z,a/b)$. In the preparatory theorem the polynomial evaluations have already acquired size $`U(2,G)`$, so the division raises that budget to $U(3,G)$. Compare [reading evaluation and division lemmas](../../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L327-L357).

## The bounded relation-transfer lemmas for parameter fibres

The transfer in P.M29087 uses three separate conclusions of P.M86320:
the target fibre has a prime vanishing ideal, the ratio independence
and relation survive the transfer, and the new coefficient tuple
can be chosen with the required full kernel inclusion. In the following
write $k_0=\overline{\mathbb Q}$ and $I(t)=\ker(\operatorname{ev}_t)$
for evaluation over $`k_0`$. Write $z\sim_b z'$ for agreement on the
vanishing of all polynomials satisfying the size predicate at $b$.
This bounded agreement is not equality of full kernels.

**Polynomial arrays and their evaluations.**
In [P.M86320 16–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L16-L54), for a finite set $M$ of
finitely supported exponent vectors, the source defines

```math
[M;e](X)=\sum_{m\in M}e_m X^m.
```

If the support of $A$ is contained in $M$, taking $e_m=A_m$
recovers $A$: the extra summands have zero coefficients.
Mapping coefficients commutes with this sum of monomials
(`w524719`), and the corresponding evaluation identity
`w134021` allows the coefficient array to be viewed in
the field containing the evaluation tuple.
The support of the sum is contained in $M$, hence a bound
on the exponents at one coordinate bounds its individual
variable degree (`w686402`).
Evaluation of the coefficient variables in the polynomial
array with formal coefficients $X_m$ specializes it to
the array with coefficients $e_m$ (`w578193`).
An injective field map preserves an evaluation kernel exactly,
by commutation with evaluation and reflection of zero
(`w879837`).

If every $m\in M$ has total exponent at most $B$,
map $m$ to the function $j\mapsto m_j$ into $\operatorname{Fin}(B+1)$.
Every exponent has the required bound and the map is injective
by extensionality of finitely supported functions.
Consequently $|M|\le(B+1)^{|\nu|}$ for the variable index set $\nu$.
The lemma `box` uses the union of the supports of an entire
finite polynomial family as $M$, not a separate full exponent box
for each polynomial. Each member of $M$ actually occurs in some
support. This latter property is used to bound the distinguished
exponent of the relation in P.M29087 115–116.

**Vanishing of rational expressions on the nonzero-denominator locus.**
In [P.M86320 56–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L56-L85), take numerators $a_i$,
one denominator $b$, and a polynomial $`P`$ on the ratio indices.
Polynomial induction gives $n$ and a polynomial $Q$ in the
original variables, chosen independently of the extension field
and evaluation tuple $\xi$, such that for $b(\xi)\ne0$,

$$
Q(\xi)=b(\xi)^n P\big((a_i(\xi)/b(\xi))_i\big).
$$

For constants the pair is $(0,P)$, with the constant interpreted
in the original variable ring.
For addition the pairs $(n,Q),(n',Q')$ give
$(n+n',Qb^{n'}+Q'b^n)$.
For multiplication by the ratio variable $X_i$ the new pair
is $(n+1,Qa_i)$.
The evaluation identity follows from multiplication and cancellation
in the field under the nonvanishing hypothesis.

Assume $\xi$ realizes the full vanishing ideal of a set $X$
and $b(\xi)\ne0$.
Apply the generic-point test to $bQ$, rather than just $Q$.
At $\xi$, the factor $b(\xi)^{n+1}$ is nonzero, so
$(bQ)(\xi)=0$ is equivalent to vanishing of the original ratio
polynomial. At a point $x\in X$ with $b(x)=0$, the extra factor
makes $(bQ)(x)=0$ automatically. At every other point cancel
the nonzero power of $b(x)$.
Thus `v343061` identifies vanishing of the ratio polynomial at
the generic tuple with vanishing at every $x\in X$ with $b(x)\ne0$.
The proof does not require the denominator to be nonzero
everywhere on $X$.

**Realizing a prime kernel with a common fraction field.**
The lemma `v424036` in [P.M86320 87–106](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L87-L106)
starts with a prime ideal $\mathfrak p$ of $K[X_\nu]$.
The field $`E`$ is the fraction field of the domain
$K[X_\nu]/\mathfrak p$.
The tuple $\zeta$ consists of the images of the variable classes.
Equality of algebra homomorphisms on variables shows that
evaluation at $\zeta$ is the composite of the quotient map
and the domain's inclusion into its fraction field.
The inclusion is injective, so $I_K(\zeta)=\mathfrak p$.
If the coefficient field and the variable index set are countable,
the polynomial ring is countable, its quotient is countable,
and the localization cardinality bound gives countability of $`E`$.
For any tuple $x$ in a field $F/K$ with exactly this kernel,
evaluation factors through an injective homomorphism
$K[X_\nu]/\mathfrak p\to F$ and extends to its fraction field.
The resulting map sends $P(\zeta)$ to $P(x)$ for every $`P`$.
The equality of kernels, not just one inclusion, is what
permits this extension to a field embedding.

**Encoding variable coefficients as bounded tests.**
For a polynomial on parameter and point variables, partial
evaluation $\operatorname{ev}_z P$ replaces parameter variables
by their values and leaves the point variables as indeterminates.
In [P.M86320 110–127](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L110-L127), equality of the
two algebra maps on both variable blocks gives

$$
(\operatorname{ev}_z P)(x)=P(z,x).
$$

In a monomial, substitution of a constant contributes degree zero
and substitution of a variable contributes degree at most one.
The degree estimate for the sum of the substituted monomials
therefore gives $\deg\operatorname{ev}_z P\le\deg P$.

The next construction, [P.M86320 129–149](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L129-L149),
takes maps $i:M\to\tau$ and $j:\nu\to\tau$ and forms
a polynomial over $`k_0`$ in the combined tuple variables:

$$
G_{i,j}(Z)=\sum_{m\in M}Z_{i(m)}\prod_{l\in\operatorname{supp}(m)}Z_{j(l)}^{m_l}.
$$

Evaluation at $z$ equals the polynomial array with coefficients
$z_{i(m)}$, evaluated at the coordinates $z_{j(l)}$.
The exponent of each encoded monomial is
$\operatorname{single}(i(m),1)+m.\operatorname{mapDomain}(j)$.
Even if $j$ identifies indices, the total exponent of the
second term equals the total exponent of $m$, by the sum formula
for `mapDomain`. Hence the total degree of each encoded monomial
is at most $`g`$ if $|m|<g$.
Its coefficient is $1$, satisfying the bounded-coefficient predicate.
If $|\tau|+|M|+2\le g$, the polynomial-closure sum bound gives
size $U(1,g)$ for $G_{i,j}$ (`w675137`).
No independent-variable assumption on the chosen coordinate
maps is needed for this evaluation identity.

In [P.M86320 151–179](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L151-L179), assume
$z\sim_{U(3,g)}z'$.
The renaming closure bound transfers a size-$`g`$ equation
on two selected coordinate blocks: rename it along the
map assembling those blocks, then apply the bounded test.
This is `w568198` and requires the sum of the original
and combined index counts to be at most $`g`$.
The encoded array identity transfers its vanishing and nonvanishing
(`w801325`).
For the ratio equations, the source transfers an equality of
the form

```math
[M;z\circ i](z\circ j)\,z_l=[M;z\circ i'](z\circ j).
```

It applies product closure to $G_{i,j}Z_l$ and to
$-G_{i',j}$, then sum closure to the difference.
The two products have size $U(1,U(1,g))$ after enlarging
the smaller inputs; the sum is bounded by $U(3,g)$
using the growth composition inequalities.
This gives `w678029`. In particular quotient identities are
transferred by equations after clearing the denominator, rather
than treating division as an operation on bounded polynomials.

**Transporting the zero partial polynomial.**
In [P.M86320 187–190](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L187-L190), suppose
$z\sim_{U(9,g)}z'$ and $`\operatorname{ev}_{z'} P=0`$
for a size-$`g`$ polynomial $`P`$.
For every point tuple $`v`$ over the algebraically closed field,
the equivalence-extension input gives a tuple $`v'`$ with
$`(z,v)\sim_g(z',v')`$, provided the coordinate-count bound holds.
Since $`\operatorname{ev}_{z'}P`$ is the zero polynomial,
$P(z',v')=0$.
Transfer this equation back to obtain $P(z,v)=0$.
The polynomial evaluation extensionality theorem over the
algebraically closed field gives $\operatorname{ev}_z P=0$.
Thus the conclusion is a polynomial identity, not just
vanishing at one selected tuple.

**Primality of the target fibre's vanishing ideal.**
In [P.M86320 195–248](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L195-L248), let $X$ be the
fibre over $\kappa$ with generic tuple $\xi$, and put
$`X'=\{x:A(\eta,x)=0\ \forall A\in T\}`$.
Let $`K`$ be an uncountable algebraically closed extension of $`k_0`$.
Assume $|\iota|+|\nu|\le s$, that every equation in $`T`$ has
size at most $`s`$, and that $\kappa\sim_{U(9,U(9,U(3,g)))}\eta$.
Write $J=I_K(X')$ for its vanishing ideal over $`K`$.
The supplied fibre-ideal bound applies to the set of joint
parameter/point tuples satisfying the equations of $`T`$,
because that set is invariant under size-$`s`$ agreement.
It gives at most $U(9,s)$ minimal primes of $J$ and generators
of degree at most $U(9,s)$ for each of those primes.
Assume for a contradiction that $J$ is not prime.
For each minimal prime $\mathfrak q$ choose
$f_{\mathfrak q}\in\mathfrak q$ with degree at most $U(9,s)$
and a point $x_{\mathfrak q}\in X'$ at which $f_{\mathfrak q}$
does not vanish.
Such a choice is forced by the bounded-generator conclusion:
if every bounded generator of $\mathfrak q$ vanished on $X'$,
then $\mathfrak q\subseteq J$, and since $J\subseteq\mathfrak q$
the equality would make $J$ prime.

Use the common monomial support $M$ of the $f_{\mathfrak q}$,
with coefficient arrays $e_{\mathfrak q}$.
The bound on the number of monomials gives

$$
|M|\le (U(9,s)+1)^s.
$$

The joint block of all coefficient arrays and all point witnesses
has index set $\operatorname{MinPrimes}(J)\times(M\sqcup\nu)$
and size at most $U(9,s)((U(9,s)+1)^s+s)$.
This is the block to be extended, rather than a single point
or a single polynomial.
The bound on $`g`$ in line 196 ensures that the entire block fits.
Together with the assumed agreement of the parameters, it allows
equivalence extension from $\eta$ to $\kappa$ with this whole block.
Denote the resulting arrays by $\widetilde e_{\mathfrak q}$
and points by $\widetilde x_{\mathfrak q}$.
The transferred agreement is at $U(9,U(3,g))$,
which in particular supplies the size $U(3,g)$ tests.

By the renamed-equation test, each $\widetilde x_{\mathfrak q}$
is a point of $X$.
Put $\widetilde f_{\mathfrak q}=[M;\widetilde e_{\mathfrak q}]$.
The encoded-array test transfers
$f_{\mathfrak q}(x_{\mathfrak q})\ne0$ to
$\widetilde f_{\mathfrak q}(\widetilde x_{\mathfrak q})\ne0$.
Therefore $\widetilde f_{\mathfrak q}(\xi)\ne0$ by the
generic-point property of $\xi$.
The product of these values in the field is nonzero,
so the same generic-point property supplies one point $v\in X$
at which all $\widetilde f_{\mathfrak q}$ are nonzero.
It is important that this common point is chosen after
transferring every polynomial and its witness.

Apply equivalence extension a second time, in the opposite
direction, from the enlarged tuple at $\kappa$ to the enlarged
tuple at $\eta$, now adjoining $`v`$.
The resulting point $`v'`$ is in $X'$ by the equation test.
The product $\prod_{\mathfrak q} f_{\mathfrak q}$ lies in every
minimal prime of $J$ and hence in its radical.
Some power of that product belongs to $J$; it vanishes at $`v'`$.
Since the evaluation field has no nonzero nilpotents,
the product itself vanishes, so one factor does.
The encoded-array test transfers this vanishing back to
$\widetilde f_{\mathfrak q}(v)=0$.
This contradicts the common nonvanishing at $`v`$.
The proof also handles an empty minimal-prime family:
the product is then $1$, and the asserted radical vanishing
at $`v'`$ is already impossible.
This establishes `w403806`, with the larger budget needed for
two successive witness extensions.

**Transferring independence of the selected ratios.**
In [P.M86320 250–294](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L250-L294), take the two
parameter/coefficient tuples $z,z'$ and generic tuples $\xi,\xi'$
for their fibres. The maps $e,i,i'$ select respectively
the defining-equation parameters, the numerator/denominator
coefficient arrays on $M$, and the relation coefficients on $M'$.
Each defining equation has size at most $`g`$, and each exponent
in $M$ or $M'$ has total degree strictly less than $`g`$.
The count $3(|\tau|+|\iota|+|\nu|+|\delta|+|M|+|M'|)+9\le g$
allows the proof to combine these arrays in the polynomial tests.
Write $A_o=[M;z\circ i(o)]$ and $`A'_o=[M;z'\circ i(o)]`$.
Let $`b=A_{\mathrm{none}}`$, $b'=A'_{\mathrm{none}}$.
The hypothesis is $b(\xi)\ne0$ together with independence
of the ratios indexed by the second `some` block, and
vanishing of the relation on the full option-indexed ratio tuple.
The joint tuples agree at $U(9,U(9,U(3,g)))$.

First $b'(\xi')\ne0$. Otherwise $b'$ vanishes on all of $X'$.
For every $y\in X$, extend the parameter agreement by $y$
to obtain $x\in X'$ with the smaller bounded agreement.
The membership follows from the defining-equation test,
and the encoded-array test gives $b(y)=0$.
The generic-point test would imply $b(\xi)=0$,
contrary to the hypothesis.

Suppose now that a nonzero polynomial $P'$ over $`K`$ vanishes
on the selected ratios at $\xi'$.
There is no size restriction on $P'$.
Consider the finite family $\mathcal H$ of all polynomials
on the parameter/coefficient block and a new ratio block
satisfying the size predicate at $U(9,U(3,g))$
whose partial evaluation at $z'$ is not the zero polynomial.
The finiteness is the supplied bounded-polynomial count,
used with empty auxiliary index set.
Over $`K`$, the product

$$
P'\prod_{H\in\mathcal H}\operatorname{ev}_{z'}H
$$

is a nonzero polynomial. Polynomial evaluation extensionality
therefore supplies a tuple $u$ at which the product is nonzero.
In particular $P'(u)\ne0$ and all the indicated partial
polynomials are nonzero at $u$.
The choice is made using the arbitrary $P'$ as one extra
factor, not by assuming that $P'$ is one of the bounded tests.

Let $r$ be the selected independent ratio tuple at $\xi$.
The source establishes agreement at $U(9,U(3,g))$ between
$(z,r)$ in the field containing $\xi$ and $(z',u)$ in $`K`$.
For a bounded joint polynomial $H$, vanishing at $(z,r)$
implies that $`\operatorname{ev}_z H=0`$, by independence over $`K`$.
The zero-partial-polynomial lemma gives
$`\operatorname{ev}_{z'}H=0`$, hence $H(z',u)=0$.
Conversely, if $H(z',u)=0$, the choice of $u$ forces
$`\operatorname{ev}_{z'}H=0`$. The same lemma in reverse
gives $`\operatorname{ev}_z H=0`$, and evaluation at $r$ gives zero.
This proves both directions of agreement, including tests
that have identically zero partial evaluation.

Use equivalence extension at input size $U(3,g)$ on these
two enlarged tuples, adjoining the original generic point $\xi$.
It gives a point $x$ over $`K`$ on the new side with the
required smaller agreement.
Renamed defining equations show $x\in X'$.
The array nonvanishing test ensures $b'(x)\ne0$.
For each selected ratio the original identity
$b(\xi)r_i=A_{\mathrm{some}(\mathrm{some}(i))}(\xi)$
transfers by the multiplication-equation test to

$$
b'(x)u_i=A'_{\mathrm{some}(\mathrm{some}(i))}(x).
$$

Cancel the nonzero denominator.
The generic ratio vanishing lemma applied to $P'$ and $\xi'$
now gives $P'(u)=0$, contradicting its selection.
Therefore the new selected ratios are algebraically independent.
This argument rules out relations of arbitrary degree, using
only bounded tests and the additional witness extension.

**Transferring the specified relation.**
For the second conclusion, [P.M86320 295–305](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L295-L305),
fix any $x\in X'$ at which $b'(x)\ne0$.
Extend the bounded agreement from $z'$ to $z$ with both
$x$ and its full option-indexed tuple of ratios.
The corresponding point $y$ is in $X$ by the defining equations,
and $b(y)\ne0$ by the encoded-array test.
The accompanying ratio block at $y$ equals the true ratios there,
by the transferred multiplication equations and cancellation.
The original relation vanishes on this tuple by the generic
ratio vanishing lemma for $X$.
Encode the relation using the coefficient array on $M'$.
Its vanishing transfers to the full ratio tuple at $x$.
This holds for every $x\in X'$ with nonzero denominator,
so the generic ratio vanishing lemma for $X'$ gives the
specified transferred relation at $\xi'$.
Together these are the two conclusions of `v159054`.

**Choosing coefficient tuples with full kernel inclusion.**
The remaining lemma `w700363` in
[P.M86320 308–343](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L308-L343) begins with a coefficient
tuple $c$ at $\kappa$, a bounded-defect tuple $\eta$ at $`G`$,
and the framework condition for $\kappa$ relative to $I(\eta)$ at $U(35,U(20,G))$.
Here $2|\iota|+|\pi|+2\le G$, where $\pi$ indexes $c$.
The set of joint tuples equivalent to $(\kappa,c)$ at $`G`$
is invariant at $`G`$, by transitivity of bounded agreement.
The supplied prime-selection input at $`G`$ therefore gives
a prime $\mathfrak p\subseteq I(\kappa,c)$ with bounded
generators at $U(20,G)$, and ensures that tuples satisfying
the framework condition at $`G`$ relative to $\mathfrak p$
belong to that equivalence class.

Realize $\mathfrak p$ as $I(\zeta)$ in a countable fraction
field $`E`$ by `v424036`.
Write $\zeta_0=\zeta\circ\operatorname{inl}$ for the parameter
block. The source proves the exact equality

$$
I(\zeta_0)=I(\eta).
$$

For the forward inclusion, the tuple-and-ideal closure input
at $U(20,G)$ applies to $\zeta$ and its coordinate projection.
The projection coordinates are bounded rational expressions
in $\zeta$ (the corresponding coordinate variables suffice).
It gives bounded generators of $I(\zeta_0)$ at $U(35,U(20,G))$.
Each of these vanishes at $\kappa$: rename it to the parameter
block of $\zeta$, use $\mathfrak p\subseteq I(\kappa,c)$,
and evaluate. The framework condition at $\kappa$ transfers
these bounded generators into $I(\eta)$.
Thus the entire ideal $I(\zeta_0)$ is contained in $I(\eta)$.

For the reverse inclusion, use the bounded generators at $`G`$
of $I(\eta)$ itself.
The full kernel inclusion in the framework condition gives
vanishing of each such generator at $\kappa$.
Embed $`E`$ in $`K`$ over $`k_0`$ by the given embedding input;
the embedded $\zeta$ has kernel exactly $\mathfrak p$.
The prime-selection conclusion gives size-$`G`$ agreement
of this embedded tuple with $(\kappa,c)$.
Injective renaming of the generator into the joint variables
preserves its size bound. Its vanishing at $(\kappa,c)$
therefore transfers to the embedded $\zeta$, hence to $\zeta$.
This proves inclusion of the bounded generators, and thus
$I(\eta)\subseteq I(\zeta_0)$.

Realize this common prime kernel in its own countable fraction
field $k$. The universal maps of `v424036` give embeddings
$k\to E$ and $k\to K$ sending every polynomial evaluation of
its generic tuple to the corresponding evaluation at
$\zeta_0$ and $\eta$.
Use these embeddings as the $k$-algebra structures.
The embedding input now supplies $\psi:E\to K$ **over $k$**.
For every parameter polynomial $`P`$, compatibility with these
structures gives $\psi(P(\zeta_0))=P(\eta)$.
Taking $`P`$ constant shows compatibility over $`k_0`$;
taking $P=X_i$ shows $\psi(\zeta_{0,i})=\eta_i$.
Consequently the image of the entire tuple is $(\eta,c')$,
where $c'$ is the image of the other block of $\zeta$.
Its full kernel is $\mathfrak p$, by injectivity.
The prime-selection conclusion yields
$(\kappa,c)\sim_G(\eta,c')$, and the choice of $\mathfrak p$
gives $I(\eta,c')\subseteq I(\kappa,c)$.
This is stronger than choosing any tuple satisfying the
bounded agreement. In P.M29087 the inclusion is restricted
to the relation-coefficient block before applying general-type
specialization.

See the [reading array and fraction-field lemmas](../../Edition/P/UniformPoints/B/BoundedPolynomialRelationTransfer.lean#L22-L141),
[encoded tests](../../Edition/P/UniformPoints/B/BoundedPolynomialRelationTransfer.lean#L149-L196),
[primality and ratio transfer](../../Edition/P/UniformPoints/B/BoundedPolynomialRelationTransfer.lean#L201-L311),
and [compatible coefficient realization](../../Edition/P/UniformPoints/B/BoundedPolynomialRelationTransfer.lean#L314-L349).

## Transferring dominance between parameter fibres

The result in [P.M29087 205–221](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29087.lean#L205-L221), original `w087040`, reading `uniform_dominance_transfer`, takes a bounded family of equations $`T`$ and two parameter tuples $\kappa,\eta$ in an algebraically closed uncountable field $`K`$ over $\overline{\mathbb Q}$. For the parameter index set $\iota$ and ambient dimension $`N`$, assume $|\iota|+N\le s$ and that every $`A\in T`$ satisfies `productCoeff s` (P.M16746 24–25). Write $X_\lambda$ for the fibre at $\lambda$. The tuple $\eta$ satisfies the bounded-defect predicate and $\kappa$ satisfies the framework conditions relative to $I(\eta)$ at the prescribed larger budget. The conclusion is that a dominance witness for $X_\kappa$ implies a dominance witness for $X_\eta$. The fibres may differ, and the index of the new witness may change.

In [P.M29087 80–125](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29087.lean#L80-L125), the lemma `first` replaces the ambient field of the generic tuple by its generated field and embeds the given general-type ratio field $W$ there. It obtains $d\le N$ with $d>0$, and generators $w$ indexed by $\operatorname{Option}(\operatorname{Fin}d)$, with the coordinates indexed by `some` algebraically independent. The generator presentation gives a common nonzero denominator and numerators in the generic coordinates. The minimal-relation input supplies a nonzero polynomial $R$ generating the evaluation kernel of the embedded tuple, of total degree at most $(N+1)(c+2)^N$. The degree in the distinguished variable is the last-generator minimal polynomial degree of that embedded tuple. The monomial arrays $M,M'$ for the ratios and $R$ have total degrees at most $B$. The proof retains the additional bound on the distinguished exponents in $M'$ relative to the original tuple $w$, using the minimal polynomial degree comparison under the embedding. These bounds also control the subsequent transfer.

In [P.M29087 158–203](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29087.lean#L158-L203) (`mid`), the proof shows that the target fibre has prime vanishing ideal. Each monomial array has cardinality at most $m$ if $(B+1)^{s+1}\le m$. Thus the coefficient block (the numerator and denominator coefficients together with the coefficients of $R$) has cardinality at most $(s+2)m+m$. Write $a$ for this entire original coefficient tuple. The comparison lemma `w700363` produces a new tuple $a'$ such that $(\kappa,a)$ and $(\eta,a')$ agree on the bounded polynomial conditions required by the relation-transfer lemma, and

$$
I(\eta,a')\subseteq I(\kappa,a).
$$

This is full ideal inclusion in addition to bounded agreement. Applying the polynomial relation-transfer lemma at a generic tuple of $X_\eta$ shows that the designated ratios remain algebraically independent and that the transferred tuple of ratios satisfies the transferred polynomial relation. Restricting the displayed ideal inclusion to the relation-coefficient block gives $I(r')\subseteq I(r)$, where $r,r'$ are the old and new coefficients of $R$.

The lemma [P.M29087 20–51](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29087.lean#L20-L51) (original `w745322`) uses this direction of inclusion. It forms the fields generated by each relation-coefficient tuple over $\overline{\mathbb Q}$, and the extensions generated by their corresponding tuples of field generators. The descent lemma supplies general type and the required degree comparison for the old presentation over its coefficient field. The already proved specialization theorem then transfers general type to the new presentation over its coefficient field, and the base-change lemma transfers it to the new extension over $`K`$. Finally P.M29087 127–155 (original `v761359`) turns the new ratios into a dominance witness. Repeating numerator indices via a surjection preserves the generated field, and a selected independent ratio is transcendental, ruling out the bottom intermediate field.

The budgets are explicit. In the order of definitions at P.M29087 53–56, put

$$
\begin{aligned}
c&=(s+2)^{2^{s+16}},\\
B&=U(9,s)+(s+1)(c+2)^s+c+s,\\
m&=(B+1)^{s+1},\\
p&=(B+9)(m+s),\qquad g=99(p+1).
\end{aligned}
$$

The inequalities at lines 73–78 and $`N\le s`$ verify the hypotheses of `mid` with these choices. The budget for the framework conditions is $U(35,U(20,U(9,U(9,U(3,g)))))$. The proof at lines 58–71 bounds this by $\operatorname{ackIterate}(7,100^3,s)$. The five nested $U$ applications are bounded by $U(76,g)$ and then by the indexed Ackermann estimate for $U$, applied to the already controlled $`g`$. This bound controls the parameter transfer. The index of the resulting dominance witness can vary. See the [reading proof](../../Edition/P/UniformPoints/G/GeneralTypeDominanceTransfer.lean#L26-L227).

## How a bounded family of equations becomes a parameterized fibre

The separating-polynomial input for equations over $\Omega=\mathbb Q(t)$ is constructed in [P.M65767 18–63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M65767.lean#L18-L63) (original `w856426`, reading `uniform_box_bound_of_inputs`). Its conclusion is the predicate `UniformBoxBoundFromDominance` in P.M16746 60–63. It assumes bounded-degree defining equations with coefficients in $`\Omega`$ and a dominance witness for $S$. The coefficient-field descent below removes this restriction for arbitrary coefficients in $k$.

First replace the possibly infinite family $`T`$ by a family $`(g_i)_{i<n}`$ chosen from $`T`$ with the same zero set. The finite-subset lemma gives $`n\le(s+1)^N`$, where $`N\le s`$ is the ambient dimension. For each $`g_i`$, the bounded monomial expansion uses indices $`\alpha\in(\operatorname{Fin}(s+1))^{\operatorname{Fin}N}`$, with coefficients $`a_{i,\alpha}`$ either zero or actual coefficients of $`g_i`$. Thus every $`a_{i,\alpha}`$ lies in $`\Omega`$. The coefficients may satisfy algebraic relations.

Replace these coefficients by independent *variables* in universal polynomials over $\overline{\mathbb Q}$, denoted `universalPolynomial N s i` in the reading edition. Their specialization at $(a_{i,\alpha})$ evaluates to $`g_i`$ in every ambient field used in the proof. In particular the fibre of the universal family at that tuple is exactly the original common zero set, after interpreting the equations in the ambient field. The proof uses this equality twice, first to transport dominance to the enlarged field and then to recover the hypersurface conclusion over $k$ (lines 41–46 and 52–63).

**Why dominance survives field extension.** The relevant lemma is [P.M73481 32–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L32-L60) (original `w910061`, reading `quarterMin`). For algebraically closed fields $k\subseteq K$ with $k$ of characteristic zero, let $X$ and $X_K$ be the common zero sets of the same family $(g_i)$ of polynomials over $k$, evaluated over $k$ and $`K`$ respectively. If $X$ satisfies the dominance condition at index $n$, the lemma proves the same condition for $X_K$ at index $n$.

Write $\xi$ for the original generic tuple and $E=k(\xi)$ for its coordinate field. The base-change input `BaseChangeProperties2` supplies a compatible extension $L'/K$ and a $k$-algebra embedding $j:E\to L'$. The image of every $k$-linearly independent family in $`E`$ is $`K`$-linearly independent. The proof uses finite generation of $E/k$ and the fact that its elements algebraic over $k$ already lie in $k$ (lines 34–36). The new tuple is $\xi'=j(\xi)$, interpreting each coordinate as an element of $`E`$. The two inputs to the lemma are stated in [P.M32657 70 and 84–89](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L70-L89). Earlier results in the proof supply both inputs.

The generic-point test for $\xi'$ must cover all polynomials over the larger field $`K`$. The auxiliary vanishing lemma ([P.M73481 17–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L17-L19), original `w897614`) uses the Nullstellensatz. A polynomial vanishing on the common zero set over an algebraically closed field belongs to the radical of the ideal generated by the defining equations. It therefore vanishes on every extension-field solution, since some power evaluates to zero in a field. Applied over $`K`$, this gives the implication from vanishing throughout $X_K$ to vanishing at $\xi'$. This tuple solves all the defining equations by transport of evaluation along $j$.

For the converse (lines 47–55), fix $x\in X_K$. If a polynomial over $k$ vanishes at $\xi$, the original generic-point test and the vanishing lemma imply that it also vanishes at $x$. The linear-map factorization lemma ([P.M73481 12–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L12-L15), original `v236714`) thus gives a $k$-linear map $\varepsilon:E\to K$ satisfying $\varepsilon(Q(\xi))=Q(x)$ for every $Q$ over $k$. The factorization first passes through the quotient by the kernel of evaluation, identifies it with the image, and extends the linear map to the whole target space. Choose a $k$-basis $(e_\lambda)$ of $`E`$. The family $(j(e_\lambda))$ is $`K`$-linearly independent, so a second application of the factorization lemma gives a $`K`$-linear map $\ell:L'\to K$ with $\ell(j(e_\lambda))=\varepsilon(e_\lambda)$. Hence $\ell\circ j=\varepsilon$ as $k$-linear maps. Comparing the two $`K`$-linear maps on the monomial basis of $K[X_1,\ldots,X_N]$ yields

$$
\ell(P(\xi'))=P(x)\qquad(P\in K[X_1,\ldots,X_N]).
$$

In particular $P(\xi')=0$ implies $P(x)=0$ for every such $x$. The maps $\varepsilon$ and $\ell$ need only be linear.

The original numerator and denominator polynomials are extended coefficientwise to $`K`$. Their total degrees cannot increase (lines 37–46). If $r_i=a_i(\xi)/b(\xi)$ denotes an original ratio, the new ratio is $j(r_i)$. The new ratio field is $K(j(r_i):i<n)$. Were it the bottom intermediate field over $`K`$, every $j(r_i)$ would be in $`K`$. For any $r_i$ outside $k$, the pair $(1,r_i)$ is $k$-linearly independent, so $(1,j(r_i))$ must be $`K`$-linearly independent, a contradiction (lines 56–60). Thus the new ratio field is still nontrivial. The general-type condition is transported by [P.M73481 26–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L26-L31), original `v924429`. Restrict the codomain of the embedding of the original ratio field to the new ratio field, which is finitely generated over $`K`$ and generated by the images of the original generators, and apply `GeneralTypeStableUnderBaseChange`. These steps give every part of the dominance witness with the unchanged index $n$. See the [reading proof](../../Edition/P/UniformPoints/S/SpecializationAndUniformBoxBounds.lean#L17-L65).

To count the variables, put $q=(s+1)^s$ and

$$
b(s)=q^2+s^2+s+1.
$$

The coefficient-variable index set has cardinality $n(s+1)^N\le q^2$. Thus its cardinality plus $N+1$ is at most $b(s)$. The bounds on the degrees and integer coefficients of the universal polynomials give the required `productCoeff` predicate at $b(s)$. The first two auxiliary lemmas in the module (original `w428105` and `w411932`) control this budget and the composition of the framework's growth functions.

Embed $\overline{\mathbb Q}$ in $k$, using algebraic closedness and characteristic zero, and take the common extension $`K`$ supplied by the framework. The generic-point principle gives a parameter tuple $\eta$ with size parameter $m$; the proof enlarges the universal-equation budget to $m+b(s)$. The dominance-transfer input is applied first, and its output is passed to the fibre-power obstruction input. The latter supplies a polynomial $`P`$ in the parameter variables and $r$ copies of the $`N`$ point variables, where

$$
r\le C_2(m+b(s)),\qquad
C_2(u)\le\operatorname{ackIterate}(19,100^3,u).
$$

The polynomial $`P`$ is nonzero on at least one array in the fibre over $\eta$, and vanishes on rational arrays satisfying the specialized fibre equations and the prescribed parameter relations. It is not yet a polynomial in just the $`N`$ original point variables. This is exactly the type of the obstruction predicate in [P.M16746 57–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L57-L59).

Finally the source controls the total variable budget $n(s+1)^N+rN+1$ and the polynomial bound with `Control 19 (100 ^ 4) (m + budget s)`. It separately bounds $\operatorname{ackIterate}(19,100^3,m+b(s))$ by `Control 20 (100 ^ 1) s` using the bound on $m$ and the two auxiliary lemmas. The last line invokes `points_in_bounded_hypersurface_of_separating_poly` (original `v537254`) with the original algebraic-independence hypothesis on $t$, membership of the actual coefficients in $`\Omega`$, the specialization data, and the nonvanishing and vanishing witnesses. Its output is transported along the fibre equality over $k$, yielding the desired bounded hypersurface. The proof of `points_in_bounded_hypersurface_of_separating_poly` is in an earlier module.

See the [reading proof](../../Edition/P/UniformPoints/U/UniformBoxGrowthAssembly.lean#L16-L68). The composition in [P.M93940 20–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93940.lean#L20-L30) supplies the generic-point, dominance-transfer and fibre-power inputs before passing this bounded hypersurface result into the recursive cover.

---

Previous · [Section bounds and generic fibre powers](FibrePowers.md)

Next · [The lattice obstruction and the recursive cut](RecursiveCut.md)
