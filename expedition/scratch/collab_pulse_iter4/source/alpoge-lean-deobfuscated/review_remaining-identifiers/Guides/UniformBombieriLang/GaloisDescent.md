# Regular sections and Galois descent

[Uniform Bombieri–Lang](../UniformBombieriLang.md) · [Short deductions](../UniformBombieriLang.md#the-short-deductions-worth-reading-first)

## Regular-section spaces, their frame invariance and ordinary scalar extension

The automorphism count uses the finite-dimensional ordinary regular-section space, and the general-type arguments use its scalar extension.
These are the inputs w942037 and w992987 of project-04, not the weighted conductor comparison w364420.
The statements occur in [P.M32806 28–30,67–72](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32806.lean#L28-L72), with the latter two conclusions assembled in [P.M40064 45–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40064.lean#L45-L46).
We first follow the ordinary section properties, then the scalar-extension proof and its rational-extension inputs.
Write $R_D(m)$ for w392597, the submodule with the constant weight function one.
For a discrete valuation ring $O$ over the base field, write $B_D(O,m,g,\gamma)$ for the existential integral-tuple determinant inequality w588642.
Thus

$$
g\in R_D(m)\quad\Longleftrightarrow\quad
\forall O,\ B_D(O,m,g,1).
$$

Here and below the quantifier over $O$ in this description is restricted to the discrete valuation rings containing the base.
This is w602523, not an assertion about all valuation rings.

### Reindexing the determinant and comparing two derivative frames

In [P.M28560 11–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M28560.lean#L11-L26), w917347 compares the determinant for a bijection $e:\sigma'\simeq\sigma$.
Reindex both the rows of $D$ and the columns of the tuple $u$ by the same equivalence.
The resulting matrix is a submatrix along an equivalence on each index set.
The determinant does not acquire a sign, because the two permutations occur together.
Consequently

$$
J_{D\circ e}(u\circ e)=J_D(u).
$$

The local predicate w400288 is unchanged by this reindexing of the derivative family.
In the forward direction take the witness tuple for the new index set and compose it with $e^{-1}$.
Its integrality at $O$ follows coordinate by coordinate from the original witness.
Composing again with $e$ recovers the original tuple.
The determinant identity transfers the required inequality.
In the reverse direction use $u\circ e$ for the integral tuple.
Neither direction changes the degree $m$, the element $g$, or the weight $\gamma$.

The dual-frame condition w387038 includes finite generation, a transcendence basis and the Kronecker delta identities for the derivations.
The lemma w252179 reindexes the transcendence basis and the derivative family simultaneously.
Finite generation is unchanged, the composed basis remains a transcendence basis, and injectivity of $e$ preserves the delta identities.
The next lemma w580538 uses equality of the cardinalities of two transcendence bases with the transcendence degree.
It obtains an equivalence between the index sets without claiming that the two bases consist of the same field elements.
The algebraicity lemma w443746 says that algebraicity over an intermediate field $S$ implies algebraicity over a larger intermediate field $T$.
It uses the algebra structure on $T$ induced by the inclusion and the resulting scalar tower.
It does not assert equality of $S$ and $T$.

Now apply the frame theorem w846000 to two frames $(z,D)$ and $(z',D')$ in [P.M28560 57–66](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M28560.lean#L57-L66).
Choose an equivalence of their index sets using w580538.
The reindexed second frame has a nonzero determinant factor $c$ with

$$
J_{D'\circ e}(u)=cJ_D(u)
$$

for every tuple $u$ with the first index set.
The same $c$ works for every valuation, every degree and every field element.
After using w400288 to reindex the second local predicate, keep the integral witness tuple fixed.
The new right-hand determinant bound has the extra factor $v_O(c)^m$.
The new left-hand side $v_O(c^m g)$ has precisely this factor as well.
Because $c\ne0$, the factor is strictly positive in the valuation group, including when $m=0$.
Cancel it to obtain w683317:

$$
B_D(O,m,g,\gamma)
\quad\Longleftrightarrow\quad
B_{D'}(O,m,c^m g,\gamma).
$$

In particular this comparison changes an ordinary section by the scalar $c^m$, not by $c$ independently of $m$.
The determinant factor is not required to be integral or a unit at every valuation.

See [the reindexing lemmas](../../Edition/P/AdditionalResults/D/DerivationSpaceInvariance.lean#L17-L32) and
[the nonzero scalar comparison](../../Edition/P/AdditionalResults/D/DerivationSpaceInvariance.lean#L63-L72).

### Replacing the inverse-height condition by regular coordinate multiples

The local height of a finite tuple $x$ is $H_x(O)=\max(1,\max_i v_O(x_i))$.
In [P.M28560 28–37](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M28560.lean#L28-L37), w977549 equates the section condition with weight $H_x^{-1}$ to simultaneous ordinary membership.
First assume the inverse-height condition.
Since $H_x\ge1$, replacing the weight $H_x^{-1}$ by one gives ordinary membership of $g$.
The local scalar-multiplication lemma gives ordinary membership of $x_i g$, because

$$
v_O(x_i)H_x(O)^{-1}\le1.
$$

This holds separately at every permitted discrete valuation ring.
Conversely suppose that $g$ and every $x_i g$ belong to $R_D(m)$.
For each $O$, choose a nonzero element $\beta$ among $1$ and the coordinates $x_i$ whose value equals $H_x(O)$.
Such an element exists by the height maximum lemma, even if every coordinate has value less than one.
The section $\beta g$ is ordinary by the relevant one of the hypotheses.
Apply the local scalar-multiplication lemma with $\beta^{-1}$.
Its value is exactly $H_x(O)^{-1}$.
The product $\beta^{-1}(\beta g)$ equals $g$ by nonvanishing of $\beta$.
Thus the conclusion is the original inverse-height condition, not merely membership in a section space with some larger weight.

In [P.M28560 68–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M28560.lean#L68-L79), w751893 applies this equivalence to v080436.
The predicate v080436 allows its own finite basis, its own dual derivations and a nonzero inverse-height section of degree $m$.
Fix any permitted frame $(z,D)$.
Given a witness $(z',D',g)$ for v080436, the frame-comparison lemma supplies a nonzero scalar $c$ which transports the inverse-height condition from $D'$ to $D$.
Use an equivalence of basis index sets to write the transported transcendence basis as a tuple $y$ indexed by the fixed $\sigma$.
The new common section is $c^m g$, which is nonzero.
By w977549 it belongs to $R_D(m)$ and all its coordinate multiples by $y_i$ belong to $R_D(m)$.
Conversely, given a transcendence basis $y$ and a nonzero common section in the fixed frame, choose a derivative frame dual to $y$ using w846000.
Apply w977549 in the fixed frame and then transfer the resulting inverse-height condition to the new frame by w683317.
The scalar again preserves nonvanishing.
This proves precisely the equivalence between v080436 and

$$
\exists y,\ y\text{ a transcendence basis over }k,\quad
\exists g\ne0,\quad g\in R_D(m),\quad y_i g\in R_D(m)\quad(\forall i).
$$

It does not replace the chosen $y$ by the original $z$.
See [the coordinate-multiple equivalence](../../Edition/P/AdditionalResults/D/DerivationSpaceInvariance.lean#L34-L43)
and [the characterization with a fixed frame](../../Edition/P/AdditionalResults/D/DerivationSpaceInvariance.lean#L74-L85).

### The six conclusions for the ordinary filtration

The assembly w761743 is in [P.M28560 81–137](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M28560.lean#L81-L137).
Its first clause uses the bounded-span input w383877 with the auxiliary tuple equal to the frame coordinates.
For $g\in R_D(m)$ the local weight in that input is the zeroth power of the coordinate height.
This is one at every valuation, so the ordinary section hypothesis suffices.
The bound gives a nonzero $\delta$, a natural number $c$ and a finite tuple $\mu$, with

```math
\delta^{m+1}g\in
\operatorname{span}_k(\{1\}\cup\operatorname{range}z)^{c(m+1)}
\cdot V_\mu,
```

where $V_\mu$ is the finite span v657442 of the tuple used in the bound.
Multiplication by $\delta^{-(m+1)}$ returns $g$ to a submodule obtained by multiplying this bounded span by a one-dimensional submodule.
The nonzero hypothesis on $\delta$ justifies this cancellation.
The coordinate span and the tuple span are finitely generated.
Finite products and powers preserve finite generation.
The resulting finite-dimensional containing submodule therefore proves that $R_D(m)$ is finitely generated.
The bound is not a finite enumeration of its elements.

For the multiplication clause, take $a\in R_D(m)$ and $b\in R_D(m')$.
At each permitted valuation use the product lemma for the two local witnesses.
Their determinant weights multiply to $1\cdot1=1$ and their degrees add.
This proves

$$
R_D(m)R_D(m')\subseteq R_D(m+m').
$$

The scalar equivalence for all $m,g$ is then obtained directly by quantifying the local equivalence w683317 over the permitted valuations.

The fourth clause relates v080436 to algebraicity over the field of ratios of ordinary sections.
If v080436 holds, use w751893 to choose a nonzero section $g$ and basis multiples $y_i g$.
The space is nonzero because it contains $g$.
Every basis coordinate is the ratio $(y_i g)/g$, so the field of ratios contains the transcendence basis $y$.
Algebraicity over its generated field passes to the field of ratios by w443746.

In the opposite direction assume the ordinary space is nonzero and the field of its ratios makes $K$ algebraic.
Choose $g\ne0$ in the ordinary space and form

```math
S=\{a\in K:ag\in R_D(m)\}.
```

For every $b\in R_D(m)$ one has $b/g\in S$.
Every ratio $b/b'$ of ordinary elements is a quotient of two elements in $S$, namely $(b/g)/(b'/g)$.
The identity uses only $g\ne0$; it also respects the source convention for division by zero.
Consequently the ratio field is contained in $k(S)$.
Algebraicity passes to $k(S)$, so the source chooses a transcendence basis of $K/k$ contained in $S$.
Use the index equivalence with the fixed frame to obtain a tuple $y$.
The original common section $g$ and the products $y_i g$ satisfy w751893.
At this point the ratio field need only make $K$ algebraic over it; equality with $K$ is a stronger conclusion not assumed in this equivalence.

The first part of the fifth clause starts with a witness for v080436.
For a positive integer $j$, raise the nonzero section to the $j$-th power.
The local power inequality changes the degree from $m$ to $jm$ and changes the weight to $(H_z^{-1})^j$.
Since $H_z^{-1}\le1$ and $j>0$, this weight is at most $H_z^{-1}$.
Monotonicity yields a witness for v080436 at degree $jm$.
The positive exponent condition is necessary for the weight comparison in this proof.

The second part constructs a box of size one in the section space at degree $|\sigma|m$.
Use the fixed-frame characterization to choose $y,g$ and then choose dual derivations for $y$.
The Taylor expansion input w785269 provides $\tau$ with $\tau(y_i)=C(y_i)+X_i$.
The coefficient-space lemma w516983 in [P.M28560 39–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M28560.lean#L39-L41) allows finite sums indexed by any finite type, by reindexing with its equivalence to a finite ordinal.
For each map $p:\sigma\to\mathrm{Bool}$ let

```math
u_p=\prod_i
\begin{cases}g&p_i=\mathrm{true},\\-y_i g&p_i=\mathrm{false},\end{cases}
\qquad
c_p=\prod_i
\begin{cases}y_i&p_i=\mathrm{true},\\1&p_i=\mathrm{false}.\end{cases}
```

The product of the two-term sums in w302275 is

$$
\prod_i\bigl(C(g)\tau(y_i)-C(y_i g)\bigr)
=\prod_i C(g)X_i.
$$

Distributing the product over the Boolean choices yields precisely the filtered-window expression with coefficients $u_p,c_p$.
Thus it equals the monomial with exponent $\gamma=\sum_i e_i$ and coefficient $\prod_i g$.
This is a single monomial identity, not a truncation of a series.
Each factor of $u_p$ is in $R_D(m)$ by the ordinary-section hypotheses and closure under negation.
The local product over the finite index set then places $u_p$ in $R_D(|\sigma|m)$.
The monomial belongs to the required coefficient space by w516983.
The coefficient at $\gamma$ is nonzero because $g\ne0$.
All other coefficients vanish, so the selected exponent satisfies the minimality condition in the box definition.
With weight one at every coordinate, each exponent coordinate is one, providing the required size-one bound.
The proof also covers an empty index set using the empty product and empty exponent.

The last clause starts with general type, rather than with v080436 at a preassigned degree.
Take a finite field-generating set $S$ supplied by the finite-generation hypothesis.
The general-type height theorem w710439, applied to this tuple, gives a positive $m$ and a nonzero section with weight $H_S^{-1}$.
By w977549 it is ordinary and its products with the generators are ordinary.
Each generator is again a ratio with the common nonzero denominator.
Since the generators generate $K$ as a field, the field of ordinary ratios is now the entire field $K$.
This is the stronger generation conclusion w194778, with the existential positive $m$ chosen by the height theorem.

See [the filtered-window identity](../../Edition/P/AdditionalResults/D/DerivationSpaceInvariance.lean#L45-L61),
[the finite-dimensionality and product clauses](../../Edition/P/AdditionalResults/D/DerivationSpaceInvariance.lean#L87-L102),
[the ratio and power clauses](../../Edition/P/AdditionalResults/D/DerivationSpaceInvariance.lean#L103-L122),
and [the box and general-type clauses](../../Edition/P/AdditionalResults/D/DerivationSpaceInvariance.lean#L123-L143).

### Semilinear descent of a stable subspace

The scalar-extension argument first isolates a linear-algebra fact which does not involve regular sections.
In [P.M71183, 9–48, v467982](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71183.lean#L9-L48), let $j:K\to L$ be the given embedding over the base $k$, and let $`U`$ be an $F$-submodule of $L$.
Assume that for every $c\in F$ outside the image of $k$ there are ring homomorphisms $s:F\to F$ and $\alpha:L\to L$ moving $c$ and satisfying

```math
s(c)\ne c,\qquad
\alpha(d\,j(a))=s(d)\,j(a),\qquad
\alpha(U)\subseteq U.
```

Here the second identity is required for every $d\in F$ and $a\in K$.
Put $`W=\operatorname{span}_F j(\{a\in K:j(a)\in U\})`$.
The claim is that every element of $`U`$ in the $F$-span of $j(K)$ belongs to $W$.
It does not yet assert that all of $`U`$ lies in this ambient span.

Write an element of the ambient span as

$$
u=\sum_{a\in S} x_a j(a)
$$

for a finite subset $S$ of $K$.
The source proves the assertion by strong induction on $S$.
The empty sum is zero and belongs to $W$.
If a coefficient of a nonempty sum vanishes, erase its index and apply induction to the strictly smaller set.
Otherwise choose $i\in S$ and multiply by $x_i^{-1}$, so that the normalized coefficient at $i$ is one.
Both the submodule hypothesis and the desired membership are unchanged by this normalization.
If all the normalized coefficients belong to the image of $k$, choose preimages $b_a\in k$.
Then the normalized sum is the image under $j$ of $\sum_{a\in S}b_a a$.
Its membership in $`U`$ makes it a generator of $W$.
If some normalized coefficient $x_\ell$ is not in the image of $k$, use the assumed pair $(s,\alpha)$ for that coefficient.
The difference

$$
v=\alpha(u)-u=\sum_{a\in S}(s(x_a)-x_a)j(a)
$$

belongs to $`U`$.
Its coefficient at $i$ vanishes because $s(1)=1$.
Thus $v\in W$ by the induction hypothesis.
The second element

$$
w=u-\frac{x_\ell}{s(x_\ell)-x_\ell}v
$$

also belongs to $`U`$, and its coefficient at $\ell$ vanishes.
The denominator is nonzero by the choice of $s$.
Apply induction once more to obtain $w\in W$.
Recover $u$ from $`w`$ and the scalar multiple of $v$ and undo the initial normalization.
The finite-support description of span membership then gives the assertion for the original element.
The two erasures are separate applications of strong induction; no finite-dimensionality of $`U`$ is assumed here.

See [mem_span_image_of_galois_stable](../../Edition/P/AdditionalResults/L/LowerComparisonBaseChange.lean#L15-L54).

The next three lemmas make precise the span comparisons needed later.
In [P.M71183, 51–72, v179057, w821279, v037707](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71183.lean#L51-L72), the algebra generated over $F$ by the image of a multiplicative submonoid of $K$ lies in the linear span of that image.
Indeed the image is itself a submonoid, so the usual description of algebra generation as the span of the multiplicative closure gives this inclusion.
Next assume that every linearly independent family over $k$ remains linearly independent over $F$ after application of $j$.
For disjoint $k$-submodules $N,N'\subseteq K$, choose a basis of each.
The concatenated family is linearly independent over $k$, since a relation between the two parts would give a common element of the two disjoint submodules.
Its image is linearly independent over $F$ by the assumption.
Each $j(N)$ lies in the $F$-span of the image of its basis, since $j$ respects the action of the base field.
Consequently the two $F$-spans are disjoint:

```math
\operatorname{span}_F j(N)\ \cap\ \operatorname{span}_F j(N')=\{0\}.
```

For the reflection statement, suppose $j(a)\in\operatorname{span}_F j(N)$ but $a\notin N$.
Then the one-dimensional span of $a$ over $k$ is disjoint from $N$.
Applying the disjointness result forces $j(a)=0$.
Injectivity of $j$ implies $a=0$, contradicting $a\notin N$.
This proves reflection of span membership, not merely preservation of linear independence.

See [the algebra-span inclusion and the two reflection lemmas](../../Edition/P/AdditionalResults/L/LowerComparisonBaseChange.lean#L57-L78).

### Extending a valuation while keeping a coefficient algebra of units

The valuation extension in [P.M71183, 73–112, w789748](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71183.lean#L73-L112) uses the same linear-independence assumption.
Let $O_0$ be a valuation subring of $K$ containing $k$, let $v_0(\pi)<1$, and let $B$ be a $k$-subalgebra whose nonzero elements all have value one under $v_0$.
Define

$$
A_0=F[j(O_0)],\qquad B_0=F[j(B)]\subseteq A_0.
$$

The inclusion follows since $B\subseteq O_0$.
The source constructs a subring of $L$:

```math
A=\{x\in L:\exists q\in B_0,\ q\ne0,\ qx\in A_0\}.
```

It contains $A_0$ by taking $q=1$.
For $x,x'$ with witnesses $q,q'$, the product has witness $qq'$.
The sum has the same witness since $(qq')(x+x')=q'(qx)+q(q'x')$ belongs to $A_0$.
Negation preserves the witness; zero and one have witness one.
Thus the construction is a localization inside the field $L$, with all nonzero elements of $B_0$ invertible in $A$.

Define the $k$-submodule $`M=\{a\in K:v_0(a)<1\}`$.
It is closed under addition by the valuation inequality.
Multiplication by a base scalar preserves membership, since every base scalar is integral at $O_0$.
Its intersection with $B$ is zero by the unit-value hypothesis.
The disjointness-of-spans lemma therefore applies to $M$ and the underlying submodule of $B$.
The principal ideal generated by $j(\pi)$ in $A$ must be proper.
Otherwise there is an $x\in A$ with $j(\pi)x=1$.
Choose $q\ne0$ in $B_0$ with $qx\in A_0$.
Then

$$
q=j(\pi)(qx).
$$

The algebra-span inclusion puts $qx$ in the $F$-span of $j(O_0)$.
Since $\pi a\in M$ for every $a\in O_0$, multiplication by $j(\pi)$ puts the displayed right-hand side in $\operatorname{span}_F j(M)$.
On the other hand $q\in B_0\subseteq\operatorname{span}_F j(B)$.
Disjointness makes $q=0$, a contradiction.
Apply the valuation-ring existence theorem to the proper ideal of $A$.
It yields a valuation subring $O$ of $L$ containing $A$ with $j(\pi)$ a nonunit.
In valuation notation this means $v_O(j(\pi))<1$.
For every nonzero $q\in B_0$, both $q$ and $q^{-1}$ are in $A$ and hence integral at $O$.
Their values multiply to one, so $v_O(q)=1$.
In particular $O$ contains $j(O_0)$ and the image of $F$.
The result at this stage is a valuation subring; its discreteness will follow later from an adapted-basis condition rather than from the localization argument itself.

See [exists_valuation_extension_unit_on_adjoin](../../Edition/P/AdditionalResults/L/LowerComparisonBaseChange.lean#L79-L118).

### Automorphisms of an algebraically closed coefficient field

In [P.M71183, 114–138, ext1, v905798](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71183.lean#L114-L138), the coefficient-field automorphisms required for semilinear descent are supplied in characteristic zero.
First let $F$ be algebraically closed and choose a transcendence basis $t$ over a subfield $E$.
An automorphism of the polynomial ring over $E$ is transported via evaluation at $t$ to an automorphism of the algebra generated by $t$.
Algebraic independence gives the evaluation equivalence.
Because $F$ is algebraic over the corresponding rational-function field and algebraically closed, the automorphism extends to $F$ by the algebraic-closure equivalence theorem.
The extension agrees with the original polynomial automorphism under evaluation.

Now take $c\in F$ outside the image of the characteristic-zero base $k$.
If $c$ is algebraic over $k$, regard it as an element of the relative algebraic closure of $k$ in $F$.
The fixed-field theorem for the infinite Galois extension gives an automorphism of that closure which moves $c$.
Indeed, being fixed by every such automorphism would place $c$ in the base field.
Choose a transcendence basis of $F$ over the relative algebraic closure.
Use the coefficient-map automorphism of its polynomial ring and the preceding extension lemma.
The resulting automorphism fixes $k$ and still moves $c$.

If $c$ is transcendental over $k$, extend its singleton to a transcendence basis of $F/k$.
The polynomial substitution sending each variable to its negative is its own inverse.
Extend this automorphism by the first lemma.
Its value at $c$ is $-c$.
Equality with $c$ would imply $c=0$ in characteristic zero, contrary to transcendence.
In either case there is a $k$-automorphism of $F$ which moves the given coefficient.
This statement is used for individual coefficients; it does not require one automorphism moving all coefficients at once.

See [the extension and moving-automorphism lemmas](../../Edition/P/AdditionalResults/L/LowerComparisonBaseChange.lean#L120-L144).

### Ordinary sections under a compatible embedding

For the scalar-extension interface [P.M71183, 162–182, w825489, w874362, up](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71183.lean#L162-L182), a compatible embedding takes a transcendence basis to a transcendence basis when the generation and transcendence-degree hypotheses hold.
The two dual derivative frames must satisfy

$$
D'_i(j(a))=j(D_i(a)).
$$

The determinant comparison is entrywise:

$$
J_{D'}(j\circ u)=j(J_D(u)).
$$

This follows by applying the ring homomorphism to the determinant after identifying all its matrix entries.
The transport lemma also allows a ring homomorphism $\phi$ with the stated compatibility of constants, rather than just the particular $j$ of the scalar-extension setup.

Let $g\in R_D(m)$ and let $O$ be a discrete valuation subring over the target coefficient field.
The restriction alternative w433116, already used in the weighted-section argument, gives two cases.
If every $\phi(a)$ is in $O$, the image of the original transcendence basis is an integral tuple.
Its Jacobian with respect to the target frame is one by duality and commutation.
The image of $g$ is integral, so this tuple witnesses the ordinary condition.
Otherwise the comap of $O$ along $\phi$ is a discrete valuation subring of the source field.
It contains the original base since $\phi$ sends its constants into the target base.
Choose an integral tuple witnessing ordinary membership at that comap.
The valuation inequality is equivalent to a factorization

$$
g=bJ_D(u)^m,\qquad b\in\phi^{-1}(O).
$$

This formulation avoids division by a potentially zero determinant.
Apply $\phi$ to the factorization and use the determinant identity.
All entries of the image tuple and the coefficient $\phi(b)$ are integral at $O$.
Hence $\phi(g)\in R_{D'}(m)$.
The ordinary weight here is one throughout, not a conductor-dependent weight.

The auxiliary finite-generation result [P.M71183, 184–188, v704198](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71183.lean#L184-L188) calls the bounded-span theorem with the empty auxiliary tuple and height exponent zero.
The resulting nonzero denominator is raised to $m+1$ and then inverted.
As in the earlier filtration result, a finite-dimensional containing span gives finite generation of $R_D(m)$.
The empty tuple is the choice made in this invocation; it is not a new height estimate.

See [ChartCompatibility2, jacobianDet_map3, up and cubicResidual_fg](../../Edition/P/AdditionalResults/L/LowerComparisonBaseChange.lean#L168-L194).

### Lifting an adapted valuation and its étale chart

In [P.M71183, 190–208, lift](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71183.lean#L190-L208), take a valuation subring $O_0$ over $k$ with adapted transcendence basis $u$ and distinguished coordinate $i$.
Assume the uniformizer condition on $u_i$, and assume $j\circ u$ is a transcendence basis over $F$.
Let $B$ be the image under evaluation at $u$ of the $k$-algebra of polynomials supported on the coordinates other than $i$.
Every nonzero element of $B$ has value one by the adaptedness condition.
The extension lemma w789748 with $\pi=u_i$ supplies $O$ containing $j(O_0)$, with $v_O(j(u_i))<1$ and with every nonzero element of $F[j(B)]$ of value one.
Any polynomial over $F$ which does not involve coordinate $i$ evaluates in this last algebra.
A nonzero polynomial in those coordinates has nonzero evaluation because $j\circ u$ is algebraically independent.
The three components of the adaptedness predicate thus hold for $O$ and $j\circ u$.

The source also proves reflection of integrality.
Suppose $j(b)\in O$ but $b\notin O_0$.
Then $b^{-1}$ belongs to the maximal ideal of $O_0$.
The uniformizer condition gives $b^{-1}=u_i a$ with $a\in O_0$.
Consequently

$$
1=j(b)j(u_i)j(a)
$$

has value strictly less than one at $O$, since the first and third factors are integral and the middle one has value less than one.
This contradiction proves $b\in O_0$.
It is this reflection statement which later descends a quotient from the target valuation to the source valuation.

The chart transport [P.M71183, 209–224, v508129](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71183.lean#L209-L224) considers intermediate coefficient fields $E$ and $E'$ with $j(E)\subseteq E'$.
Assume $K=E(\theta)$ and that the polynomial $\chi$ over $E$ is a chart polynomial for $\theta$ at $O_0$.
The induced map $\iota:E\to E'$ commutes with the embeddings of the coefficient fields.
Evaluation of a mapped polynomial at $j(\theta)$ equals the image of evaluation at $\theta$.
Every value-one element at $O_0$ has value one after mapping to $O$, because both it and its inverse map into $O$.
Express any $a\in K$ as a rational function of $\theta$ over $E$.
Mapping the numerator and denominator gives $j(a)\in E'(j(\theta))$.
The target field generation hypothesis then implies $L=E'(j(\theta))$.
The polynomial $\operatorname{map}(\iota,\chi)$ is monic, vanishes at $j(\theta)$, and has integral coefficients.
Its derivative is the mapped derivative, whose value at $j(\theta)$ is one by the preceding unit comparison.
Thus the chart conditions are preserved.
There is no assertion that the mapped polynomial is a minimal polynomial.

The determinant bound [P.M71183, 225–237, w374330](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71183.lean#L225-L237) uses the chart to show integrality of the dual derivations.
Restrict a derivative to the integer base as in w744206.
Its values on the original base constants and the transcendence basis are integral: the constants give zero and the basis gives Kronecker delta values.
The adapted localization lemma extends this integrality to the intersection of the valuation ring with the rational-function field of the adapted basis.
Use the given chart and its unit derivative to extend preservation of integrality to the algebraic extension, by the étale-derivation input.
For every integral tuple $y$, each entry of its Jacobian matrix is therefore integral.
The determinant expansion is a signed sum of products of these entries.
Every product is integral, so

$$
v_O(J_D(y))\le1.
$$

The conclusion is an upper bound; equality is neither required nor established for a general integral tuple.

See [lift, etaleChart_map and valuation_jacobianDet_le_one](../../Edition/P/AdditionalResults/L/LowerComparisonBaseChange.lean#L196-L243).

### Descent of an ordinary section along the embedding

The proof [P.M71183, 239–270, v105279](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71183.lean#L239-L270) starts from $j(a)\in R_{D'}(m)$.
The base-change theorem w357598 supplies relative algebraic closedness of $F$ in $L$ and preservation of linear independence from $k$ to $F$.
Both conclusions use the hypotheses of the scalar-extension setup, in particular relative algebraic closedness of $k$ in $K$.
For an arbitrary discrete valuation subring $O_0$ over $k$, apply the coordinate-bound dichotomy to the source frame.

In the first case the dichotomy supplies integral tuples of arbitrarily large Jacobian value.
If $m>0$, choose a value at least $\max(1,v_0(a))$ and realize it as a field-element value.
The corresponding integral tuple has Jacobian value at least this large.
Taking the positive $m$-th power can only increase a value which is at least one.
This gives the required ordinary inequality.
The case $m=0$ must be treated separately.
At degree zero, the element one is an ordinary section.
Multiplication by $j(a)$ preserves $R_{D'}(0)$ by the filtration product property.
Since that submodule is finitely generated and contains one, the finite-module integrality argument shows that $j(a)$ is algebraic over $F$.
Relative algebraic closedness puts $j(a)$ in the image of $F$.
Apply span reflection with the span of one over $k$: it follows that $a$ belongs to the image of $k$.
The original valuation contains the base field, so $a$ is integral.
This gives the ordinary condition at exponent zero, without attempting to enlarge a zeroth power.

In the adapted-basis case, let $u$ be the adapted tuple.
Choose the target valuation $O$ by the lifting result.
Its adaptedness implies discreteness and containment of the target base by the valuation input w102785.
The ordinary section $j(a)$ gives an integral tuple $y$ at $O$ with

$$
v_O(j(a))\le v_O(J_{D'}(y))^m.
$$

Choose a frame $D_2$ dual to $j\circ u$.
Use the monogenicity and local-separation theorem at $O_0$ to obtain $\theta$ and its chart polynomial over $k(u)$.
Transport the chart to $O$ over $F(j(u))$ by the previous lemma.
The determinant bound for this transported chart gives $v_O(J_{D_2}(y))\le1$.
The frame determinant identity and compatibility of derivatives yield

$$
J_{D'}(y)=J_{D'}(j\circ u)J_{D_2}(y)
          =j(J_D(u))J_{D_2}(y).
$$

The determinant $J_D(u)$ is nonzero because $u$ is a transcendence basis.
Its $m$-th power is therefore nonzero also when $m=0$.
Substitution into the ordinary inequality shows

$$
j\left(\frac{a}{J_D(u)^m}\right)\in O.
$$

Reflection of integrality in the lifting lemma puts $a/J_D(u)^m$ in $O_0$.
The adapted tuple $u$ is itself integral at $O_0$.
It thus witnesses $B_D(O_0,m,a,1)$.
As $O_0$ was arbitrary, the conclusion is $a\in R_D(m)$.
This is a pointwise descent result for elements in the image of $K$; it does not yet express all target sections as linear combinations of such elements.

See [dropUnit](../../Edition/P/AdditionalResults/L/LowerComparisonBaseChange.lean#L245-L276).

### Spanning the target space when the coefficient field is algebraically closed

For [P.M71183, 271–316, v417229](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71183.lean#L271-L316), suppose $F$ is algebraically closed.
Write $R'=R_{D'}(m)$ and $A=F[j(K)]$ for the algebra, not the field, generated by the source image.
For every $k$-automorphism $s$ of $F$, the base-change extension theorem produces a ring automorphism $\alpha_s$ of $L$ which fixes $j(K)$ and acts as $s$ on the image of $F$.
The source proves that each $\alpha_s$ commutes with the target derivations.
On $j(K)$ this follows from compatibility with the source derivations.
On $F$ it follows since the target derivations vanish on their base.
Field generation extends the identity through addition, multiplication and inversion, using the Leibniz and inverse formulas.
The ordinary transport lemma gives $\alpha_s(R')\subseteq R'$.
The same argument applies to $s^{-1}$.
The two composites of the extensions of $s$ and $s^{-1}$ fix both generating fields, hence are the identity on $L$.
In addition $\alpha_s$ maps $A$ into $A$ by algebra generation.

For any stable $F$-submodule $`U`$, the earlier semilinear descent result now applies to an element of $U\cap A$.
The coefficient-moving automorphism exists by the characteristic-zero algebraically closed field argument.
The extension satisfies the required semilinear rule because it fixes $j(K)$ and acts as $s$ on $F$.
The algebra-span lemma, with the whole source field viewed as a multiplicative submonoid, gives $A\subseteq\operatorname{span}_F j(K)$.
Thus

```math
U\cap A\subseteq\operatorname{span}_F j(\{a:j(a)\in U\}).
```

The restriction to $A$ matters: field generation alone does not say that every element of $L$ is already a linear combination of images of $K$.

To remove this restriction for $R'$, first prove a common-denominator statement for any finite subset of $L$.
Because $L$ is generated as a field by $A$, each element is a quotient of two elements of $A$.
Induct on the finite set.
Start with the nonzero denominator one.
For an additional quotient with zero denominator the quotient is zero, so the existing denominator suffices under the source convention.
For a nonzero denominator multiply the existing common denominator by it.
The new product is nonzero and clears both the new element and all the previous ones.
Hence every finite subset has a common nonzero $r\in A$ carrying the entire subset into $A$.

The submodule $R'$ is finitely generated by the bounded-span result.
Apply the common-denominator statement to a finite generating set.
Linearity then gives $rR'\subseteq A$.
Define the $F$-submodule

```math
Q=A/R'=\{x\in L:\forall w\in R',\ xw\in A\},
```

where the notation is the submodule quotient used in the source, not a quotient vector space.
It contains the nonzero $r\in A$.
It is stable under the automorphisms: for $x\in Q$ and $w\in R'$,

$$
\alpha_s(x)w=\alpha_s\bigl(x\alpha_{s^{-1}}(w)\bigr).
$$

The inner product lies in $A$ since $\alpha_{s^{-1}}(w)\in R'$, and the outer automorphism preserves $A$.
Apply the stable-submodule conclusion to $r\in Q\cap A$.
If every generator $j(a)$ of the resulting span were zero, $r$ would be zero.
Thus there exists $a$ such that $j(a)\ne0$ and $j(a)\in Q$.
For each $g\in R'$ we have $j(a)g\in A$.
Since $j(a)^{-1}=j(a^{-1})\in A$, it follows that $g\in A$.
We have proved $R'\subseteq A$, rather than assumed it.
A second application of the stable-submodule conclusion, now with $U=R'$, gives

```math
R'\subseteq\operatorname{span}_F j(\{a:j(a)\in R'\}).
```

This proves the span inclusion v417229 over an algebraically closed coefficient field.
The next argument, v044035, applies pointwise descent v105279 to the composite embedding.

See [mem_span_image_of_stable](../../Edition/P/AdditionalResults/L/LowerComparisonBaseChange.lean#L277-L322).

### Removing algebraic closedness of the coefficient field

The final comparison [P.M71183, 318–337, v044035](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71183.lean#L318-L337) proves equality for the original coefficient field $F$.
The inclusion of $`\operatorname{span}_F j(R_D(m))`$ into $`R_{D'}(m)`$ follows from ordinary transport and submodule closure.
For the reverse inclusion, extend the coefficient field to an algebraic closure $\overline F$ and use the given base-change construction to obtain an embedding $j':L\to L'$.
The new field is generated by $\overline F$ and $j'(L)$, with the corresponding transcendence-degree equality.
The composite $j'\circ j$ also satisfies the generation and transcendence-degree requirements, by field generation and transitivity of the equalities.
Transport a finite set of generators to establish finite generation over the enlarged coefficient field.
Transport the transcendence basis by the chart-compatibility hypothesis and choose its dual frame $D''$.
The derivative commutation relation follows again from chart compatibility.

If $g\in R_{D'}(m)$, ordinary transport gives $j'(g)\in R_{D''}(m)$.
The algebraically closed case for the composite embedding expresses $j'(g)$ in the $\overline F$-span of the images $j'j(a)$ of those source elements whose composite images are ordinary sections.
By pointwise descent for this composite embedding, each such $a$ belongs to $R_D(m)$.
Hence

$$
j'(g)\in\operatorname{span}_{\overline F}j'\bigl(\operatorname{span}_F j(R_D(m))\bigr).
$$

The original base-change theorem also gives relative algebraic closedness for $F\subseteq L$.
Its linear-independence conclusion for the second extension therefore permits reflection of span membership along $j'$.
Applying v037707 to the displayed inclusion yields $g\in\operatorname{span}_F j(R_D(m))$.
Combining both inclusions proves

$$
R_{D'}(m)=\operatorname{span}_F j(R_D(m)).
$$

The algebraic closure has served only to establish the reverse inclusion.
The final equality is over $F$, with the original embedding and the original degree.

See [reduction_main](../../Edition/P/AdditionalResults/L/LowerComparisonBaseChange.lean#L324-L343).

### The rational-extension compatibility inputs

The ordinary base-change assembly uses two compatibility lemmas proved in the rational-extension development.
They are [P.M95360, 64–79, v387518 and v042171](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M95360.lean#L64-L79).
The derivative comparison starts with a transcendence basis $z$ of $K/k$ and dual frames $D,D'$ on $z$ and its image under $j$.
Restrict the target derivations to the base $k$.
The two maps $D'_i\circ j$ and $j\circ D_i$ then satisfy the same derivation rule relative to $j$.
They agree on the base constants and on every coordinate of $z$ by duality.
The extension-uniqueness lemma v113546 in characteristic zero identifies their values on the algebraic extension of the rational-function field.
Thus for every $x\in K$,

$$
D'_i(j(x))=j(D_i(x)).
$$

The conclusion concerns the dual frames, not arbitrary derivations.

For the basis comparison assume $L=F(j(K))$ and $\operatorname{trdeg}_F L=\operatorname{trdeg}_k K$.
The embedding maps $k(z)$ into $F(j(z))$.
Every element of $j(K)$ is algebraic over the latter field, by transport of algebraicity from $K/k(z)$.
The relative algebraic closure of $F(j(z))$ in $L$ is a subfield containing $F$ and $j(K)$.
Field generation therefore implies that $L$ is algebraic over $F(j(z))$.
Since the finite index set of $z$ has cardinality equal to the transcendence degree of $L/F$, the finite-tuple transcendence-basis criterion shows that $j\circ z$ is a transcendence basis.
This establishes the basis part of chart compatibility with precisely the field-generation and transcendence-degree hypotheses used above.

In [P.M27438, 6–10, w790521](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27438.lean#L6-L10), the source constructs the compatibility hypothesis w825489 from these two results and applies v044035.
The remaining inputs are the frame theorem, adapted discrete valuation theorem, coordinate-bound dichotomy, étale derivation theorem, monogenicity theorem, base-change theorem and bounded-span theorem.
The result is the ordinary scalar-extension statement w992987.
No height or conductor comparison is substituted for the ordinary equality.
See [composeLeft and vertexProduct](../../Edition/P/AdditionalResults/P/PureTranscendentalGeneralTypeDescent.lean#L69-L84)
and [derivation_space_base_change_of_valuation_bounds](../../Edition/P/AdditionalResults/L/LowerComparisonAssembly.lean#L12-L16).

### Prime-denominator valuation rings

The same rational-extension development supplies a separate descent of general type.
Its first input [P.M95360, 8–18, w630540](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M95360.lean#L8-L18) recognizes a discrete valuation ring by a uniformizer.
Suppose a nonzero nonunit $\pi$ in a valuation ring has the property that every nonzero element has value $v(\pi)^n$ for some natural number $n$.
Equality of values makes the element associated to $\pi^n$.
In particular every nonzero nonunit is divisible by $\pi$, since exponent zero would make it a unit.
If $\pi=bc$ with both factors nonunits, both are nonzero and divisible by $\pi$.
It follows that $\pi^2$ divides $\pi$.
Cancellation of the nonzero $\pi$ would make $\pi$ a divisor of one, a contradiction.
Thus $\pi$ is irreducible.
The criterion expressing every nonzero element as a unit times a power of this irreducible gives the discrete valuation ring instance.

For [P.M95360, 22–48, v040221 and v162668](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M95360.lean#L22-L48), let $B$ be a unique factorization domain embedded by $f$ into a field $L$, with every element of $L$ expressible as a quotient of two images.
The fraction-field criterion gives a reduced fraction $f(a)/f(b)$ with $b\ne0$ and relatively prime $a,b$.
For a prime element $\pi\in B$, the prime-valuation construction w609828 gives a valuation subring $O$ containing $f(B)$.
It makes $v(f(\pi))<1$ and $v(f(c))=1$ whenever $\pi$ does not divide $c$.
If $f(a)/f(b)\in O$ and $\pi$ divides the nonzero denominator $b$, write $b=\pi b_1$.
If $\pi$ did not divide $a$, then

```math
1=v(f(a))=v(f(a)/f(b))\,v(f(\pi))\,v(f(b_1))<1.
```

Consequently $\pi$ divides $a$ as well.
A reduced fraction for an element of $O$ cannot have a denominator divisible by $\pi$.
For a nonzero reduced fraction, extract the full prime power $\pi^n$ from its numerator using unique factorization.
The remaining numerator and the denominator have value one.
The fraction thus has value $v(f(\pi))^n$.
Apply w630540 with uniformizer $f(\pi)$ to obtain discreteness of $O$.

The same description proves derivation preservation.
Assume a derivation $\delta$ takes the image of every element of $B$ into $O$.
For an element of $O$, choose its reduced fraction with denominator not divisible by $\pi$.
The image of that denominator is a unit of $O$.
By the quotient formula, the derivative of the fraction is integral, since the numerator, denominator and their derivatives are integral.
This proves preservation of the entire valuation ring under the stated hypothesis on the embedded domain.

See [the uniformizer and reduced-fraction lemmas](../../Edition/P/AdditionalResults/P/PureTranscendentalGeneralTypeDescent.lean#L13-L53).

### Polynomial evaluation after a purely transcendental extension

In [P.M95360, 50–62, v072991, ev, w164983](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M95360.lean#L50-L62), finite generation of a field extension is used to choose a finite transcendence basis from a finite generating set.
Fix a family $s$ in $F$ and consider the homomorphism

$$
\operatorname{ev}:K[X_s]\longrightarrow L
$$

which maps coefficients by $j$ and evaluates the variables at the images of the coordinates of $s$.
For a polynomial over $k$ mapped to $K[X_s]$, evaluation agrees with first evaluating in $F$ and then mapping to $L$.
The source establishes the agreement by polynomial induction on constants, addition and multiplication by a variable.
This identity is used below even before injectivity of evaluation has been proved.

The fraction representation [P.M95360, 84–99, w220534 and w348245](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M95360.lean#L84-L99) assumes $F=k(s)$.
Let $A$ be a commutative ring with maps $\kappa:k\to A$ and $\varphi:A\to K$ whose composite is the base embedding.
Every element of $F$ is a fraction of evaluations of polynomials over $k$.
Map those polynomials to $A[X_s]$ and then to $K[X_s]$.
The evaluation identity just established gives the original element of $F$ inside $L$.
If the polynomial chosen for the denominator is zero, its quotient is zero under the source convention.
Replace it by the representation $0/1$ to make the polynomial denominator nonzero.
At this point the assertion is about a nonzero polynomial denominator; injectivity of evaluation is established separately.

Suppose additionally that all elements of $K$ are fractions of images under $\varphi$.
The field closure of the range of the polynomial evaluation map from $A[X_s]$ contains the image of $F$ by the preceding representation.
It contains $j(K)$ by the fraction representation for $K$, using constant polynomials.
The field-generation hypothesis on $L$ makes this field closure all of $L$.
The range of the evaluation map is already a subring, so elements of its field closure are fractions of elements of the range.
Unpacking these two elements gives the desired expression of every element of $L$ as a quotient of evaluations of polynomials over $A$.

Now impose the unique-factorization and injectivity hypotheses of [P.M95360, 101–111, v537254](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M95360.lean#L101-L111).
Let $\pi$ be a prime of $A[X_s]$ which divides no image of a nonzero polynomial from $k[X_s]$.
The map from $A[X_s]$ to $L$ is injective by injectivity of the coefficient map and of evaluation on $K[X_s]$.
Use v162668 and the fraction representation to construct the corresponding discrete valuation subring $O$ of $L$.
It contains the images of $A$ by considering constant polynomials with denominator one.
It contains $F$ because each coefficient-field fraction has a denominator from $k[X_s]$ not divisible by $\pi$.
If a derivation over $F$ is integral on the image of $A$, it is integral on the entire polynomial image.
Indeed its value on a constant is integral by hypothesis, its value on a variable is zero because the variable evaluates into $F$, and addition and multiplication by a variable preserve the conclusion.
The derivation-preservation result of v162668 then gives preservation of $O$.

For [P.M95360, 113–124, inj](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M95360.lean#L113-L124), assume that $s$ is a finite family algebraically independent over $k$,
that it generates $F$ as a field over $k$, and that

$$
\operatorname{trdeg}_F L=\operatorname{trdeg}_k K<\aleph_0.
$$

Give $L$ the $K$-algebra structure coming from $j$.
The fraction representation with the identity coefficient map shows that $L$ is algebraic over the field generated by the images of $s$ over $K$.
The two transcendence-degree tower identities are

$$
\operatorname{trdeg}_k L
=\operatorname{trdeg}_k K+\operatorname{trdeg}_K L
=\operatorname{trdeg}_k F+\operatorname{trdeg}_F L.
$$

The common finite summand can be cancelled.
Since $s$ is a transcendence basis of $F/k$, the resulting cardinal equality gives the appropriate transcendence degree for the image tuple over $K$.
The finite-basis criterion therefore proves its algebraic independence over $K$.
The evaluation homomorphism on $K[X_s]$ is injective.
This explains why finite transcendence degree and the equality of transcendence degrees are needed in this argument.

See [the evaluation and fraction representation](../../Edition/P/AdditionalResults/P/PureTranscendentalGeneralTypeDescent.lean#L55-L67)
and [the prime valuation and injectivity construction](../../Edition/P/AdditionalResults/P/PureTranscendentalGeneralTypeDescent.lean#L89-L129).

### Clearing a denominator by a polynomial over the base

The denominator-clearing lemma [P.M95360, 126–144, clear](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M95360.lean#L126-L144) concerns a nonzero $g\in L$.
Its hypothesis is integrality at every discrete valuation ring containing $F$ and $j(K)$ for which the given derivation-preservation condition holds.
Use injective polynomial evaluation and the fraction representation to write

$$
g=\frac{\operatorname{ev}(a)}{\operatorname{ev}(b)},
\qquad b\ne0,\qquad \gcd(a,b)=1
$$

in the sense of relative primality in the unique factorization domain $K[X_s]$.
The source proves by unique-factorization induction that every divisor $d$ of $b$ divides the image of a nonzero polynomial over $k$.
The zero case is excluded by $b\ne0$.
A unit divisor divides the image of the constant polynomial one.
For the induction step write the divisor as a prime times a smaller factor.
The smaller factor divides $b$, so the induction hypothesis gives a suitable nonzero base polynomial for it.
Suppose the prime factor divides no image of a nonzero base polynomial.
The preceding prime-valuation lemma then constructs a discrete valuation ring over $F$ which contains $j(K)$ and satisfies the derivation condition.
The assumption on $g$ makes its reduced fraction integral there.
Since the prime divides $b$, it must divide $a$ by the prime-denominator argument.
This contradicts relative primality.
Thus the prime divides a mapped nonzero base polynomial as well.
Multiplying the two base polynomials establishes the induction step, including repeated prime factors.
Their product remains nonzero since the polynomial ring over $k$ is a domain.

Take $d=b$ in this result.
There is a nonzero polynomial $c$ over $k$ whose image equals $bq$ for some polynomial $q$ over $K$.
Set $P=qa$.
The polynomial $q$ is nonzero because the image of $c$ is nonzero.
The numerator $a$ is nonzero because $g\ne0$.
Hence $P\ne0$.
Evaluating the factorization and using the base evaluation identity yields

$$
\operatorname{ev}(P)=c(s)g.
$$

The scalar $c(s)$ lies in $F$.
The argument does not clear the denominator by an arbitrary scalar of $L$: it produces a polynomial numerator over the source field and a scalar in the coefficient field.

See [clear](../../Edition/P/AdditionalResults/P/PureTranscendentalGeneralTypeDescent.lean#L131-L149).

### Coefficientwise descent at an extended discrete valuation

For [P.M95360, 146–172, w290733](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M95360.lean#L146-L172), fix a discrete valuation ring $O_0$ of $K$ over $k$ and a uniformizer $\pi$.
Use $A=O_0$ in the prime-valuation construction.
Its fraction field is $K$ and its embedding in $K$ is injective.
The constant polynomial with coefficient $\pi$ is prime in $O_0[X_s]$.
It cannot divide the image of a nonzero polynomial over $k$: choose one nonzero coefficient of that polynomial.
The coefficient is a unit of $O_0$ because the base field is contained in $O_0$.
Divisibility by the constant polynomial would force $\pi$ to divide this unit.
The previous lemma thus constructs a discrete valuation ring $`U`$ of $L$ over $F$ containing $j(O_0)$.
It also proves preservation of $`U`$ by a derivation over $F$ whenever the derivation is integral on $j(O_0)$.

The additional assertion is that if $\operatorname{ev}(P)$ is integral at $`U`$, every coefficient of $P$ is integral at $O_0$.
Suppose a coefficient is not integral.
Choose an index $\beta$ in the finite support with maximal value at $O_0$.
Then $v_0(P_\beta)>1$ and $P_\beta\ne0$.
Set $b=P_\beta^{-1}$, a nonzero nonunit in $O_0$.
Every coefficient of $bP$ belongs to $O_0$ by the maximal choice of $\beta$.
Thus $bP$ is the image of a polynomial $Q$ over $O_0$ and $Q_\beta=1$.
We can express $\operatorname{ev}(P)$ as the evaluation of $Q$ divided by the evaluation of the constant polynomial $b$.
The uniformizer divides $b$ because $b$ is a nonunit.
Integrality at $`U`$ and the prime-denominator property imply that the constant prime polynomial with coefficient $\pi$ divides $Q$.
In particular $\pi$ divides $Q_\beta=1$.
This is impossible.
Hence all coefficients of $P$ belong to $O_0$.
The source needs this direction of coefficientwise comparison; it does not identify the value groups of the two valuation rings.

See [exists_dvr_extension_preserving_derivations](../../Edition/P/AdditionalResults/P/PureTranscendentalGeneralTypeDescent.lean#L151-L177).

### Descent of general type through the rational extension

The final rational-extension result is [P.M95360, 175–225, w420115](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M95360.lean#L175-L225).
Here the extension $F/k$ is purely transcendental, $L$ is generated by $F$ and $j(K)$, and the transcendence degrees of $L/F$ and $K/k$ agree.
The source field is finitely generated over the characteristic-zero base.
Choose a finite transcendence basis $z$ using v072991.
The injectivity lemma applies to evaluation in the transcendental coefficient-field variables.
For each transcendence basis $u$ of $K/k$, use the basis comparison to obtain its image basis over $F$.
The frame theorem supplies dual derivations on both bases, and the derivative comparison makes them compatible with $j$.
In particular fix the resulting frames $D,D'$ on $z,j\circ z$.

Assume general type of $L/F$.
The general-type height theorem w641148 gives a positive degree $m$ and a nonzero $g\in L$ satisfying the target height condition.
Write $H_{jz}(U)=\max(1,\max_i v_U(j(z_i)))$.
For each discrete valuation ring $`U`$ over $F$, the condition gives an integral tuple $`w`$ with

$$
H_{jz}(U)v_U(g)\le v_U(J_{D'}(w))^m.
$$

To apply the denominator-clearing lemma, first consider a valuation $`U`$ containing all of $j(K)$ and satisfying its derivation-preservation hypothesis.
For every source element $x$,

$$
D'_i(j(x))=j(D_i(x))\in U.
$$

The preservation hypothesis therefore gives $`D'_i(U)\subseteq U`$.
The determinant of the integral tuple $`w`$ is integral by the permutation expansion.
Since $`H_{jz}(U)\ge1`$, the height inequality implies $g\in U$.
This verifies the integrality hypothesis of clear for every valuation in its quantified class.

Use clear to obtain a scalar $a\in F$ and a nonzero polynomial $P$ over $K$ satisfying $\operatorname{ev}(P)=ag$.
Choose a coefficient $p=P_\alpha\ne0$ of this polynomial.
The source will prove the original height condition for $p$ with the same positive degree $m$.
Fix an arbitrary discrete valuation subring $O_0$ of $K$ over $k$.
The coordinate-bound dichotomy gives the two cases used in the earlier ordinary descent, now with the height factor retained.

In the unbounded-Jacobian case choose a field-element value equal to

$$
\max(1,H_z(O_0)v_0(p)).
$$

The dichotomy gives an integral tuple $u$ whose Jacobian value is at least this quantity.
Because $m>0$, raising the Jacobian value to the $m$-th power preserves the lower bound.
Thus $H_z(O_0)v_0(p)\le v_0(J_D(u))^m$.

In the adapted-basis case let $u$ be the adapted tuple at $O_0$.
Use w290733 to extend $O_0$ to a discrete valuation ring $`U`$ over $F$, with coefficientwise reflection of integrality and the derivation-preservation property.
Choose dual frames $E,E'$ on $u,j\circ u$ with the compatibility identity.
The adapted-basis derivation theorem w107538, applied after restriction to integer scalars, shows that $E_i$ preserves $O_0$.
The input integrality on the base and the basis is supplied by the zero derivative of constants and the delta identities.
Therefore

$$
E'_i(j(x))=j(E_i(x))\in U\qquad(x\in O_0).
$$

The preservation property of the extended valuation makes every $`E'_i`$ preserve $`U`$.
For the integral tuple $`w`$ given by the target height condition, this implies $`v_U(J_{E'}(w))\le1`$.
The frame identity gives

$$
J_{D'}(w)=J_{D'}(j\circ u)J_{E'}(w)
          =j(J_D(u))J_{E'}(w).
$$

Consequently

$$
H_{jz}(U)v_U(g)\le v_U(j(J_D(u)))^m.
$$

The determinant $J_D(u)$ is nonzero because $u$ is a transcendence basis.

Now let $x\in K$ satisfy $v_U(j(x))\le H_{jz}(U)$.
Consider the polynomial

$$
Q=\frac{x}{J_D(u)^m}P
$$

over $K$ in the transcendental coefficient-field variables.
Its evaluation is $`j(x/J_D(u)^m)\,ag`$.
Since $a$ lies in the base field $F$ of the extended valuation, its image is integral.
The last displayed height inequality implies that the evaluation of $Q$ has value at most one at $`U`$.
By coefficientwise descent, every coefficient of $Q$ is in $O_0$.
In particular the coefficient at $\alpha$ satisfies

$$
\frac{xp}{J_D(u)^m}\in O_0.
$$

Equivalently $v_0(x)v_0(p)\le v_0(J_D(u))^m$.
This argument applies to $x=1$ and separately to every original basis coordinate $x=z_i$, since each of their image values is at most $H_{jz}(U)$.
Taking their maximum gives

$$
H_z(O_0)v_0(p)\le v_0(J_D(u))^m.
$$

The adapted tuple is integral at $O_0$ by the adapted discrete valuation theorem.
Hence it witnesses the required height condition at this arbitrary valuation as well.

In both cases the fixed nonzero coefficient $p$ supplies the height condition at degree $m>0$.
Only the integral tuple witnessing the valuation inequality varies with $O_0$.
The reverse implication of the general-type height theorem w641148 proves general type of $K/k$.
Thus the rational-extension descent is obtained without assuming relative algebraic closedness beyond the hypotheses actually used in this separate argument.
The general-type descent and ordinary scalar-extension equality have different conclusions; the shared compatibility lemmas are the reason they meet in this part of the assembly.

See [general_type_pure_transcendental_descent](../../Edition/P/AdditionalResults/P/PureTranscendentalGeneralTypeDescent.lean#L180-L230).
The latter theorem is invoked in [P.M30292, 80, w924059](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L80).
The ordinary filtration and scalar-extension results, by contrast, occur together in [P.M40064, 45–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40064.lean#L45-L46).
These results give finite generation and multiplication of ordinary sections
and identify the ordinary section space after scalar extension.
For a change of derivative frame from $D$ to $D'$, one fixed $c\in K^\times$
works in every degree $m$, with $g\in R_D(m)$ if and only if $c^m g\in R_{D'}(m)$.
The weighted conductor statement used elsewhere is still a separate input.

## Galois descent of regular sections and the automorphism bound

The final automorphism estimate is a different application of the controlled-ratio theorem from ordinary ratio generation.
Its source is w878625, implemented by v833724 in [P.M01727 16–77](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M01727.lean#L16-L77).
We retain the hypotheses of w208750 in [P.M45545 12–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45545.lean#L12-L19).
Here $k$ is algebraically closed of characteristic zero, $N/k$ is a finitely generated general-type field extension, and $z:\operatorname{Fin}n\to N$ is a transcendence basis with dual derivations $D$.
The matrix of these derivations on $z$ is the identity.
The eventual dimension estimate on regular elements is

```math
\dim_k\operatorname{span}_k\{g:\mathrm{GT}.v703907(D,j,g)\}\le vj^n .
```

It holds eventually in $j$, not necessarily at every degree.
The conclusion is finiteness of $\operatorname{Aut}_k(N)$ and

```math
|\operatorname{Aut}_k(N)|\le 2^{n\,2^{n+13}}v .
```

We first trace the descended section theorem w220016 and then the fixed-field and counting construction.
The finiteness theorem for general-type embeddings and the controlled-ratio theorem are already proved inputs to the final assembly.

### Regular sections in a Galois subfield

In [P.M33133 16–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M33133.lean#L16-L28), use a tower $k\subset K\subset N$ with $N/K$ Galois.
For this auxiliary theorem $k$ has characteristic zero and need not be algebraically closed.
There is a frame $D$ on $N$ dual to the image of a transcendence basis $z$ in $K$.
Write $\iota:K\to N$ for the embedding and $R_D(m)$ for w392597, the ordinary regular section submodule.
The descended section space w987681 in $K$ is

```math
S_D(m)=\operatorname{span}_k\{g\in K:\iota(g)\in R_D(m)\}.
```

The height witness w915273 is an existential assertion involving a possibly different basis and its frame.
It asks for a nonzero $g\in K$ satisfying all the local determinant bounds with the reciprocal height of that basis.
It is not defined using the fixed original basis $z$.
One purpose of the descent theorem is to compare this existential assertion with the regular section space of the fixed frame.

Recall the local membership test for $R_D(m)$:
at every relative DVR $O$ over $k$ there is a tuple $u$ integral at $O$ with

$$
v_O(g)\le v_O(J_D(u))^m,\qquad J_D(u)=\det(D_i u_j)_{i,j}.
$$

This is the source's w602523, with scalar factor one.
The section space is a submodule, not a collection of tuples.
The set of $g\in K$ for which $\iota(g)\in R_D(m)$ is the underlying set of the comap of that submodule under the $k$-linear embedding.
Taking its span does not enlarge it.
This proves w180072 in [P.M48679 11–12](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M48679.lean#L11-L12):

$$
g\in S_D(m)\quad\Longleftrightarrow\quad\iota(g)\in R_D(m).
$$

The reverse implication puts the trace in the descended space. The forward implication embeds that space in the argument for finite generation.

Let $s:N\to N$ be a $K$-algebra automorphism.
For a relative DVR $O$ of $N$ over $k$, take its comap under $s$.
The map $s$ restricts to a ring isomorphism from that comap to $O$.
The inverse sends $a\in O$ to $s^{-1}(a)$, which lies in the comap by construction.
Thus the comap is again a DVR.
For each $c\in k$, its image in $N$ is fixed by $s$ because $s$ is a $K$-algebra automorphism.
It therefore belongs to the comap, since it belongs to $O$.
These are the two parts of the relative DVR condition w927134.
This establishes w726233, P.M48679 13–20.
No equality of the two valuation value groups is needed.

Next the source proves that the derivations commute with $s$.
For each index $i$ define

$$
E_i(a)=s^{-1}(D_i(s(a))).
$$

Both automorphisms are linear over $k$ after restriction of scalars.
The composite is therefore $k$-linear.
The Leibniz rule for $D_i$ and multiplicativity of both automorphisms give

$$
E_i(ab)=aE_i(b)+bE_i(a).
$$

Hence $E_i$ is a $k$-derivation.
For each original basis element $\iota(z_j)$, the inner application of $s$ fixes it.
Its derivative under $D_i$ is $\delta_{ij}$.
The inverse automorphism fixes zero and one, so $E_i(\iota(z_j))=\delta_{ij}$.
Consequently $E$ is a frame dual to exactly the original transcendence basis.
The uniqueness clause of the frame theorem implies $E=D$.
Apply $s$ to this equality at $a$ to obtain

$$
D_i(s(a))=s(D_i(a)).
$$

This is w067924, [P.M48679 23–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M48679.lean#L23-L30).
Applying the entrywise identity to the derivative matrix and using preservation of determinants by a ring homomorphism gives w187179:

$$
J_D(s\circ u)=s(J_D(u)).
$$

For $g\in R_D(m)$, evaluate its membership at the comap valuation ring.
There is a tuple $u$ integral at that ring satisfying the local inequality.
Use the valuation-divisibility equivalence to write $g=aJ_D(u)^m$, with $a$ in the comap.
This formulation is valid even when the determinant vanishes; no division by it is made.
Then $s(a)$ is integral at $O$, as are the coordinates of $s\circ u$.
Applying $s$ gives

$$
s(g)=s(a)J_D(s\circ u)^m .
$$

The valuation of $s(a)$ is at most one.
Thus the tuple $s\circ u$ witnesses the required local bound for $s(g)$ at $O$.
Since $O$ was arbitrary, $s(g)\in R_D(m)$.
This proves v308409, P.M48679 33–39.
It uses commutation of the derivations, not an assumption that $s$ fixes each valuation ring.
The argument precedes the Galois and finite-dimensional hypotheses in the module.

### Comparing two frames by a scalar in the subfield

Now impose the Galois and finite-dimensional hypotheses of w333150 in [P.M48679 41–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M48679.lean#L41-L53).
Let $z'$ be a second transcendence basis coming from $K$, with frame $D'$ on $N$.
The finite index types of $z,z'$ have equal cardinality, since both are transcendence bases over $k$.
Choose an equivalence $e$ from the first type to the second and reindex the second frame and coordinates.
The determinant is unchanged by simultaneous permutation of both rows and columns.
This gives the reindexing equivalence for the local section bound, using the equivalence or its inverse on the integral witness tuple.
The frame comparison theorem applied to $D$ and $D'\circ e$ gives a nonzero determinant

$$
C=J_{D'\circ e}(\iota\circ z)
$$

and the identity $J_{D'\circ e}(u)=C J_D(u)$ for all $u$.
The scalar initially lies in $N$, not necessarily in $K$.
For every $K$-automorphism $s$ of $N$, apply the commutation and determinant identities just proved to the second frame.
Each coordinate $\iota(z_i)$ is fixed by $s$.
Consequently $s(C)=C$.
The fixed-field characterization of a Galois extension implies $C=\iota(c)$ for an element $c\in K$.
Injectivity of the embedding and $C\ne0$ give $c\ne0$.
This is the descent of the frame-change scalar.

At each relative DVR of $N$, substituting the determinant comparison gives

$$
v_O(\iota(c)^m\iota(g))\le v_O(CJ_D(u))^m
\quad\Longleftrightarrow\quad
v_O(\iota(g))\le v_O(J_D(u))^m .
$$

The cancelled factor is $v_O(C)^m$, positive even for $m=0$.
Reindexing does not affect the available integral witnesses.
Use the local membership test in both frames and then w180072.
The result is the uniform equivalence

$$
g\in S_D(m)\quad\Longleftrightarrow\quad c^m g\in S_{D'}(m)
$$

for every $m,g$.
The scalar $c$ is chosen once for the two frames, before either $m$ or $g$.
Neither regularity of $c$ nor equality of the two submodules is asserted.

For a finite tuple $x$ in $K$, the reciprocal-height condition on $\iota(g)$ is equivalent to

$$
g\in S_D(m),\qquad x_i g\in S_D(m)\quad\text{for every }i.
$$

This is w430843, P.M48679 55–56.
It uses the corresponding reciprocal-height characterization on $N$.
In the forward direction the local height is at least one and dominates each coordinate's value.
The scalar-multiplication rule for the determinant bound therefore gives ordinary regularity of the element and of each product.
For the reverse direction, at each valuation choose an element $\beta$ of the tuple augmented by $1$ attaining the height.
The maximum is positive, so $\beta\ne0$.
The assumed ordinary bound for $\beta g$, scaled by $\beta^{-1}$, gives the reciprocal-height bound.
This explains why the maximum includes $1$ and why the same coordinate need not work at every valuation.

The witness equivalence w410130 in [P.M48679 57–67](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M48679.lean#L57-L67) now reads

$$
w915273(k,K,N,m)\Longleftrightarrow
\exists y,g,\quad
\begin{cases}
y\text{ is a transcendence basis of }K/k,\\
g\ne0,\quad g\in S_D(m),\\
y_i g\in S_D(m)\text{ for every }i.
\end{cases}
$$

The basis $y$ on the right is indexed by the original finite index type.
In the forward direction unpack the possibly differently indexed basis $z'$ and frame $D'$ supplied by w915273.
The basis property of its image in $N$ implies its basis property in $K$.
Use the reciprocal-height characterization to get the section memberships in $S_{D'}(m)$.
Apply w333150 in the direction from $D'$ to $D$.
The multiplier becomes $c^m g$, which is nonzero.
Commutativity gives $y_i(c^m g)=c^m(y_i g)$.
Reindex the basis to the original type using equality of transcendence-basis cardinalities.
Conversely, given $y,g$ on the right, the image of $y$ is a transcendence basis of $N$ because $N/K$ is algebraic.
Choose its dual frame $D'$.
Apply the scalar equivalence from $D$ to $D'$ to the element and all its products.
The reciprocal-height characterization gives the original existential witness.
Thus the fixed-frame formulation can be used without silently identifying its coordinates with those of the height witness.

### Trace, powers, generation and the norm

The assembly w703119, [P.M48679 70–100](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M48679.lean#L70-L100), supplies all clauses of w220016.
Finite generation of $N$ over $k$ implies finite generation over $K$.
As $N/K$ is algebraic, this implies finite-dimensionality over $K$.
Thus the trace and norm formulas over the finite Galois group apply.
First let $h\in R_D(m)$.
Every conjugate $s(h)$ lies in $R_D(m)$ by v308409.
The submodule is closed under finite sums.
The image of $\operatorname{Tr}_{N/K}(h)$ in $N$ equals the sum of conjugates.
By w180072 the trace belongs to $S_D(m)$.
The image of $S_D(m)$ under the $k$-linear embedding is a submodule of $R_D(m)$.
The finite-generation theorem for $R_D(m)$ makes that image finite-dimensional.
Injectivity of the embedding gives finite generation of $S_D(m)$ itself.

Next a height witness at degree $m$ gives one at degree $jm$ whenever $j>0$.
Keep its frame and basis and replace its multiplier $g$ by $g^j$.
At a relative valuation the bound on $g^j$ initially has height factor $H^{-j}$.
The height satisfies $H\ge1$.
Since $j>0$, $H^{-j}\le H^{-1}$.
Monotonicity of the bound gives the required height factor for the new degree.
The multiplier is nonzero because $g\ne0$.
This does not assert a height witness at degree zero from this argument.

The next assertion is the equivalence of w915273 with nonvanishing of $S_D(m)$ and algebraicity of $K$ over its ratio field.
From a height witness, use w410130 to obtain $y,g$ in the fixed-frame formulation.
The section $g$ is nonzero, so the submodule is not bottom.
Every basis coordinate $y_i=(y_i g)/g$ lies in the ratio field.
Algebraicity over the field generated by the basis implies algebraicity over the larger field.
For the converse, choose a nonzero $g\in S_D(m)$ once.
Put $`T=\{a\in K:ag\in S_D(m)\}`$.
For each $u\in S_D(m)$, $u/g$ lies in $T$.
For every ratio $u/v$ of members of $S_D(m)$ we have

$$
u/v=(u/g)/(v/g).
$$

This holds also when $v=0$ by the source's totalized division convention.
The field generated by $T$ contains the ratio field.
Algebraicity passes to this larger intermediate field.
Choose a transcendence basis inside $T$ and index it by the same type as $z$.
The original multiplier $g$ and that basis satisfy the right-hand side of w410130.
This proves the converse without requiring generation of the whole field, rather than algebraicity, at degree $m$.

Finally the general-type hypothesis on $N$ supplies, for any finite tuple $x$ in $N$, some $m>0$ and $h\ne0$ in $N$ satisfying the reciprocal-height bound.
Take the norm of $h$ to obtain an element of $K$ retaining a reciprocal-height bound for that same tuple in $N$.
Ordinary regularity of $h$ follows from its reciprocal-height bound.
Each conjugate of $h$ is therefore ordinary regular at degree $m$.
Separate the identity automorphism in the product of conjugates.
For the identity factor keep the reciprocal-height bound, not merely its ordinary bound.
For all other conjugates use the ordinary bound with scalar factor one.
The finite-product rule yields the reciprocal-height bound for the norm at degree

$$
m+\sum_{s\ne1}m .
$$

This degree is positive.
Its multiplier is $\operatorname{Norm}_{N/K}(h)\ne0$.
The norm formula identifies the image of that multiplier with the product just estimated.
This proves the last clause of w220016.
No assumption that $x$ is itself in $K$ is used in this norm argument.
The single factor carrying reciprocal height is the identity conjugate; the others contribute their degrees.

### Passing to the field fixed by all automorphisms

Return to the final estimate in P.M01727.
Use the finite-general-type-embeddings input mp with domain and target both $N$.
The injective map from algebra automorphisms to algebra homomorphisms makes $\operatorname{Aut}_k(N)$ finite.
Finiteness is established before the numerical bound is attempted.
Write $G=\operatorname{Aut}_k(N)$ and $K=N^G$.
The fixed-field theorem for a finite group of field automorphisms gives a finite Galois extension $N/K$ and

$$
d=[N:K]=|G| .
$$

In particular $d>0$ and every element of $N$ is algebraic over $K$.
Use the basis-selection lemma w230606 of [P.M96194 8–12](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M96194.lean#L8-L12) with the underlying set of $K$.
In general that lemma takes a set over whose generated field the ambient field is algebraic.
It chooses a transcendence basis inside the set and reindexes it by the original $\operatorname{Fin}n$.
Applied to $K$, it gives a basis $z'$ of $N/k$ entirely in $K$.
Let $x$ denote the corresponding tuple in $K$ itself.
Choose the dual frame $D'$ on $N$ for $z'$.
The original frame $D$ for $z$ is recovered from the finite-generation, basis and dual-matrix hypotheses.
Both frames are needed: $D'$ for the construction in the fixed field, and $D$ for the given dimension bound.

Apply the published weighted Galois descent w224452 to $K,N,x,D'$.
It supplies a dual frame $D_0$ on $K$ and positive weights $\mu$ on its valuation rings.
Its equivalence compares weighted local conductor bounds on $K$ with height-twisted regular bounds on $N$ for all integer height exponents.
Taking the singleton zero tuple and height exponent zero gives

$$
w141995(D_0,\mu,m,1,g)\quad\Longleftrightarrow\quad \iota(g)\in R_{D'}(m).
$$

This is the key used in P.M01727 31–34.
It is a consequence of the full weighted equivalence, not an extra hypothesis.
The source supplies that input in P.M22716 line 42.

Use the last clause of w220016 with the tuple indexed by $\operatorname{Option}(\operatorname{Fin}n)$.
Its none coordinate is $1$, and its other coordinates are $x_i$ mapped into $N$.
This gives $l>0$ and $g_0\ne0$ in $K$ whose image has the reciprocal-height bound for the augmented tuple.
For any coordinate $\nu_i$ of a finite tuple $\nu$ in $N$, w866949 of [P.M01727 12–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M01727.lean#L12-L15) says that multiplying a reciprocal-height-bounded element by $\nu_i$ gives an ordinary regular section.
Indeed $v_O(\nu_i)\le H_\nu(O)$ and $H_\nu(O)>0$.
Multiplication of the inequalities cancels the reciprocal height.
Apply this to the none and some coordinates of the tuple of $x_i$.
The images of $g_0$ and $g_0x_i$ belong to $R_{D'}(l)$.

The hypothesis w224452 does not assert the finite test set condition on $\mu$ required by w206550.
Define modified weights by

$$
\mu'(O)=
\begin{cases}
1,&g_0\in O\ \text{and}\ (\forall i,\ x_i\in O),\\
\mu(O),&\text{otherwise}.
\end{cases}
$$

The finite set is the singleton $`\{g_0\}`$ together with the range of $x$.
The construction supplies precisely the two equalities used in the source's case distinctions.
The modified weights have the finite-exception property with that finite set.
We must verify that the chosen witness survives the modification and that controlled sections for the modified weights still give ordinary sections upstairs.

Let $C_{\mu'}(j,g)$ denote v160468 of P.M45545 8–9.
Its quantifiers range over relative DVRs and irreducible elements of those rings.
In contrast, w141995 uses field elements satisfying the source's uniformizer predicate.
The equivalence w405995 in [P.M23253 75–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M23253.lean#L75-L79) converts these descriptions.
For each augmented coordinate $a=1$ or $a=x_i$, show $C_{\mu'}(l,g_0a)$.
At a valuation where the entire finite set is integral, use $x$ itself as the witness tuple.
The determinant of $D_0$ on $x$ is one.
The element $g_0a$ is integral.
Every nonnegative power of the irreducible element is integral too.
This verifies the inequality for the new weight one.
At a valuation not containing the finite set, the weight has not changed.
Use the membership of $\iota(g_0a)$ in $R_{D'}(l)$ and the key equivalence to obtain the local bound for the old weight.
The uniformizer equivalence converts its witness to the form of v160468.
This proves the source's assertion s1.

For the converse transport, suppose $C_{\mu'}(j,g)$ holds at any degree $j$.
We claim $\iota(g)\in R_{D'}(j)$.
By the key equivalence it suffices to prove the original weighted bound.
At every relative DVR and uniformizer, apply $C_{\mu'}$ to the irreducible element of the valuation ring corresponding to that uniformizer.
Take its integral witness tuple.
If the finite set is integral, the new weight is one, so its uniformizer exponent is zero.
The original weight gives an exponent $j-\lceil j/\mu(O)\rceil$ in the natural numbers.
Multiplication by that nonnegative power of the uniformizer can only decrease the valuation.
Thus the same tuple proves the old bound.
If the finite set is not integral, the weights coincide and no comparison is needed.
This proves s2, at every degree, not just $`l`$.

### Obtaining a basis of ratios at one fixed degree

The field generated by the ratios of controlled elements at degree $`l`$ contains each $x_i=(g_0x_i)/g_0$, by s1.
The nonzero multiplier is the same for all these ratios.
The basis $x$ makes $K$ algebraic over this ratio field.
Relative algebraic closedness of $k$ in $K$ follows from algebraic closedness of $k$.
An algebraic element has irreducible minimal polynomial, which has degree one over an algebraically closed field, hence lies in the image of $k$.
The frame on $x$ supplies the finite-generation and dual-matrix data.
Apply w206550 to $\mu'$ using its finite-exception property and degree-$`l`$ witness.
It gives the top ratio field at

$$
m=2^{2^{n+12}}.
$$

This is the explicit cutoff of the earlier theorem; no new recurrence is used here.
Choose a transcendence basis $y$ of $K/k$ among the generating ratios, using w230606.
Unpack membership in the generating set to write

$$
y_i=g_i/g_i',\qquad C_{\mu'}(m,g_i),\ C_{\mu'}(m,g_i').
$$

Each $g_i'$ is nonzero by algebraic independence of the ratio tuple, since a zero denominator would make the ratio zero.
By s2 the images of both numerator and denominator are members of $`R_{D'}(m)`$.
Their ratios remain algebraically independent after embedding $K$ in $N$.
The ratios lie in the fixed field $K$, whereas the section memberships are in $N$.
The degree $m$ is fixed solely in terms of $n$ before the dimension-growth estimate.

### Independent sections indexed by monomials and a field basis

The counting helper w361913 of [P.M96194 19–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M96194.lean#L19-L45) is stated for an abstract submodule filtration $R(j)$ of $N$.
It assumes $R(a)R(b)\le R(a+b)$.
It uses a $K$-basis $\nu:\operatorname{Fin}d\to N$, algebraically independent ratios $y_i=g_i/g_i'$ in $K$, and $g_i,g_i'\in R(m)$.
Suppose there is a nonzero $\theta$ with $\theta\nu_l\in R(w)$ for every $`l`$.
Let $c\ne0$ and let $V$ be a finite-dimensional $k$-submodule containing every $cf$ for $f\in R(w+n(mj))$.
Then the lemma gives

$$
(j+1)^n d\le\dim_k V .
$$

The parameter $j$ can be any natural number.
The proof does not require $R(0)$ to generate $N$.

For each exponent tuple $\alpha:\operatorname{Fin}n\to\operatorname{Fin}(j+1)$ form the monomial $y^\alpha$ in $K$.
These monomials are linearly independent over $k$.
The standard monomials in the multivariate polynomial ring are linearly independent.
The index map to finitely supported exponent vectors is injective.
Evaluation at an algebraically independent tuple is injective.
The inclusion of $K$ in $N$ preserves this computation.
Multiplying the monomials by the $K$-basis vectors $\nu_l$ gives a linearly independent family over $k$, indexed by pairs $(\alpha,l)$.
Indeed a relation grouped by basis index has coefficients in $K$, so each coefficient vanishes by independence over $K$.
Independence of the monomials over $k$ then forces all original coefficients to vanish.

Multiply the entire family by the common factor

$$
c\theta\prod_i(g_i')^j .
$$

It is nonzero, by nonvanishing of $c,\theta$ and the denominators.
Multiplication by a nonzero field element is an injective $k$-linear map.
The resulting family remains linearly independent.
Its entries are in $V$ by the following filtration calculation.
For each $i$ choose $r_i\ge0$ with $j=\alpha_i+r_i$.
Since the denominator is nonzero,

$$
(g_i')^j y_i^{\alpha_i}=(g_i')^{r_i}g_i^{\alpha_i}.
$$

The auxiliary lemma w374822, P.M96194 15–18, says that a member of $R(w)$ multiplied by the $e$-th power of a member of $R(m)$ belongs to $R(w+me)$.
It follows by induction, with the successor step using the filtration multiplication inclusion.
Apply it to the two factors on the right, starting with $\theta\nu_l$.
The contribution of index $i$ to the total degree is exactly $m(\alpha_i+r_i)=mj$.
Induction over the finite set of indices gives membership of

$$
\theta\nu_l\prod_i(g_i')^j y_i^{\alpha_i}
$$

in $R(w+n(mj))$.
The empty index set gives the starting membership of $\theta\nu_l$.
The extra factor $c$ puts the entry in $V$ by hypothesis.
Thus the independent family is a family in the finite-dimensional space $V$.
Its index type has cardinality $(j+1)^n d$.
The cardinality bound for a linearly independent finite family proves w361913.

### Applying the count with the eventual dimension bound

In the actual proof let $R=R_{D'}$.
The regular-section properties w942037 supply multiplication of the filtration and finite-dimensionality.
They supply a nonzero frame-change factor $c_0$ comparing $R_{D'}(a)$ and $R_D(a)$ by multiplication by $c_0^a$ at each degree $a$.
Choose the $K$-basis $\nu$ of $N$ supplied by finite-dimensionality.
Use the general-type height input with this finite tuple.
It gives $w>0$ and $\theta\ne0$ in $N$ with the reciprocal-height bound at degree $`w`$.
By w866949, $\theta\nu_l\in R_{D'}(w)$ for every $`l`$.
These are the initial sections for the filtration count.
The source does not assert that the basis vectors alone are regular.

Choose a natural-number threshold $J$ after which the assumed dimension inequality holds at every degree.
Since $d>0$, choose $l_0=0$ in $\operatorname{Fin}d$.
The basis vector $\nu_{l_0}$ is nonzero.
The source uses w374822 to multiply every $\theta\nu_l$ by $(\theta\nu_{l_0})^J$.
The new common multiplier

$$
\theta'=\theta(\theta\nu_{l_0})^J
$$

is nonzero.
Every $\theta'\nu_l$ is in $R_{D'}(w+wJ)$.
The new starting degree is at least $J$ because $w>0$.
This padding is needed to apply an eventual dimension inequality to the degree in the count.
It is not a bound on the original general-type witness degree $`w`$.

Use the counting lemma with monomial parameter $j=w+wJ$ and initial degree also $j$.
The chosen numerator and denominator sections have degree $m$.
The resulting degree is

$$
a=j+n(mj).
$$

Take $V=R_D(a)$, finite-dimensional by w942037.
The comparison scalar $c=c_0^a$ is nonzero and transfers every member of $R_{D'}(a)$ into $V$.
All the other hypotheses of w361913 have been verified above.
Hence

$$
(j+1)^n d\le\dim_k R_D(a).
$$

The source identifies this latter submodule with the span of elements satisfying $\mathrm{GT}.v703907(D,a,-)$.
The inclusion from the span into $R_D(a)$ uses the ordinary determinant-bound membership implication.
The reverse inclusion uses the equivalent regularity statement at every relative DVR, with the local valuation-divisibility characterization.
Thus the actual dimension bound, which concerns a span, is applicable to $R_D(a)$.
Since $a\ge j\ge J$, it gives

$$
(j+1)^n d\le v\bigl(j+n(mj)\bigr)^n.
$$

Finite-dimensionality and the frame comparison have been used before applying the eventual dimension bound.

The arithmetic lemma v952775 in [P.M96194 47–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M96194.lean#L47-L54) derives $v\ge0$ from the inequality and $d>0$.
Positivity of the given real parameter is not assumed in the theorem statement.
The left side is strictly positive, so the right side cannot have negative scalar factor.
Since

$$
j+n(mj)\le(j+1)(nm+1),
$$

raising to the nonnegative integer power $n$ and multiplying by $v$ preserves the upper bound.
The factor $(j+1)^n$ is strictly positive.
Cancel it to get

$$
d\le(nm+1)^n v.
$$

The unknown starting degree has disappeared from the estimate.
The padding to reach the eventual range did not affect the final constant.

Finally w006725, [P.M23253 82–88](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M23253.lean#L82-L88), replaces the remaining factor by a double-exponential bound.
Put $s=2^{n+12}$, so $m=2^s$ and $n\le s<2^s$.
It follows that $n2^s+1\le 2^{2s}$.
Taking the $n$-th power yields

```math
(nm+1)^n\le 2^{n\,2^{n+13}}.
```

The positive degree $d$ again supplies the nonnegativity of $v$ needed for multiplication.
This calculation also applies when $n=0$.
Using $d=|\operatorname{Aut}_k(N)|$ gives the claimed bound.
This is the conclusion of v833724.

The final source assembly [P.M22716 76](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22716.lean#L76) supplies w224452, w220016, the general-type height theorem w710439, the regular-section theorem w942037, and the frame theorem w846000.
The descended-section theorem itself is supplied by line 43.
In [P.M22716 74–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22716.lean#L74-L79), line 74 proves the controlled-ratio result and line 77 makes it available as w140197 of type w206550. Line 79 supplies the finite-embeddings input w803620.Top.v327114.2 together with w140197.
The proof keeps the finiteness assertion separate from the numerical count, and the fixed-field basis separate from both derivative frames.
It does not assume the group is finite just because the dimensions satisfy a growth estimate.

See [the descended-section definitions](../../Edition/P/UniformPoints/G/GaloisDescentOfSectionDegreeBounds.lean#L21-L33),
[the automorphism and determinant identities](../../Edition/P/UniformPoints/G/GaloisDescentOfSections.lean#L17-L45),
[the scalar comparison and witness equivalence](../../Edition/P/UniformPoints/G/GaloisDescentOfSections.lean#L47-L73),
[the trace, norm and section properties](../../Edition/P/UniformPoints/G/GaloisDescentOfSections.lean#L76-L106),
[the independent-family count](../../Edition/P/UniformPoints/F/FiltrationDimensionGrowth.lean#L14-L60),
[the final numerical comparison](../../Edition/P/UniformPoints/R/RationalFunctionPlaceExtension.lean#L88-L94),
and [the automorphism-bound assembly](../../Edition/P/UniformPoints/T/TaggedIndexDerivationMembership.lean#L18-L83).

---

Previous · [Weighted sections and field generators](WeightedSections.md)

Next · [Denominators and scaled powers](ScaledPowers.md)
