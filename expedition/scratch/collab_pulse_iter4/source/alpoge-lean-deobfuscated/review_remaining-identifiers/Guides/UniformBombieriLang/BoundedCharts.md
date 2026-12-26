# Bounded charts and adapted places

[Uniform Bombieri–Lang](../UniformBombieriLang.md) · [Short deductions](../UniformBombieriLang.md#the-short-deductions-worth-reading-first)

## Constructing the uniformly bounded family of local charts

The finite chart-family input w108480, invoked in the valuation tests below, is the conclusion of the field-bound induction.
Its statements are collected in [P.M33989 18–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M33989.lean#L18-L29) ([reading 23–34](../../Edition/P/UniformPoints/U/UniformFieldBoundStatements.lean#L23-L34)) and [P.M33989 35–57](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M33989.lean#L35-L57) ([reading 40–62](../../Edition/P/UniformPoints/U/UniformFieldBoundStatements.lean#L40-L62)).
It does not assert that there are only finitely many valuation subrings of the function field.
The base $`k`$ has characteristic zero. There is one finite family of elements from which a suitable integral chart can be selected at every valuation over $`k`$.
The size of that family and the scaled heights of all its members are bounded by the same numerical parameter.
This section traces the height calculus, the selection of test places, the two field-extension operations, the critical-value polynomial construction and their dimension induction.
The local derivation-preservation theorem and the local approximation estimates already used elsewhere in the guide remain their published inputs.

### The data and quantifiers of the chart construction

For a finite tuple $z$ in $K$ and a valuation subring $O$ containing $`k`$, put

$$
H_z(O)=\max(1,\max_i v_O(z_i)).
$$

The original predicate w806956 in [P.M33989 18–20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M33989.lean#L18-L20) ([reading 23–25](../../Edition/P/UniformPoints/U/UniformFieldBoundStatements.lean#L23-L25)) asks for one nonzero $\phi\in K$ such that

$$
v_O(\phi)H_x(O)\le H_z(O)^c
$$

at every such $O$.
Write this as $D_b(z,c,x)$ in this passage.
The multiplier may depend on the tuple and the exponent but must not be chosen separately at each valuation.
There is no requirement that $\phi$ itself belong to the ground field.
The term $1$ in the definition of $H_x$ makes the inequality control the multiplier even when every coordinate of $x$ is zero.
The unscaled height predicate used below will instead be written $H(z,m,a)$.

For a finite set $A\subset K$ write $`I(A)`$ for the elements integral at all valuation subrings over $`k`$ which contain $A$.
This is w231743, not the ideal of equations of a tuple.
For a set $S$, condition w265173 says that every $\mathbb Z$-derivation $\delta$ of $K$ satisfies $\delta(S\cap O)\subseteq O\Rightarrow\delta(O)\subseteq O$. The restriction to $S\cap O$ comes from w746031.
In w563048 a testing place contains $A$ and admits an adapted transcendence basis with every coordinate other than the distinguished index in $A$.
The source uses the full adaptedness predicate w220459, including the unit condition for nonzero polynomials in the other coordinates.

The chart datum w873598 consists of $A,\beta,h$ and the following assertions.
The element $`\beta`$ is nonzero and lies in $A$, and all coordinates $h_i$ lie in $A$.
For any valuation subring over $`k`$ containing $A$, the condition $v_O(\beta)=1$ forces each element of $T\cup\operatorname{range}(h)$ to be a unit.
There is a dual derivation frame $D$ for $h$.
For each $`i`$, the quotient

$$
h_iD_i(\beta)/\beta
$$

belongs to $`I(A)`$.
The operator $h_iD_i$ also maps $`I(A)`$ into $`I(A)`$.
Thus the same datum provides both a unit test and a differential closure condition.
The chart-family assertion w775528 requires such a datum at every $O$, with $A\subseteq\Xi$ and $A\subseteq O$.
Neither $`\beta`$ nor the frame is asserted to be independent of $O$.

The bounded presentation w811387 uses a basis $z$ of length $n$, a primitive generator $\theta$, and a finite set $T$.
Its hypotheses are $n\le s$, generation of $K$ by $\theta,z$ over $`k`$, and degree over $k(z)$ at most $s$.
In addition $|T|\le s$, $0\notin T$, and every element of $`\{\theta\}\cup T`$ satisfies the singleton scaled-height predicate with exponent $s$.
The generator $\theta$ is not required to be nonzero by the separate nonvanishing hypothesis on $T$.
For such a presentation w123946$`(n,s,B)`$ gives a finite $\Xi$ of cardinality at most $B$.
Every $\xi\in\Xi$ satisfies $D_b(z,B,[\xi])$, and $\Xi$ supplies the chart-family assertion for $T$.
The successor assertion w583614 has the precise form

$$
w123946(n,(s+2)^{(s+2)^9},B)
\Longrightarrow
w123946(n+1,s,(B+(s+2)^{(s+2)^9})^2).
$$

The input parameter of the lower-dimensional assertion is enlarged before the induction step.
It is not merely the original $s$.
The uniform conclusion w108480 uses a function of $s$ alone, bounded in the sense of w850611 at index one, and valid for every $n$.
See [P.M33989 51–57](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M33989.lean#L51-L57) ([reading 56–62](../../Edition/P/UniformPoints/U/UniformFieldBoundStatements.lean#L56-L62)).

### Calculating with a single scaled height bound

The rules assembled as w358022 are proved by the helpers in [P.M29226 12–151](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29226.lean#L12-L151) ([reading 18–157](../../Edition/P/UniformPoints/S/ScaledHeightBoundCalculus.lean#L18-L157)).
The first two helpers establish

$$
1\le H_z(O),\qquad v_O(z_i)\le H_z(O).
$$

They are respectively the left and right parts of the maximum defining the height.
For w171834 let $a,M$ lie in the valuation value group with zero.
Suppose $a\le M$ and $`a\,v_O(y_i)\le M`$ for every $`i`$.
If the supremum of the coordinate values is at most one, the required bound $aH_y(O)\le M$ is just $a\le M$.
Otherwise use induction on the finite supremum.
The empty supremum contributes zero.
The supremum of two values is one of the two values because the order is total.
Thus the bound on their products with $a$ passes to their supremum.
This proves $aH_y(O)\le M$ in both cases, even for an empty indexing type.

In w463807 and w693258 the two preceding facts establish the equivalent characterization

```math
D_b(z,c,x)
\Longleftrightarrow
\exists \phi\ne0\ \forall O\text{ over }k:
\quad v_O(\phi)\le H_z(O)^c,\ v_O(\phi x_i)\le H_z(O)^c\ \text{for every }i.
```

In the forward direction multiply the bound for $1$ and each coordinate by the common factor.
In the converse direction use w171834 with $a=v_O(\phi)$ and $M=H_z(O)^c$.
For a singleton, w352017 removes the redundant coordinate quantification by identifying every index of $\operatorname{Fin}(1)$ with zero.
This is the singleton form used throughout the subsequent coefficient estimates.
The lemma w995083 applies with multiplier $1$ if the range of $x$ is contained in $`\{1\}\cup\operatorname{range}(z)`$.
Each coordinate is either $1$ or a coordinate of $z$, so the exponent is exactly one.
The monotonicity lemma w769471 leaves the multiplier fixed and increases the exponent using $H_z(O)\ge1$.
For w857622 a bound on a tuple yields the same exponent for any single coordinate by taking the corresponding inequality.
No new multiplier needs to be constructed.

For the composition w922436, let $D_b(z,c,x)$ and $D_b(x,c',w)$ have multipliers $\phi,\psi$.
Use the nonzero multiplier $\phi^{c'}\psi$.
At every place the source calculation is

$$
v_O(\phi^{c'}\psi)H_w(O)
=v_O(\phi)^{c'}(v_O(\psi)H_w(O))
\le (v_O(\phi)H_x(O))^{c'}
\le H_z(O)^{cc'}.
$$

In particular the exponent in the composition is a product rather than a sum.
This includes $c'=0$ because the field power of a nonzero element remains nonzero.

The tuple and products rule w159282 starts with singleton bounds of common exponent $c$ for all $x_i$.
Choose a multiplier $\phi_i\ne0$ for each one.
The product $\Phi=\prod_i\phi_i$ is nonzero, independently of whether some $x_i=0$.
For every subset $J$ of the finite indexing set, the valuation product factors as

$$
v_O(\Phi)v_O\left(\prod_{i\in J}x_i\right)
=\prod_i\left(v_O(\phi_i)
\begin{cases}
v_O(x_i)&i\in J,\\
1&i\notin J.
\end{cases}\right).
$$

Every factor is bounded by $H_z(O)^c$ by the singleton characterization.
If $r$ is the cardinality of the indexing set, the product is bounded by $H_z(O)^{rc}$.
For the multiplier alone, apply the estimate to the empty subset.
For a single coordinate, use the singleton subset.
Thus the same $\Phi$ bounds both the tuple and the entire tuple of all subset products with exponent $rc$.
The estimate is not proportional to the number of subsets, even though the tuple of products is indexed by them.

For w163660 let $\phi,\psi$ give singleton bounds for $a,b$ with exponents $c,c'$.
The multiplier for $ab$ is $\phi\psi$.
Its valuation is bounded by $H_z^{c+c'}$, as is the product of the two scaled coordinates.
For the quotient the case $b=0$ is treated separately using totalized field division: $a/0=0$.
The multiplier $\phi\psi$ still works in that case.
If $b\ne0$, choose $\phi\psi b$, which is nonzero.
The multiplier itself is bounded by the product of the bound for $\phi$ and the bound for $\psi b$.
For the scaled quotient the factor $b$ cancels, leaving $\phi a\psi$.
This gives the same exponent $c+c'$ for the quotient without requiring $b$ to be a unit.
For subtraction, again choose $\phi\psi$.
The ultrametric inequality bounds the scaled difference by the larger of the scaled $a$ and scaled $b$ terms.
Each term is controlled by one scaled-coordinate inequality and one multiplier inequality.
The exponent is therefore $c+c'$ in both order cases.
For a natural power $a^p$ the multiplier $\phi^p$ gives exponent $pc$.
The two estimates follow by taking $`p`$th powers of the two singleton inequalities.
These four rules are valid for zero coordinates and for exponent zero as in the original code.
The short assembly w939172 in [P.M33070 7–10](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M33070.lean#L7-L10) ([reading 12–15](../../Edition/P/UniformPoints/U/UniformHeightBoundRules.lean#L12-L15)) packages precisely these rules.
It will be applied to multiply and divide the chart generators at the end of the dimension step.

### Reducing integrality tests to adapted places

The input w560818 follows from w342257 in [P.M10651 75–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M10651.lean#L75-L85) ([reading 81–91](../../Edition/P/UniformPoints/T/TranscendenceBasisPlaceSelection.lean#L81-L91)).
The relevant hypothesis on $A$ is that $K$ is algebraic over the intermediate field generated by $A$.
If $a$ belongs to every testing place of type w563048, the conclusion is $a\in I(A)$.
The original proof is by contraposition, and the substantive work is to construct an adapted testing place from a valuation at which $a$ is not integral.

First w355168 in [P.M10651 11–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M10651.lean#L11-L21) ([reading 17–27](../../Edition/P/UniformPoints/T/TranscendenceBasisPlaceSelection.lean#L17-L27)) establishes a tower argument for a domain $R$ mapping to $K$.
Let $B=k[S]$ be the subalgebra generated by a set $S$.
Assume the image of $R$ lies in $B$ and each element of $B$ is integral over $R$.
The map to $B$ gives an algebra structure with compatible tower $R\to B\to K$.
The injective inclusion $B\hookrightarrow K$ identifies integrality of an element of $B$ with the asserted integrality of its image.
Therefore $B/R$ is integral.
The algebraicity assumption over the intermediate field $k(S)$ gives algebraicity over $B$ through the subalgebra version of the adjoining-field criterion.
Transitivity of integral and algebraic extensions proves that $K$ is algebraic over $R$.
The point of using the subalgebra is that the integral elements need not form a field.

For w606595 take a finite generating tuple $\xi$ such that $K/k(\xi)$ is algebraic and a transcendence basis $z$ indexed by $\sigma$.
The finite-type subalgebra $B=k[\xi]$ admits the Noether normalization map

$$
g:k[X_1,\ldots,X_s]\longrightarrow B
$$

with injective map and integral extension.
View its composite with $B\hookrightarrow K$ as an algebra map to $K$.
The preceding tower argument makes $K$ algebraic over the polynomial ring in this map.
Injectivity gives faithful scalar action, needed in the transcendence-degree comparison.
The tower formula for transcendence degree has a zero contribution from the algebraic extension.
The polynomial-ring contribution is the cardinality of $\operatorname{Fin}(s)$.
The given transcendence basis has cardinality $\operatorname{trdeg}_k K$.
Hence there is an equivalence $\sigma\simeq\operatorname{Fin}(s)$.
Rename the polynomial variables along this equivalence and compose with the normalization.
The resulting map $\phi:k[X_i:i\in\sigma]\hookrightarrow K$ has image in $B$.
The integrality assertion is retained under the surjective variable renaming and the injective inclusion of $B$.
Thus every element of $B$ is integral for the map $\phi$.
The index set of the normalization is now the same as that of the desired adapted frame.
This is [P.M10651 23–35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M10651.lean#L23-L35) ([reading 29–41](../../Edition/P/UniformPoints/T/TranscendenceBasisPlaceSelection.lean#L29-L41)).

In w074014 assume a valuation subring $O$ contains $`k`$ and every $\xi_l$ but does not contain $a$.
The image of $B=k[\xi]$ lies in $O$ by the subalgebra closure property.
In particular the image of the normalization polynomial ring lies in $O$.
If $a$ were integral over that ring, the integrally closed property of $O$ would put $a$ in $O$.
This contradicts the starting hypothesis.
Use the original nonintegrality/prime-place selection theorem v798554 for the polynomial ring.
It gives a prime polynomial $\pi$ and a valuation subring $U$ with the stated integrality and unit properties.
The image of the polynomial ring lies in $U$, $a\notin U$, and the image of $\pi$ has value strictly less than one.
A polynomial not divisible by $\pi$ has unit value according to the theorem's last clause.
Since $B$ is integral over the polynomial ring, every element of $B$ belongs to $U$.
In particular all $\xi_l$ belong to $U$.
This uses the same integral-element argument as before but at the newly constructed place.

The set of variables of $\pi$ is nonempty.
If it were empty, $\pi$ would be a constant polynomial.
It is nonzero, and over a field every nonzero constant polynomial is a unit.
That contradicts primeness.
Choose an index $`i`$ among its variables.
A nonzero polynomial in the variables other than $`i`$ cannot be divisible by $\pi$.
Indeed, renaming it into the full polynomial ring is injective and preserves nonzeroness.
If the renamed polynomial were a product with factor $\pi$, additivity of the degrees of nonzero products would put $`i`$ among its variables.
The variable-image property of renaming then expresses $`i`$ as an index from the subtype of indices different from $`i`$, an impossibility.
Consequently every nonzero polynomial on the images of these normalization variables has valuation one at $U$.

The published selection lemma swap is used with the tuple $\xi$, the multiplier $1$, and those normalization variables.
All normalization variables lie in the subalgebra generated by $\xi$, and all $\xi_l$ are integral at $U$.
It replaces the independent unit coordinates by a selection from the original tuple $\xi$.
The hypothesis about all nonzero polynomial values is exactly the one just obtained from $\pi$.
The next input v929462 supplies the full adapted tuple $u$ with distinguished coordinate of value less than one, using the image of $\pi$.
For $j\ne i$ the new coordinate $u_j$ lies in the range of $\xi$.
All nonzero polynomials not involving $`i`$ evaluate to units on $u$.
The conclusion retains $a\notin U$ and integrality of every $\xi_l$.
This is the precise place-selection conclusion in [P.M10651 37–73](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M10651.lean#L37-L73) ([reading 43–79](../../Edition/P/UniformPoints/T/TranscendenceBasisPlaceSelection.lean#L43-L79)).
It has not required the original $O$ itself to admit a basis selected from $\xi$.

Finally take $\xi$ to be the tuple indexed by the elements of the finite set $A$.
Its range is exactly $A$.
If any valuation containing $A$ excluded $a$, the preceding construction would supply a w563048 place with the same exclusion.
This contradicts the assumed test on every such place.
Therefore $a$ belongs to all valuation subrings over $`k`$ containing $A$.
This proves w560818.
The local derivation cancellation criterion w296086 is a separate input, assembled by w457624 in [P.M70638 7–9](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70638.lean#L7-L9) ([reading 12–14](../../Edition/P/UniformPoints/B/BoundedProjectorRealizationAssembly.lean#L12-L14)).
The local approximation input w300620 supplies the logarithmic derivative bounds and the two cases according to the value of $`\beta`$.
Both are retained as calls to their original proofs in the constructions below.

### Extending a chart through a single rational variable

The first field-extension construction is w928547, proved by w130539 in [P.M85737 123–170](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M85737.lean#L123-L170) ([reading 128–175](../../Edition/P/UniformPoints/C/ChartsForSimpleTranscendentalExtensions.lean#L128-L175)) using w667821.
Suppose $K=F(w)$ with $w$ transcendental over $F$.
The extension may use a parameter $u=w$ or $u=w^{-1}$.
Let $S\subset F$ be a set of shifts, with every nonzero $b\in S$ belonging to the old unit-test set $T$.
Start with an old chart $(A,\beta,h)$ for $T$ over $F$.
Write $j:F\hookrightarrow K$ for the field map.
In w667821 assume a finite set $A'$ whose members are exactly the following elements.

$$
w,\quad j(\beta)w,\quad j(c)\ (c\in A),
\quad \frac{u}{u-j(b)}\ (b\in S).
$$

Each denominator $u-j(b)$ is nonzero because $u$ is transcendental over $F$.
Also $j(\beta)w\ne0$.
The new tuple consists of $j\circ h$ followed by $w$, indexed first by the sum type $\operatorname{Fin}(n)\sqcup\operatorname{Fin}(1)$.
All its coordinates are in $A'$.
The new distinguished element is $j(\beta)w$, and the new unit-test set is

```math
j(T)\cup\{u-j(b):b\in S\}.
```

In the reindexing lemma w121142, an equivalence of indexing sets preserves all chart data, by transporting the dual derivation frame and the coordinate membership and unit conditions.
This will convert the sum index to $\operatorname{Fin}(n+1)$.

Fix any valuation subring of $K$ over $`k`$ which contains $A'$ and satisfies $v(j(\beta)w)=1$.
Both factors are integral since $w,j(\beta)\in A'$.
Therefore each has value one.
Restricting the valuation to $F$ gives a valuation over $`k`$ by the scalar-tower identity (w275343).
The old chart unit condition applied to the restriction gives unit value to the images of $T$ and of all $h_i$.
Whether $u=w$ or $u=w^{-1}$, it has value one.
For $b\in S$, the element $j(b)$ is integral: it is zero if $b=0$, and otherwise is a unit by the old unit test.
Thus $u-j(b)$ is integral.
The ratio $u/(u-j(b))$ is one of the integral elements of $A'$.
Their product is the unit $u$.
It follows that $u-j(b)$ is a unit, which is exactly the new test condition.
These arguments prove the unit clause independently of the derivative clause.

For the derivative clause use the old dual frame $D$ and choose a dual frame $D'$ for $(j(h),w)$.
The field $K$ is finitely generated over $`k`$ because $F/k$ is and one generator is adjoined.
The new tuple is a transcendence basis by the rational-extension basis result.
To control derivatives, form the $`k`$-subalgebra $R$ of $K$ generated by $w$, the images of $`I(A)`$, and the displayed ratios $u/(u-j(b))$.
The set $A'$ lies in $R$.
Every element of $F$ is a quotient of two elements of $`I(A)`$, with nonzero denominator.
Indeed, the old transcendence basis is integral at the valuations used in $`I(A)`$.
The original denominator lemma den supplies a nonzero common factor which makes a given element and the factor itself integral at those valuations.
The images of their quotient belong to the intermediate field generated by $R$.
Since that intermediate field also contains $w$, it is all of $K$.
In particular $R$ is a generating subalgebra for the local derivation criterion.

The key calculation in w667821 is for a $`k`$-derivation $\delta$ of $K$ with $\delta w=w$ or $`\delta w=0`$.
Assume $\delta(j(c))=j(c')$ for every $c\in F$, with $c'\in I(A)$ whenever $c\in I(A)$.
For $c=\beta$ and for $`c\in T`$, require additionally $c'/c\in I(A)$.
Then

$$
\frac{\delta(j(\beta)w)}{j(\beta)w}
=\frac{\delta w}{w}+j(c'/\beta).
$$

The first term is either one or zero.
The second is integral at all valuation subrings containing $A'$ by restriction to $F$.
This proves integrality of the new logarithmic derivative of $`\beta`$.

For closure of $I(A')$ under $\delta$, use w560818 to reduce to the adapted test places containing $A'$.
At any such place, every generator of $R$ is integral.
For the old images this again follows from restriction to $F$.
The parameter $w$ and the ratios are integral by their membership in $A'$.
The proof checks that $\delta$ maps each generator of $R$ into $R$.
The image of $w$ is either itself or zero.
The image of $j(c)$ for $c\in I(A)$ is one of the generators of the same type.
For the ratio $r_b=u/(u-j(b))$, write $\delta u=e u$ with $e=0,1$ or $-1$ according to the parameter and the choice of $\delta$.
Write $\delta(j(b))=\ell j(b)$ with $\ell\in R$.
If $b=0$, take $\ell=0$.
If $b\ne0$, the condition on $T$ gives $\ell=j(c'/b)$ in $R$.
The quotient-rule identity used by v974390 is

$$
\delta r_b=r_b(r_b-1)(\ell-e).
$$

Every factor on the right belongs to $R$, including the integer scalar $e$.
Thus the subalgebra is stable under $\delta$ by the usual closure induction for derivations.
The criterion w296086 at the adapted testing place now proves preservation on the entire valuation ring.
For any $a\in I(A')$, this gives $\delta a$ integral there.
As the argument applies at every adapted testing place, w560818 gives $\delta a\in I(A')$.
This explains why mere stability on the finite set of chart generators is not the last step.

For an old-coordinate derivation choose $`\delta=j(h_i)D'_i`$.
The dual-frame equations give $`\delta w=0`$ and $`\delta(j(c))=j(h_iD_i c)`$.
The old chart supplies closure on $`I(A)`$ and the logarithmic derivative condition at $`\beta`$.
The separate old estimate w300620 supplies it at every $`c\in T`$.
For the new coordinate choose $`\delta=wD'_{\mathrm{new}}`$.
It has $\delta w=w$ and annihilates the image of $F$.
Take $c'=0$ for every $c\in F$.
The two choices verify all the hypotheses of the key calculation, giving the new chart's derivative clause for every index.
This proves the full local extension w667821 in [P.M85737 22–121](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M85737.lean#L22-L121) ([reading 27–126](../../Edition/P/UniformPoints/C/ChartsForSimpleTranscendentalExtensions.lean#L27-L126)).

To use this construction at a particular valuation, start with a transcendental generator $t$ of $K/F$ and a nonempty finite set $S\subset F$.
Assume all differences of distinct elements of $S$ are in the old unit-test set $T$.
Choose an old chart at the restricted valuation.
Choose $a_0\in S$ for which $v(t-j(a_0))$ is least among the finite set of these values.
Put $u=t-j(a_0)$.
Then

$$
u-j(a-a_0)=t-j(a).
$$

The parameter $u$ is transcendental and generates the same field over $F$ as $t$.
By the valuation ring alternative, either $u$ or its inverse belongs to the target valuation subring.
Choose that element as $w$.
It also generates the same field.
The set of shifts in the local construction becomes $S-a_0$.
Its nonzero elements belong to $T$ by the hypothesis on differences.
Every ratio $u/(t-j(a))$ is integral because the denominator is nonzero and its value is at least the minimal value of $u$.
Thus $A'$ is integral at the selected place.

For the uniform family let

```math
G=\{1\}\cup\{t-j(a):a\in S\}
\cup\{j(a-a'):a,a'\in S\}.
```

Every element of the new chart set is expressible as $j(c)p/q$ with $`c\in\{1\}\cup\Xi`$ and $p,q\in G$.
For $w$ use the quotient $u/1$ or $1/u$.
For $j(\beta)w$ use that quotient with $c=\beta$.
For an old image use $p=q=1$.
For a ratio use $p=u$ and $q=t-j(a)$.
The proof does not need every formal quotient in the large family to be integral at the selected valuation.
Only the elements of $A'$ need to be integral there.
After reindexing the enlarged frame, its unit-test set is exactly $`j(T)\cup\{t-j(a):a\in S\}`$ by the difference identity.
Hence the asserted family of quotients works at every valuation.
This is the conclusion w928547, with the full proof in [P.M85737 123–170](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M85737.lean#L123-L170) ([reading 128–175](../../Edition/P/UniformPoints/C/ChartsForSimpleTranscendentalExtensions.lean#L128-L175)).

### Extending a chart through a finite algebraic field extension

The second field-extension construction is w696546, proved by w511153 in [P.M37722 46–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M37722.lean#L46-L79) ([reading 51–84](../../Edition/P/UniformPoints/R/RestrictionOfAlgebraicValuations.lean#L51-L84)).
Let $F\subset K$ be a finite field extension, and suppose the old chart family over $F$ controls a set $T_0$.
Assume that at every valuation subring over $`k`$, unit value for all the images of $T_0$ implies the derivation-preservation condition on the image of $F$ and unit value for all elements of a new set $T$.
The theorem constructs the new family using only the images of elements of $\Xi$.
The number of basis coordinates is unchanged, unlike the preceding rational-variable construction.

Two local lemmas allow adapted test places to be restricted in the algebraic-extension case.
In w137853 suppose a nonzero $x\in K$ has value less than one.
If no nonzero element of $F$ had image of value less than one, every nonzero $c\in F$ would have its inverse of value at least one.
The valuation of $j(c)$ would then be at most one.
Together with zero this would put all of $j(F)$ in the valuation ring.
But $x^{-1}$ is algebraic over $F$ and hence satisfies a monic polynomial with coefficients from $F$.
Mapping those coefficients into the valuation ring shows that $x^{-1}$ is integral over it.
Its integral closedness puts $x^{-1}$ in the ring.
The resulting inequality $v(x^{-1})\le1$ contradicts $v(x)<1$.
Thus some nonzero $\pi\in F$ has image of value less than one.
This is [P.M37722 16–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M37722.lean#L16-L29) ([reading 21–34](../../Edition/P/UniformPoints/R/RestrictionOfAlgebraicValuations.lean#L21-L34)).

In v758983 suppose a testing place of $K$ contains $j(A)$ and has adapted basis $u$ with $u_l\in j(A)$ for $l\ne i$.
Choose $\pi\in F$ as in the preceding lemma, applied to $u_i$.
Replace the distinguished coordinate $u_i$ by $j(\pi)$.
The original adapted-coordinate replacement theorem w215508 preserves adaptedness because the replacement is nonzero and has value less than one.
Choose preimages in $F$ of all the other coordinates from $A$ and of the distinguished replacement from $\pi$.
The images of this tuple are the modified adapted basis.
Algebraic independence descends along the injective field map, and the original adapted basis theorem gives the required transcendence-basis condition.
The strict valuation comparison and the unit comparisons of nonzero polynomial values descend by valuation equivalence under restriction.
The polynomial evaluation commutes with the scalar map.
Hence the resulting tuple is adapted to the restricted place and its coordinates other than $`i`$ lie in $A$.
The restricted place contains all of $A$.
This proves the test-place restriction assertion in [P.M37722 30–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M37722.lean#L30-L45) ([reading 35–50](../../Edition/P/UniformPoints/R/RestrictionOfAlgebraicValuations.lean#L35-L50)).

For the main extension choose a chart $(A,\beta,h)$ over $F$ at the restriction of the selected valuation of $K$.
The new chart candidate is $(j(A),j(\beta),j\circ h)$.
Because the extension is finite, $j\circ h$ is a transcendence basis.
Choose its dual frame $D'$.
Uniqueness of derivations on the algebraic extension of the basis field gives the compatibility $D'_i(j(c))=j(D_i c)$.
The scalar-tower comparison identifies the image of the scaled logarithmic derivative of $`\beta`$ with the new scaled logarithmic derivative.
It is integral at all valuation rings containing $j(A)$ by restriction and the old chart's integrality condition.
If the new $`\beta`$ is a unit, the old unit clause gives unit value on $j(T_0)$ and $j(h)$.
The assumed extension criterion then gives unit value on $T$.
This verifies the new unit clause.

It remains to prove that the new scaled derivations preserve $I(j(A))$.
For an element $a$ of this intersection use w560818 with the finite set $j(A)$, which contains the new basis and hence generates a field over which $K$ is algebraic.
At an adapted testing place, $j(\beta)$ is integral.
The original proof separates its value strictly less than one from its value equal to one.
If its value is less than one, apply the second clause of w296086 to $`\delta=j(h_i)D'_i`$.
The derivative of every element of $j(A)$ is integral by compatibility and the old closure property.
The scaled logarithmic derivative of $j(\beta)$ is integral by the earlier calculation.
The resulting contraction inequality

$$
v(\delta a)\le v(a)
$$

makes $\delta a$ integral since $a$ is.
If $j(\beta)$ has value one, use v758983 to restrict the testing place to an adapted testing place of $F$.
The unit branch of the old local approximation theorem w300620 gives the original dual frame's derivative preservation there, after identifying the frames by uniqueness.
The assumed extension criterion now extends this preservation from the image of the valuation ring in $F$ to the entire valuation ring of $K$.
The image of $h_i$ is integral, so its product with $D'_i a$ is integral.
These are two distinct arguments; the contraction inequality was not asserted for the unit branch.
The integrality test w560818 combines them into the desired closure of $I(j(A))$.
Thus the image chart works at the selected place.
Because the original chart set was selected from $\Xi$, the new set is selected from $j(\Xi)$.
No additional finite-family generators are needed in this algebraic-extension step.

### The polynomial whose critical values give controlled shifts

The polynomial input w416029 is assembled in [P.M24470 7–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24470.lean#L7-L15) ([reading 12–20](../../Edition/P/UniformPoints/P/PolynomialHeightCriterionAssembly.lean#L12-L20)) from w552738 in [P.M31108 88–127](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31108.lean#L88-L127) ([reading 94–133](../../Edition/P/UniformPoints/B/BoundedPolynomialsAndCriticalValues.lean#L94-L133)).
For a monic polynomial $\Delta$ over a characteristic-zero field $F$ with degree at most $d$, it constructs a monic $f$ of positive degree at most $d!$.
It also constructs a nonempty finite set $S\subset F$, with cardinality at most $d+1$, and a natural $N$ satisfying

$$
\Delta f'\mid\left(\prod_{a\in S}(f-a)\right)^N.
$$

The construction must also bound the coefficients of $f$ and all members of $S$ in terms of the coefficients of $\Delta$ at every valuation over $`k`$.
It is a statement about polynomial divisibility, rather than only the inclusion of sets of roots in an algebraic closure.

The coefficient predicate v692636 means $v_O(p_i)\le\gamma$ for every coefficient of $`p`$.
For the product of two polynomials, each coefficient is a finite sum of products of two coefficients.
The valuation of every summand is bounded by the product of the two coefficient bounds.
The ultrametric sum estimate therefore proves the product bound.
Induction on a natural exponent proves the power bound; the exponent-zero case is the constant polynomial one.
For composition $p(q)$, write the coefficient sum as the sum of coefficients of $p_iq^i$ over the support of $`p`$.
If the coefficient bounds of $p,q$ are $a,b$ and $b\ge1$, then each summand has value at most $ab^i$.
The exponent $`i`$ is at most the natural degree of $`p`$.
Thus the bound for the composition is $ab^{\deg p}$.
These are the three coefficient-calculus lemmas in [P.M31108 8–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31108.lean#L8-L19) ([reading 14–25](../../Edition/P/UniformPoints/B/BoundedPolynomialsAndCriticalValues.lean#L14-L25)).

The next three lemmas control critical values even when the roots are taken in an algebra, not necessarily a field.
Choose $c\in F$ with $v_O(c)\ge1$.
It is nonzero.
If $v_O(t)\le v_O(c)$, then $t c^{-(n+1)}\in O$ for every natural $n$ (v509008).
Indeed the first factor $t/c$ has valuation at most one and the remaining inverse power of $c$ also has valuation at most one.
If a monic polynomial $`p`$ has its coefficients bounded by $v_O(c)$ and vanishes at $x$, scale its roots by $c^{-1}$.
The scaled polynomial is monic.
For each coefficient below the leading coefficient the scaling contributes at least one inverse power of $c$.
The preceding inequality makes every such coefficient integral.
The leading coefficient is one, and coefficients above the degree are zero.
Thus this scaled polynomial lifts to a monic polynomial over $O$, vanishing at $c^{-1}x$.
Consequently $c^{-1}x$ is integral over $O$.
This is v485831 in [P.M31108 29–37](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31108.lean#L29-L37) ([reading 35–43](../../Edition/P/UniformPoints/B/BoundedPolynomialsAndCriticalValues.lean#L35-L43)).

For v080867 assume $c^{-1}x$ is integral and $`p`$ has the same coefficient bound, but need not be monic.
Expand $p(x)$ as the finite sum of its coefficient terms.
Writing $m=\deg p$, each index $i\le m$ allows $m-i=j\ge0$.
After multiplication by $c^{-(m+1)}$, the $`i`$th term is

$$
(p_i c^{-(j+1)})(c^{-1}x)^i.
$$

The first factor is an element of $O$ by v509008.
The second is integral over $O$ as a power of an integral element.
Products and sums of integral elements are integral.
Thus $c^{-(m+1)}p(x)$ is integral.
This is the precise exponent $m+1$ in [P.M31108 38–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31108.lean#L38-L48) ([reading 44–54](../../Edition/P/UniformPoints/B/BoundedPolynomialsAndCriticalValues.lean#L44-L54)).

For w650654 let $x$ be integral over $F$ and suppose $c^{-1}x$ is integral over $O$.
The monic minimal polynomial of $x$ is the root-scaled minimal polynomial of $c^{-1}x$ with scaling factor $c$.
The equality is justified by divisibility of the monic polynomials and the two degree comparisons obtained by scaling in both directions.
Scaling preserves the natural degree.
The minimal polynomial of $c^{-1}x$ over $F$ divides a monic polynomial over $O$.
The integrally closed factor theorem implies that all its coefficients come from $O$; its monicity removes the constant leading factor.
If $r$ is its degree, scaling back multiplies its $`i`$th coefficient by $c^{r-i}$.
Hence each coefficient of the minimal polynomial of $x$ has valuation at most $v_O(c)^r$.
The proof uses $v_O(c)\ge1$ to enlarge the exponent $r-i$ to $r$.
This establishes [P.M31108 49–64](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31108.lean#L49-L64) ([reading 55–70](../../Edition/P/UniformPoints/B/BoundedPolynomialsAndCriticalValues.lean#L55-L70)) without a choice of roots or a splitting field for $`p`$.

To lower the degree of the critical-value problem in w057009 suppose $\deg\Delta=d+1$.
Normalize the derivative to the monic polynomial

$$
g=(d+1)^{-1}\Delta'.
$$

It has degree at most $d$, with coefficient at $d$ equal to one by monicity of $\Delta$ and characteristic zero.
In the quotient algebra $\operatorname{AdjoinRoot}(g)$, let $x$ be its distinguished root.
This algebra has a finite power basis of rank $\deg g$.
The element $\Delta(x)$ is integral over $F$.
Let $\Delta_1$ be its monic minimal polynomial.
The rank bound gives $\deg\Delta_1\le d$.
The identity $\Delta_1(\Delta(x))=0$ in the quotient means $g$ divides $\Delta_1\circ\Delta$.
Since $\Delta'$ divides $g$ over $F$, it also divides that composition.
The argument does not require $g$ to be irreducible or its root algebra to be a field.

Fix a valuation such that all inverses of natural numbers in $F$ belong to the ring, and a coefficient bound $\gamma\ge1$ for $\Delta$.
Choose $c$ of valuation $\gamma$ by surjectivity of the valuation.
Each coefficient of the normalized derivative is bounded by $\gamma$, because the multiplying integer and the inverse of $d+1$ are integral.
The scaled-root lemma gives integrality of $c^{-1}x$.
Applying the evaluation lemma to $\Delta$ gives integrality of $c^{-(d+2)}\Delta(x)$.
The minimal-polynomial estimate now yields

$$
v_O((\Delta_1)_i)\le\gamma^{(d+2)d}.
$$

The degree bound on $\Delta_1$ was used here to replace its exact degree by $d$.
This is the full degree reduction, including the coefficient estimate, in [P.M31108 68–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31108.lean#L68-L86) ([reading 74–92](../../Edition/P/UniformPoints/B/BoundedPolynomialsAndCriticalValues.lean#L74-L92)).

In the induction w552738 the case $d=0$ forces $\Delta=1$.
The choices are $f=X$, $`S=\{0\}`$ and $N=0$.
The divisibility assertion is then a divisibility by the polynomial one.
The coefficient and value estimates hold because $\gamma\ge1$.
For the successor stage write the degree bound as $d+1$.
If $\deg\Delta<d+1$, apply the induction hypothesis directly at $d$.
Enlarge the bounds on the cardinality, factorial and coefficients to those for $d+1$.
The source arithmetic uses

$$
d!\le (d+1)^{3d}
$$

and

$$
((d+2)d+1)(d+1)^{3d}
\le(d+2)^{3(d+1)}.
$$

The second inequality controls both the recursive case and the additional composition cost.
It follows by factoring the right side into $(d+2)^{3d}(d+2)^3$ and comparing the factors, as in the source.

If $\deg\Delta=d+1$, use the reduced polynomial $\Delta_1$ and its coefficient estimate.
Apply the induction hypothesis to $\Delta_1$, obtaining $f,S,N$.
Replace these data by

```math
f_{\mathrm{new}}=f\circ\Delta,\quad
S_{\mathrm{new}}=S\cup\{f(0)\},\quad
N_{\mathrm{new}}=N+1.
```

Composition preserves monicity and its degree is $(d+1)\deg f$.
This is positive and at most $(d+1)!$.
The new shift set is nonempty and has cardinality at most $d+2$.
For the divisibility, compose the inductive divisibility by $\Delta$.
Since $\Delta'$ divides $\Delta_1\circ\Delta$, the resulting product of powers is divisible by $\Delta'(f'\circ\Delta)$.
This is the derivative of $f\circ\Delta$.
Also $X$ divides $f-f(0)$, hence $\Delta$ divides $f\circ\Delta-f(0)$.
That factor belongs to the product indexed by $S_{\mathrm{new}}$.
Multiplying the two divisibilities gives precisely

$$
\Delta(f_{\mathrm{new}})'\mid
\left(\prod_{a\in S_{\mathrm{new}}}(f_{\mathrm{new}}-a)\right)^{N+1}.
$$

For the coefficient estimate, the new bound on $\Delta_1$ is $\gamma^{(d+2)d}$.
The induction hypothesis bounds the members of $S$ and coefficients of $f$ by

$$
\gamma^{(d+2)d(d+1)^{3d}}.
$$

The extra value $f(0)$ satisfies that same coefficient bound.
The composition estimate for $f\circ\Delta$ adds at most $\deg f\le d!$ to the exponent.
The two arithmetic inequalities above bound the resulting exponent by $(d+2)^{3(d+1)}$.
The same enlarged bound covers all of the new shift set.
This completes the induction and proves the coefficient estimate and divisibility simultaneously.
In particular the degree bound uses the factorial, whereas the coefficient bound uses the distinct exponent $(d+1)^{3d}$ for the original degree parameter $d$.
In the assembly w612241, characteristic zero follows from the scalar embedding of $`k`$ into $F$.
A valuation over $`k`$ contains all inverse natural scalars, so the coefficient estimate applies.
The assembly simply joins the two separate bounds for $S$ and $f$ into the union $S\cup\operatorname{range}(\operatorname{coeff} f)$ required by w416029.

### Height estimates used in the successor construction

The main dimension step is v537254 in [P.M64167 97–275](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M64167.lean#L97-L275) ([reading 103–281](../../Edition/P/UniformPoints/V/ValuationHeightsAndApproximation.lean#L103-L281)).
Before it the source establishes the auxiliary predicate w732326, denoted $H(z,m,a)$ here.
It is $v_O(a)\le H_z(O)^m$ for every valuation over $`k`$.
Monotonicity follows from $H_z\ge1$.
For the difference of two elements with a common multiplier, the ultrametric inequality bounds the scaled difference with the same exponent.
For products add exponents and for powers multiply the exponent by the natural power.
The coordinate bound is the exponent-one case.
For a polynomial $q$ over $`k`$, expand its evaluation into monomials.
The coefficient has value at most one and every coordinate value is at most $H_z$.
For an exponent vector in the support, its exponent sum is at most the total degree of $q$.
Thus $H(z,\deg q,q(z))$ holds.
This proves the height rules in [P.M64167 12–33](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M64167.lean#L12-L33) ([reading 18–39](../../Edition/P/UniformPoints/V/ValuationHeightsAndApproximation.lean#L18-L39)).

The scalar-extension lemma w732326.up in [P.M64167 35–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M64167.lean#L35-L49) ([reading 41–55](../../Edition/P/UniformPoints/V/ValuationHeightsAndApproximation.lean#L41-L55)) assumes the images of the old tuple $y$ are among the new coordinates $z$.
A valuation over $`k`$ in the larger field restricts to one over $`k`$ in the smaller field.
Choose an element of $`\{1\}\cup\operatorname{range}(y)`$ attaining the old height, using the finite-maximum theorem w549013.
The old bound expresses $a$ as that element to the $`m`$th power times an integral factor in the restricted valuation ring.
After mapping to the larger field, the factor is still integral.
The chosen coordinate or one has value at most the new height.
This transfers $H(y,m,a)$ to $H(z,m,j(a))$.
The proof avoids identifying the value groups of the two valuations.

The polynomial-lifting lemmas in [P.M64167 51–76](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M64167.lean#L51-L76) ([reading 57–82](../../Edition/P/UniformPoints/V/ValuationHeightsAndApproximation.lean#L57-L82)) concern a valuation subring $O$ of a field.
A polynomial over the field lifts to $O[X]$ exactly when every coefficient lies in $O$.
For a constant polynomial this is immediate from membership of the constant.
Evaluation of any lifted polynomial at an integral point has value at most one.
A root of a monic lifted polynomial is integral, by the integral closedness of the valuation ring.
The last lemma w115725 strengthens the evaluation estimate for a divisor.
Assume $g\mid G$, both polynomials lift to the ring, the leading coefficient of $g$ has value one, and $x\in O$.
If $v_O(G(x))=1$, then $v_O(g(x))=1$.
Normalize $g$ by its unit leading coefficient to a monic polynomial with integral coefficients.
Lift this monic polynomial and the polynomial $G$ to the ring.
Monic division transfers the divisibility to the lifts; the unit scalar used to normalize $g$ does not affect divisibility over the field.
Evaluating the product factorization at $x$ expresses the unit $G(x)$ as a product of integral factors.
Both factors therefore have value one.
Undoing the normalization, whose scalar has value one, proves the assertion for $g$.
The leading-coefficient hypothesis is essential for this use of monic division over the valuation ring.

Finally w204939 is the singleton characterization of the scaled-height predicate in terms of $H$:

$$
D_b(z,m,[w])\iff
\exists\phi\ne0:\ H(z,m,\phi)\ \land\ H(z,m,\phi w).
$$

The forward implication uses the two parts of the height maximum.
In the reverse implication the maximum for a singleton is attained either by one or by the coordinate itself.
Use the corresponding one of the two assumed bounds.
This is [P.M64167 87–95](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M64167.lean#L87-L95) ([reading 93–101](../../Edition/P/UniformPoints/V/ValuationHeightsAndApproximation.lean#L93-L101)), and it is used when the same leading-coefficient multiplier controls several of the prospective chart generators.

### Constructing the successor field and the lower-dimensional chart data

For v537254 let the original basis be $(z_0,z_1,\ldots,z_n)$ over $`k`$.
The field $F$ is supplied with a basis $y$ whose images are the last $n$ coordinates and generate $F/k$.
The first coordinate $z_0$ is transcendental over $F$.
The extension $K/k$ is finitely generated.
Let $`p`$ be a nonzero polynomial over $`k`$ in the $n+1$ variables with total degree at most $d$, with $d\ge2$ and $n\le d$.
It has the property that at every valuation over $`k`$ containing the basis, unit value of $p(z)$ implies the derivation-preservation criterion on $k(z)$ and unit values of $T$.
The lower-dimensional chart input is w123946$`(n,S_0,B)`$, where

$$
S_0\ge(d+1)^{3d+2}.
$$

Here $S_0$ denotes the numerical size parameter, to distinguish it from the finite shift set below.
The objective is a family with cardinality and singleton height exponent at most $(B+S_0)^2$.

Separate the first variable of $`p`$ to obtain a polynomial $P\in F[X]$.
The map first uses the polynomial equivalence for the first variable and then evaluates the remaining variables at $y$.
Composition of that map with evaluation at $z_0$ equals evaluation at $z$.
The equality is checked on the first variable and on each successor variable.
The natural degree of $P$ is at most $d$.
Its coefficient $P_i$ is the evaluation at $y$ of the $`i`$th coefficient polynomial in the separated-variable expression.
The total degree of that coefficient polynomial plus $`i`$ is at most the total degree of $`p`$ when the coefficient polynomial is nonzero.
For a zero coefficient polynomial the degree bound is automatic.
Therefore all coefficients satisfy $H(y,d,P_i)$.
The polynomial $P$ is nonzero since otherwise $p(z)$ would vanish, contradicting algebraic independence and $p\ne0$.
Write $c$ for its leading coefficient.
Then $c\ne0$ and $H(y,d,c)$.
The polynomial $Pc^{-1}$, written as $P\cdot C(c^{-1})$, is monic of degree at most $d$.

Apply w416029 to this monic polynomial.
Obtain a monic positive-degree $f\in F[X]$ of degree at most $d!$, a nonempty shift set $A\subset F$ of size at most $d+1$, and an exponent $N$.
The divisibility says

$$
Pc^{-1}f'\mid\left(\prod_{a\in A}(f-a)\right)^N.
$$

Put $u=(d+1)^{3d}$.
The source uses the numerical comparisons

$$
d!\le u,\quad d\le u,\quad (d+1)^6\le S_0,\quad
2(du+u)\le S_0,
$$

and

$$
(d+1)+(d+1)^2+1\le(d+1)^3\le S_0.
$$

They follow from $d\ge2$ and the lower bound on $S_0$; they are recorded before applying the lower-dimensional hypothesis.
The powers of the leading coefficient are nonzero because $c\ne0$.
For every valuation of $F$ over $`k`$ the coefficients of $Pc^{-1}$ have value at most

$$
\gamma=H_y(O)^d/v_O(c).
$$

Since $H(y,d,c)$, one has $\gamma\ge1$.
Apply the coefficient part of w416029 with this value $\gamma$.
For each $a\in A\cup\operatorname{range}(\operatorname{coeff} f)$ it gives

$$
v_O(a)\le\gamma^u.
$$

After multiplying by the positive factor $v_O(c)^u$, this is exactly $H(y,du,c^u a)$.
The multiplier $c^u$ itself satisfies $H(y,du,c^u)$.
For any element $w$ satisfying $H(y,du+u,c^u w)$ the singleton characterization and monotonicity therefore give

$$
D_b(y,S_0,[w]).
$$

This is the common-multiplier estimate used for both the old test set and the later shifts.

The tuple $y$ is algebraically independent by the independence of the last $n$ coordinates of $z$ and the injective scalar map.
Since $y$ generates $F$, it is also a transcendence basis over $`k`$.
For the lower-dimensional presentation take primitive generator $1$ and test set

```math
T_0=\{c\}\cup\{y_i:i\in\operatorname{Fin}(n)\}
\cup\{a-a':a,a'\in A,\ a\ne a'\}.
```

Each of its elements is nonzero: this holds for $c$, for independent basis coordinates, and for differences of distinct shifts.
The cardinality is at most $1+n+|A|(|A|-1)$.
Using the numerical comparisons this is at most $S_0$.
The field generated by $1,y$ is $F$ and its degree over $k(y)$ is one.
The singleton bounds for the presentation are checked with the multiplier $c^u$.
For the primitive generator $1$ only the multiplier estimate is needed.
For $c$ multiply that estimate by $H(y,d,c)$ and use $d\le u$.
For a coordinate $y_i$ multiply by the exponent-one coordinate estimate.
For a difference of two distinct shifts use the scaled subtraction rule with the bounds on $c^u a$ and $c^u a'$.
Each resulting exponent is at most $du+u$.
Thus the presentation satisfies every clause of w811387 with parameter $S_0$.
Apply the lower-dimensional hypothesis to obtain $\Xi\subset F$ with $|\Xi|\le B$, singleton bounds with exponent $B$, and the chart-family condition for $T_0$.
This completes the first stage of the successor construction in [P.M64167 105–162](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M64167.lean#L105-L162) ([reading 111–168](../../Edition/P/UniformPoints/V/ValuationHeightsAndApproximation.lean#L111-L168)).
The input set does not include differences with equal shifts, because the lower-dimensional hypothesis requires nonzero elements of its test set.

### Applying the two extension theorems

Put $t=f(z_0)\in K$.
It is transcendental over $F$ since $z_0$ is transcendental and $f$ is nonconstant.
Apply the rational-extension chart theorem w928547 to the field $F(t)$ with generator $t$ and the shifts $A$.
The differences of distinct shifts belong to $T_0$, as required by that theorem.
The new family is given by the quotients from $`\{1\}\cup\Xi`$ and the corresponding finite set $G$ of shifts and differences in $F(t)$.
It controls the enlarged unit-test set consisting of the images of $T_0$ and the elements $t-a$ for $a\in A$.

Now pass from $F(t)$ to $K$.
Over $F(t)$ the polynomial $f-C(t)$ is monic, because $f$ has positive degree.
In the source it is written as $f.map-C(\operatorname{AdjoinSimple.gen}(F,t))$.
It vanishes at $z_0$ by the definition of $t$.
Consequently $z_0$ is algebraic over $F(t)$.
All other basis coordinates already lie in the image of $F$.
The field $K$ is algebraic over the field generated by the entire basis over $`k`$.
The tower argument therefore gives algebraicity of $K/F(t)$.
Finite generation of $K/k$ implies finite generation over $F(t)$, so this algebraic extension is finite.
The proof establishes this before invoking the algebraic chart-extension theorem.
See [P.M64167 163–188](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M64167.lean#L163-L188) ([reading 169–194](../../Edition/P/UniformPoints/V/ValuationHeightsAndApproximation.lean#L169-L194)).

To verify the remaining premise of that theorem, fix a valuation subring $O$ of $K$ over $`k`$ where all elements of the enlarged unit-test set have unit value.
In particular $c$ and every image of $y_i$ are units.
The images of all $a\in A$ satisfy $t-a$ of value one.
As the $y_i$ are integral, their image tuple has height one at $O$.
The transfer lemma for $H$ and the bound on $c^u a$ then imply that the images of all members of $A$ and all coefficients of $f$ are integral at $O$.
Indeed $v_O(c)=1$, so the multiplier has value one and can be removed from those bounds.
The shift set $A$ is nonempty.
Choose any $a\in A$; since $t-a$ and $a$ are integral, $t$ is integral.
It follows that the coefficients of the monic polynomial $f-t$ are integral.
It vanishes at $z_0$, so the monic-root lemma gives $z_0\in O$.
This supplies integrality of every coordinate of the original basis $z$.

The polynomial

$$
Q=\left(\prod_{a\in A}(f-a)\right)^N
$$

also has integral coefficients.
At $z_0$ each factor has value one, hence $v_O(Q(z_0))=1$, including when $N=0$.
By the earlier divisor lemma, every polynomial divisor $g$ of $Pc^{-1}f'$ with integral coefficients and unit leading coefficient has unit value at $z_0$.
The divisibility into $Q$ is exactly the one supplied by w416029.
For $P$, its coefficients have the unscaled height bound $d$ and hence are integral at this place.
Its leading coefficient is $c$, which is a unit.
It divides $Pc^{-1}f'$ over the field.
Therefore $P(z_0)$ is a unit.
The evaluation identity gives $p(z)=P(z_0)$.
The hypothesis on $`p`$ can now be applied: it supplies the derivation-preservation criterion on $k(z)$ and the unit condition for all members of $T$.
No assertion about the values of $`p`$ at arbitrary places lacking the unit tests is made.

The derivative of the monic polynomial $f-t$ is the image of $f'$.
It too has integral coefficients: its coefficients are those of $f$ multiplied by natural integers.
Its leading coefficient is the positive natural degree of $f$, because $f$ is monic.
Characteristic zero and the valuation being over $`k`$ imply that this natural integer and its inverse are integral, so its valuation is one.
Thus the divisor argument applied to $f'$ gives unit derivative value at $z_0$.
The monic relation $f-t$, its integral coefficients and the unit derivative form the supplied étale chart for adjoining $z_0$ over $F(t)$.
The derivation-preservation input eta therefore extends preservation from the image of $F(t)$ to the elements of the simple extension by $z_0$.
That field contains the image of every original basis coordinate and therefore $k(z)$.
The preservation criterion obtained from $p(z)$ extends it further to all of the valuation ring.
Together with unit value on $T$, this is the precise premise required for w696546.
Thus the finite algebraic extension transfers the rational-extension chart family to $K$ without adjoining extra coordinates to that family.
These unit and integrality checks are [P.M64167 188–230](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M64167.lean#L188-L230) ([reading 194–236](../../Edition/P/UniformPoints/V/ValuationHeightsAndApproximation.lean#L194-L236)).
The proof is sensitive to both the nonemptiness of the shift set and the unit leading coefficient of each divisor.

### The cardinality and height of the final chart family

In $K$ define

```math
G=\{1\}\cup\{t-j(a):a\in A\}
\cup\{j(a-a'):a,a'\in A\},
```

where $j:F\hookrightarrow K$ is the scalar embedding.
Unlike $T_0$, the last set now permits equal shifts, so it may contain zero.
The cardinality satisfies

$$
|G|\le1+|A|+|A|^2
\le(d+1)^3.
$$

This estimate counts the larger family, not just the members selected at any one valuation.
The source now transfers the coefficient and shift bounds with multiplier $j(c^u)$ from $y$ to $z$.
It obtains $H(z,du,j(c^u)j(a))$ for each shift and coefficient $a$.
For $t=f(z_0)$ use the finite polynomial expansion.
For a coefficient with index $`i`$, multiply its scaled bound by the power bound $H(z,i,z_0^i)$.
Every index in the expansion is at most $\deg f\le u$.
Therefore the scaled summand has exponent at most $du+u$.
The ultrametric inequality gives $H(z,du+u,j(c^u)t)$.
The same exponent bounds $j(c^u)(t-j(a))$ by scaled subtraction.
For a difference $j(a-a')$ use the two transferred scaled bounds and the subtraction rule.
The element $1$ is bounded using the multiplier bound itself.
Hence every member $g\in G$ satisfies

$$
D_b(z,du+u,[g]).
$$

The multiplier is the same nonzero $j(c^u)$ for all these estimates.

Define the final family as the image of the finite product

```math
(\{1\}\cup\Xi)\times G\times G
```

under $(\xi,p,q)\mapsto j(\xi)p/q$.
For the cardinality use $`|\{1\}\cup\Xi|\le B+1`$ and $|G|^2\le(d+1)^6\le S_0$.
Thus

$$
|\Xi_{\mathrm{new}}|\le(B+1)S_0\le(B+S_0)^2.
$$

The last comparison uses $S_0\ge1$.
Duplicates in the image can only decrease the cardinality.
For the height bound, a member $\xi=1$ has singleton bound $B$ after mapping to $K$, with multiplier one.
For $\xi\in\Xi$ the old height bound transfers by the singleton characterization, using the images of the old multiplier and the old coordinates.
Thus each possible first factor $j(\xi)$ has singleton exponent $B$.
The multiplication and division rules then give the exponent

$$
B+2(du+u)
$$

for $j(\xi)p/q$, valid even for a zero formal denominator by the zero-denominator case of the height rule.
The numerical bound on $S_0$ makes this at most $B+S_0$.
Monotonicity gives the required exponent $(B+S_0)^2$.
The unit-test proof did not depend on any arbitrary quotient with zero denominator: the actual selected ratios in the rational chart proof have nonzero denominators.
It is harmless for the larger finite image to contain other formal quotients.

For coverage, take the chart provided after the two field extensions at any selected $O$.
Each element of its finite integral set is an image of one of the quotient expressions produced over $F(t)$.
The images of one, the shifts $t-a$, and the pairwise differences are all in the displayed $G$.
Mapping the quotient expression commutes with division and multiplication.
Therefore the selected finite set is contained in $\Xi_{\mathrm{new}}$.
The selected $`\beta`$, basis and derivations already satisfy the chart predicate from the extension theorems.
This proves the full w123946 conclusion for the successor field, with both requested bounds on the same family.
The final estimates and image comparison are [P.M64167 231–275](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M64167.lean#L231-L275) ([reading 237–281](../../Edition/P/UniformPoints/V/ValuationHeightsAndApproximation.lean#L237-L281)).

### The parameter enlargement and the dimension-zero case

To apply v537254 to a presentation of size $s$ in dimension $n+1$, the source first invokes w364452.
This is the polynomial criterion assembled by w231040 in [P.M97382 8–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M97382.lean#L8-L22) ([reading 13–27](../../Edition/P/UniformPoints/D/DerivationExtensionAssembly.lean#L13-L27)) by applying v044035 at [P.M82018 137–137](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L137-L137), which is discussed later in this guide.
The generated field over $k(z)$ is the simple extension by $\theta$.
The algebraicity of $\theta$ and the generation hypothesis give the finite-dimensional premise for that polynomial criterion.
The singleton scaled-height bounds supply precisely the two unscaled bounds on a multiplier and on its product with a test element.
Thus the criterion gives a nonzero exceptional polynomial of degree at most $(s+2)^4$ with the required unit test.
No new derivation-extension theorem is substituted at this step.

The arithmetic lemma v952775 in [P.M64167 79–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M64167.lean#L79-L85) ([reading 85–91](../../Edition/P/UniformPoints/V/ValuationHeightsAndApproximation.lean#L85-L91)) is used with $x=s+2\ge2$.
It proves

$$
x\le x^4,\qquad
(x^4+1)^{3x^4+2}\le x^{x^9}.
$$

The second inequality uses $x^4+1\le x^5$ and the exponent comparison $5(3x^4+2)\le x^9$ for $x\ge2$.
Choose $d=(s+2)^4$ and $S_0=(s+2)^{(s+2)^9}$.
The hypotheses $n\le d$ and $d\ge2$ follow from the original presentation size.
The field $F$ is the intermediate field generated by the successor coordinates of $z$.
The corresponding tuple $y$ consists of those coordinates viewed as elements of $F$.
Its images are exactly the successor coordinates, and it generates $F$.
Independence of the original basis implies that $z_0$ is transcendental over this field: the other coordinates do not include index zero.
Finite generation follows from the original presentation by $\theta,z$.
These are the premises of v537254.
Applying it proves the claimed successor rule w583614 in [P.M64167 277–285](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M64167.lean#L277-L285) ([reading 283–291](../../Edition/P/UniformPoints/V/ValuationHeightsAndApproximation.lean#L283-L291)).

The dimension induction in [P.M63047 11–100](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63047.lean#L11-L100) ([reading 16–105](../../Edition/P/UniformPoints/F/FlagWeightBoundsByDimensionInduction.lean#L16-L105)) begins with three elementary facts.
An element integral over $`k`$ lies in any valuation subring over $`k`$, since the monic relation maps to that ring and the ring is integrally closed.
If $K/k$ is algebraic, a nonzero element and its inverse are both integral over $`k`$.
They both lie in the valuation ring, so the element is a unit and its valuation is one.
An empty transcendence basis forces $K/k$ to be algebraic.
These establish w410477, w171540 and w907990.
The source also records $H_z\ge1$ and exponent monotonicity for the scaled-height bound.
It follows that w123946$`(n,s,B)`$ is monotone in $B$: retain the same $\Xi$, enlarge its cardinality bound and enlarge the exponent of each member.
When $s<n$, w123946 is vacuous because the hypothesis of a presentation requires $n\le s$.
These are w619839 and w085911.

For the base w760329 let $n=0$ and $B\ge1$.
The empty basis implies algebraicity of $K/k$.
Choose $`\Xi=\{1\}`$.
Its cardinality is one.
For its only singleton height bound use multiplier one; the height of the singleton $1$ is one and the height of the empty tuple is at least one.
For every valuation over $`k`$, choose $`A=\{1\}`$, $\beta=1$ and the empty coordinate tuple.
These are integral and $A$ is contained in $\Xi$.
Every member of $T$ is nonzero by the presentation hypothesis, so each is a unit by algebraicity.
The basis and derivation data have empty index type.
Finite generation of the field is supplied by the primitive generator $\theta$ in the original presentation.
Thus the required frame condition is satisfied with that finite generation and the empty basis, and the coordinatewise conditions are vacuous.
This constructs the full chart datum in dimension zero, not just its size bound.

The recursive bound w403376 in [P.M63047 90–100](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63047.lean#L90-L100) ([reading 95–105](../../Edition/P/UniformPoints/F/FlagWeightBoundsByDimensionInduction.lean#L95-L105)) is

$$
w123946(n,s,w199358(6,5n+1,s)).
$$

Here the notation is the original indexed growth function, not an ordinary power.
The base uses its lower bound by one.
At the successor stage let $S_0=(s+2)^{(s+2)^9}$.
The induction hypothesis at this enlarged argument gives a chart family bounded by $w199358(6,5n+1,S_0)$.
The successor theorem then gives a bound

$$
\bigl(w199358(6,5n+1,S_0)+S_0\bigr)^2.
$$

The source places $S_0$ in growth class w488775 at level six and index three, using the addition and power rules for that class.
The composition rule consequently puts the recursive term in index $5n+1+3$ at level six.
The addition and multiplication rules bound the square of the sum at the index $5(n+1)+1$.
Monotonicity in the final chart bound completes the inductive step.
The index increment is five; it accounts for the enlarged input and the two final arithmetic operations.
This retains the source's indexed control computation rather than replacing it with an unverified asymptotic estimate.

The final wrapper w147498 in [P.M30153 9–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30153.lean#L9-L16) ([reading 14–21](../../Edition/P/UniformPoints/U/UniformFlagWeightBoundAssembly.lean#L14-L21)) chooses the uniform function $s\mapsto w199358(6,5s+1,s)$.
Its growth-class calculation compares this function with $E(100,s)$ as required by w850611 at index one in [P.M33989 15–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M33989.lean#L15-L15).
For $n\le s$, the bound just proved in dimension $n$ is at most this chosen bound by the indexed monotonicity theorem.
Use w619839 to enlarge the cardinality and height bound of the existing chart family.
For $n>s$ the presentation is impossible and the conclusion follows from w085911.
This gives one function of $s$ valid for every dimension $n$.
The assembly [P.M61970 19–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61970.lean#L19-L28) ([reading 25–34](../../Edition/P/UniformPoints/A/AuxiliaryInputAssembly.lean#L25-L34)) combines the height rules, the adapted-place test, local cancellation, the two field-extension chart theorems, the critical-value polynomial theorem and the exceptional-polynomial theorem in exactly this order of dependencies.
It then applies the successor construction and its dimension recursion to obtain w108480.
This is the finite chart-family theorem used in the finite valuation tests below; those tests use its existence conclusion without needing to repeat the critical-value construction.

### How the field-bound statements are discharged (P.M44144)

P.M44144 consists of thirty-three one-line theorems in the namespace `UniformPoints2.Top`, [P.M44144 36–68](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M44144.lean#L36-L68) ([reading 41–73](../../Edition/P/UniformPoints/E/ExplicitPointBoundAssembly.lean#L41-L73)). Line numbers in this subsection are archive lines unless marked as reading lines. Lines 36–67 each prove one proposition of the namespace `UniformPoints2.W`. All but one are statements of P.M33989 at archive lines 35–97; the exception is `IrreducibleCoverFromFramework`, defined at [P.M58522 7](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M58522.lean#L7) ([reading 12](../../Edition/P/UniformPoints/I/ImportedIrreducibleCoverImplication.lean#L12)). Line 68 proves the explicit-constants statement `UniformPoints2.UniformGenerationBound`. The last column lists the lemma used in each proof and the earlier lines or outside inputs it uses. Lines 37–46 repeat the assembly [P.M61970 19–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61970.lean#L19-L28) ([reading 25–34](../../Edition/P/UniformPoints/A/AuxiliaryInputAssembly.lean#L25-L34)) described above term for term, under new theorem names. Lines 48–49 likewise repeat P.M61970 29–30.

| Line | Theorem | Proves | Through |
| --- | --- | --- | --- |
| 36 | `computable_level_from_growth` | `computableLevelFromGrowth` | `computable_bound_of_box_estimates`, [P.M71097 7–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71097.lean#L7-L21) ([reading 12–26](../../Edition/P/UniformPoints/B/BoxDescentBoundAssembly.lean#L12-L26)), from twelve outside inputs |
| 37 | `height_domination_rules` | `HeightDominationRules` | `uniform_height_bound_rules`, [P.M33070 7–10](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M33070.lean#L7-L10) ([reading 12–15](../../Edition/P/UniformPoints/U/UniformHeightBoundRules.lean#L12-L15)) |
| 38 | `support_from_adapted_valuations` | `SupportFromAdaptedValuations` | `TranscendencePlaces.W.support_of_place_avoidance`, [P.M10651 75–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M10651.lean#L75-L85) ([reading 81–91](../../Edition/P/UniformPoints/T/TranscendenceBasisPlaceSelection.lean#L81-L91)) |
| 39 | `valuation_cancellation` | `ValuationCancellation` | `valuation_cancellation_of_adapted_basis`, [P.M70638 7–9](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70638.lean#L7-L9) ([reading 12–14](../../Edition/P/UniformPoints/B/BoundedProjectorRealizationAssembly.lean#L12-L14)), from three outside inputs |
| 40 | `local_approximation_estimates` | `LocalApproximationEstimates` | `supported_log_derivative_bounds`, [P.M75970 35–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75970.lean#L35-L54) ([reading 40–59](../../Edition/P/UniformPoints/S/SupportedSubalgebraAndDerivativeBounds.lean#L40-L59)), from lines 38, 39 and one outside input |
| 41 | `approximable_family_rational_extension` | `ApproximableFamilyRationalExtension` | `approximable_family_of_transcendental_generator`, [P.M85737 123–170](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M85737.lean#L123-L170) ([reading 128–175](../../Edition/P/UniformPoints/C/ChartsForSimpleTranscendentalExtensions.lean#L128-L175)), from lines 38–40 and one outside input |
| 42 | `approximable_family_finite_extension` | `ApproximableFamilyFiniteExtension` | `approximable_family_of_finite_extension`, [P.M37722 46–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M37722.lean#L46-L79) ([reading 51–84](../../Edition/P/UniformPoints/R/RestrictionOfAlgebraicValuations.lean#L51-L84)), from lines 38–40 and two outside inputs |
| 43 | `monic_resolvent_bound` | `MonicResolventBound` | `imported_height_bound_criterion2`, [P.M24470 7–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24470.lean#L7-L15) ([reading 12–20](../../Edition/P/UniformPoints/P/PolynomialHeightCriterionAssembly.lean#L12-L20)) |
| 44 | `bounded_exceptional_polynomial` | `BoundedExceptionalPolynomial` | `bounded_exceptional_polynomial_of_degree_bound`, [P.M97382 8–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M97382.lean#L8-L22) ([reading 13–27](../../Edition/P/UniformPoints/D/DerivationExtensionAssembly.lean#L13-L27)), from two outside inputs |
| 45 | `approximation_bound_successor` | `ApproximationBoundSuccessor` | `approximation_of_height_criteria`, [P.M64167 277–285](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M64167.lean#L277-L285) ([reading 283–291](../../Edition/P/UniformPoints/V/ValuationHeightsAndApproximation.lean#L283-L291)), from lines 37, 41–44 and one outside input |
| 46 | `uniform_approximation_bound` | `UniformApproximationBound` | `uniform_flag_bound_of_step`, [P.M30153 9–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30153.lean#L9-L16) ([reading 14–21](../../Edition/P/UniformPoints/U/UniformFlagWeightBoundAssembly.lean#L14-L21)), from line 45 |
| 47 | `relation_degree_from_section_growth` | `RelationDegreeFromSectionGrowth` | `relation_degree_of_section_growth`, [P.M01637 8–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M01637.lean#L8-L23) ([reading 13–28](../../Edition/P/UniformPoints/R/RelationDegreeBoundProof.lean#L13-L28)), from one outside input |
| 48 | `adapted_valuation_estimates` | `AdaptedValuationEstimates` | `adapted_valuation_count_and_bounds`, [P.M98788 7–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M98788.lean#L7-L44) ([reading 12–49](../../Edition/P/UniformPoints/C/CoordinateValuationBoundAssembly.lean#L12-L49)), from four outside inputs |
| 49 | `jacobian_or_power_ratio_basis` | `JacobianOrPowerRatioBasis` | `JacobianValuationBounds.W.log2`, [P.M14640 7–8](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M14640.lean#L7-L8) ([reading 12–13](../../Edition/P/UniformPoints/V/ValuationAndQuotientInputAssembly.lean#L12-L13)), from three outside inputs |
| 50 | `restricted_valuation_criterion` | `RestrictedValuationCriterion` | `transcendence_heights_main`, [P.M30181 8–70](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30181.lean#L8-L70) ([reading 13–75](../../Edition/P/UniformPoints/T/TranscendenceHeightsAssembly.lean#L13-L75)), from lines 38, 40, 48, 49 and four outside inputs |
| 51 | `bounded_admissible_extension` | `BoundedAdmissibleExtension` | `chart_bound_of_height_inputs`, [P.M52728 12–39](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M52728.lean#L12-L39) ([reading 17–44](../../Edition/P/UniformPoints/S/SubsetProductChartSizeBound.lean#L17-L44)), from lines 37, 50 and one outside input |
| 52 | `primitive_specializations_definable` | `primitiveSpecializationsDefinable` | `primitive_specializations_definable_of_line_criterion`, [P.M53501 9–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53501.lean#L9-L79) ([reading 14–84](../../Edition/P/UniformPoints/E/ExplicitPolynomialFactorProjection.lean#L14-L84)), from one outside input |
| 53 | `irreducible_cover_from_framework` | `IrreducibleCoverFromFramework` | `uniform_points_of_context_capacity`, [P.M12089 5–6](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M12089.lean#L5-L6) ([reading 10–11](../../Edition/P/AdditionalResults/U/UniformPointContextCapacityBound.lean#L10-L11)) |
| 54 | `bounded_irreducible_cover` | `BoundedIrreducibleCover` | line 53 applied to one outside input |
| 55 | `uniform_relation_degree_for_ratios` | `UniformRelationDegreeForRatios` | `Relations3.W.rel`, [P.M35610 21–27](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M35610.lean#L21-L27) ([reading 26–32](../../Edition/P/UniformPoints/N/NumeratorDegreeBoundGrowth.lean#L26-L32)) |
| 56 | `bounded_representatives` | `boundedRepresentatives` | `localPairing`, [P.M09791 9–13](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09791.lean#L9-L13) ([reading 14–18](../../Edition/P/UniformPoints/B/BoundedChannelRepresentatives.lean#L14-L18)), from lines 54, 55 and two outside inputs |
| 57 | `bounded_vector_comparison` | `boundedVectorComparison` | `vertexProduct`, [P.M87566 15–68](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87566.lean#L15-L68) ([reading 20–73](../../Edition/P/UniformPoints/U/UniformPairwiseValuationComparison.lean#L20-L73)), from lines 52, 56 and six outside inputs |
| 58 | `uniform_quotient_denominator_bound_of_polynomial_reduction` | `UniformQuotientDenominatorBound` | `uniform_quotient_denominator_bound`, [P.M45815 7–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45815.lean#L7-L16) ([reading 12–21](../../Edition/P/UniformPoints/I/IndependentGrowthFunctionEstimate.lean#L12-L21)), from one outside input |
| 59 | `iterated_section_improvement` | `iteratedSectionImprovement` | `iterated_improvement_of_valuation_estimates`, [P.M54768 14–113](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M54768.lean#L14-L113) ([reading 19–118](../../Edition/P/UniformPoints/E/ExplicitLocalSectionAlternative.lean#L19-L118)), from lines 48, 58 and seven outside inputs |
| 60 | `sections_in_bounded_span` | `sectionsInBoundedSpan` | `bounded_common_section_denominator`, [P.M92235 12–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M92235.lean#L12-L16) ([reading 17–21](../../Edition/P/UniformPoints/E/ExplicitSectionDenominatorBound.lean#L17-L21)), from three outside inputs |
| 61 | `bounded_section_span` | `boundedSectionSpan` | `GradedDimensionBounds.W.copyIndex`, [P.M37288 18–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M37288.lean#L18-L60) ([reading 23–65](../../Edition/P/UniformPoints/E/ExplicitGradedGrowthAssembly.lean#L23-L65)), from lines 58, 60 and three outside inputs |
| 62 | `integral_functions_algebraic` | `integralFunctionsAlgebraic` | `integral_functions_algebraic_of_valuation_estimates`, [P.M48167 12–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M48167.lean#L12-L49) ([reading 18–55](../../Edition/P/UniformPoints/R/RelativeRankWiringAssembly.lean#L18-L55)), from line 48 and three outside inputs |
| 63 | `uniform_level_bound` | `uniformLevelBound` | `BoxDescent.W.embedded_level_bound_of_bounded_vector_comparison`, [P.M95862 106–117](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M95862.lean#L106-L117) ([reading 111–122](../../Edition/P/UniformPoints/E/EmbeddedCoordinateLevelBounds.lean#L111-L122)), from lines 48, 57, 59, 61, 62 and two outside inputs |
| 64 | `complex_level_bound` | `complexLevelBound` | `height_domination_assembly`, [P.M85208 64–92](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M85208.lean#L64-L92) ([reading 69–97](../../Edition/P/UniformPoints/C/ComplexCoordinateBoundReduction.lean#L69-L97)), from lines 37, 46, 47, 51 and 63 |
| 65 | `general_field_level_bound` | `generalFieldLevelBound` | `general_field_level_bound_of_complex`, [P.M21013 9–35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M21013.lean#L9-L35) ([reading 14–40](../../Edition/P/UniformPoints/E/ExtendedHeightComparisonAssembly.lean#L14-L40)), from line 64 and five outside inputs |
| 66 | `field_results` | `ExplicitGeneralTypeLevelRecursion` | `exponent_arith_bound`, [P.M20565 19–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M20565.lean#L19-L55) ([reading 24–60](../../Edition/P/UniformPoints/A/AckermannBoundedFieldInduction.lean#L24-L60)), from lines 36, 65 and three outside inputs |
| 67 | `explicit_constants_of_field_results` | `uniformFromCore` | `AckermannRecursionBounds.W.top`, [P.M86168 12–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86168.lean#L12-L46) ([reading 17–51](../../Edition/P/UniformPoints/U/UniformRecursionInputAssembly.lean#L17-L51)), from seven outside inputs |
| 68 | `explicit_constants_form` | `UniformPoints2.UniformGenerationBound` | line 67 applied to line 66 |

Lemma names are given relative to `UniformPoints2`; the bare names `log2`, `rel`, `top` and `copyIndex` occur in several namespaces.

Lines 37–46 build the uniform chart family. The adapted-place test (38) and local cancellation (39) give the local estimates (40). Lines 38–40 give the two field-extension chart theorems (41, 42). With the height rules (37), the critical-value bound (43) and the exceptional polynomial (44), they give the successor rule w583614 (45). Line 46 turns it into `UniformApproximationBound`, the conclusion w108480 of P.M61970. A second strand starts from the adapted estimates (48, 49). With lines 38 and 40 they give the valuation criterion (50). Line 50 and line 37 give the admissible-extension bound (51). A third strand bounds representatives. Line 54 applies the implication proved at line 53, and lines 54–55 give line 56. Lines 52 and 56 give the vector comparison (57). For the section bounds, line 59 uses lines 48 and 58, line 61 uses lines 58 and 60, and line 62 uses line 48. Lines 48, 57, 59, 61 and 62 give the level bound (63). Lines 37, 46, 47, 51 and 63 give the complex level bound (64). Line 65 moves it to finitely generated extensions of `Qbar`. Line 66 combines line 65 with line 36. Line 67 proves the implication `ExplicitGeneralTypeLevelRecursion → UniformGenerationBound` and uses none of the earlier lines. Line 68 applies it to line 66.

`ExplicitGeneralTypeLevelRecursion` asks for one $`f`$ with `f n m ≤ E (100 ^ 8) (n + m)`. For every $`n`$ and every $`m>0`$ with `GeneralTypeLogT d m` for all $`d<n`$, it requires `0 < f n m` and `GeneralTypeLogT n (f n m)`. The consumer `birational_ack_bound` at [P.M28944 6](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M28944.lean#L6) ([reading 11](../../Edition/P/Arithmetic/L/LogarithmicBoundsFromUniformPoints.lean#L11)) proves `Birational2 fun n => ack 9 (n + 1)` as `explicit_constants_form n _ le_rfl`; P.M28944 is treated in [Bombieri–Lang heights](../BombieriLangHeights.md#from-equations-in-project-04).

*Outside inputs.* The thirteen `UniformPoints2.Top` inputs are one-line theorems of P.M50321, and `fiber_ideal_and_subspace_bounds` is in P.M69090.

| Input | Proves | Location | Used at |
| --- | --- | --- | --- |
| `tow` | `UniformBounds2.box_gives_logT_and_growth` | [P.M50321 23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50321.lean#L23) ([reading 28](../../Edition/P/UniformPoints/S/SymplecticAndLocalPairingInputs.lean#L28)) | 36 |
| `gauss_lemma` | `UniformPoints2.gaussLemmaStatement` | [P.M50321 24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50321.lean#L24) ([reading 29](../../Edition/P/UniformPoints/S/SymplecticAndLocalPairingInputs.lean#L29)) | 57 |
| `degree_bound_from_valuations` | `degreeBoundFromValuations` | [P.M50321 25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50321.lean#L25) ([reading 30](../../Edition/P/UniformPoints/S/SymplecticAndLocalPairingInputs.lean#L30)) | 44 |
| `norm_coefficients_and_degree` | `normCoeffsAndDegree` | [P.M50321 26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50321.lean#L26) ([reading 31](../../Edition/P/UniformPoints/S/SymplecticAndLocalPairingInputs.lean#L31)) | 57 |
| `shared_channel_comparison` | `sharedChannelComparison` | [P.M50321 30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50321.lean#L30) ([reading 35](../../Edition/P/UniformPoints/S/SymplecticAndLocalPairingInputs.lean#L35)) | 57 |
| `height_noether_normalization` | `heightNoetherNormalization` | [P.M50321 31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50321.lean#L31) ([reading 36](../../Edition/P/UniformPoints/S/SymplecticAndLocalPairingInputs.lean#L36)) | 56, 57 |
| `linear_projection_specialization` | `linearProjectionSpecialization` | [P.M50321 32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50321.lean#L32) ([reading 37](../../Edition/P/UniformPoints/S/SymplecticAndLocalPairingInputs.lean#L37)) | 56 |
| `primitive_line_criterion` | `PrimitiveLineCriterion` | [P.M50321 33](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50321.lean#L33) ([reading 38](../../Edition/P/UniformPoints/S/SymplecticAndLocalPairingInputs.lean#L38)) | 52 |
| `norm_form_degree_bound` | `normFormDegreeBound` | [P.M50321 34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50321.lean#L34) ([reading 39](../../Edition/P/UniformPoints/S/SymplecticAndLocalPairingInputs.lean#L39)) | 57 |
| `chart_places_are_gauss` | `chartPlacesAreGauss` | [P.M50321 35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50321.lean#L35) ([reading 40](../../Edition/P/UniformPoints/S/SymplecticAndLocalPairingInputs.lean#L40)) | 57 |
| `chart_wronskian_properties` | `chartWronskianProperties` | [P.M50321 36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50321.lean#L36) ([reading 41](../../Edition/P/UniformPoints/S/SymplecticAndLocalPairingInputs.lean#L41)) | 59, 62 |
| `section_improvement_step` | `sectionImprovementStep` | [P.M50321 37](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50321.lean#L37) ([reading 42](../../Edition/P/UniformPoints/S/SymplecticAndLocalPairingInputs.lean#L42)) | 59 |
| `sections_imply_weighted_sections` | `sectionsImplyWeightedSections` | [P.M50321 38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50321.lean#L38) ([reading 43](../../Edition/P/UniformPoints/S/SymplecticAndLocalPairingInputs.lean#L43)) | 65 |
| `ImportedFramework.J.fiber_ideal_and_subspace_bounds` | `fiberIdealAndSubspaceBounds` | [P.M69090 39](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69090.lean#L39) ([reading 44](../../Edition/P/AdditionalResults/B/BoundedAlgebraConsequences.lean#L44)) | 54 |

Line 57 uses `UniformPoints2.Top.gauss_lemma`. The corresponding input in P.M23543 is `UniformBounds2.Top.basis_degree_of_algebraic_span`. The `UniformBounds2.Top` inputs are one-line theorems of P.M30292 and P.M40064.

| Input | Proves | Location | Used at |
| --- | --- | --- | --- |
| `analytic_frame_coordinates2` | `DualDerivationsAndJacobianChange` | [P.M30292 63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L63) ([reading 68](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L68)) | 36, 39–42, 48–50, 59–61, 65–67 |
| `adapted_basis_properties` | `adaptedBasisProperties` | [P.M30292 64](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L64) ([reading 69](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L69)) | 39, 42, 48–51, 59, 60, 62, 63 |
| `jacobian_bound_or_adapted_basis` | `jacobianBoundOrAdaptedBasis` | [P.M30292 65](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L65) ([reading 70](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L70)) | 50, 59 |
| `theta_coordinate_derivative_relations` | `derivationPreservationEtaleAdjoin` | [P.M30292 66](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L66) ([reading 71](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L71)) | 44, 45, 60 |
| `valuation_eq_prime_zpow` | `LocalSeparationAndMonogenicity` | [P.M30292 67](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L67) ([reading 72](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L72)) | 48 |
| `exists_weight_zero_quotient` | `DerivationIntegralityExtends` | [P.M30292 68](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L68) ([reading 73](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L73)) | 39, 48, 49, 59 |
| `dense_period_subspace_is_top3` | `GeneralTypeStableUnderBaseChange` | [P.M30292 72](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L72) ([reading 77](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L77)) | 36, 67 |
| `local_jacobian_bound_properties` | `localJacobianBoundProperties` | [P.M30292 74](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L74) ([reading 79](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L79)) | 50, 59, 61, 63 |
| `descent_vanishing` | `GeneralTypeDescends` | [P.M30292 81](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L81) ([reading 86](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L86)) | 67 |
| `twisted_tensor_addition_and_spans` | `BaseChangeProperties2` | [P.M30292 82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L82) ([reading 87](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L87)) | 65, 67 |
| `analytic_relation_propagation` | `TaylorExpansionProperties` | [P.M40064 34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40064.lean#L34) ([reading 40](../../Edition/P/AdditionalResults/U/UniformBoundsAndConditionalLangAssembly.lean#L40)) | 36 |
| `submodule_power_rank_growth` | `PowerDimensionGrowth` | [P.M40064 35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40064.lean#L35) ([reading 41](../../Edition/P/AdditionalResults/U/UniformBoundsAndConditionalLangAssembly.lean#L41)) | 36 |
| `order_set_box_criterion` | `ZetaTheory` | [P.M40064 36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40064.lean#L36) ([reading 42](../../Edition/P/AdditionalResults/U/UniformBoundsAndConditionalLangAssembly.lean#L42)) | 36 |
| `second_joint_condition3` | `VanishingOrderBounds` | [P.M40064 38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40064.lean#L38) ([reading 44](../../Edition/P/AdditionalResults/U/UniformBoundsAndConditionalLangAssembly.lean#L44)) | 36 |
| `bounded_specialization_exists` | `HighOrderVanishingDescent` | [P.M40064 40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40064.lean#L40) ([reading 46](../../Edition/P/AdditionalResults/U/UniformBoundsAndConditionalLangAssembly.lean#L46)) | 36 |
| `integer_matrix_modular_kernel_criterion` | `VanishingSeriesGenerateIdeal` | [P.M40064 41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40064.lean#L41) ([reading 47](../../Edition/P/AdditionalResults/U/UniformBoundsAndConditionalLangAssembly.lean#L47)) | 36 |
| `counting_bound_on_lift_image2` | `FilteredOrderCountingBound` | [P.M40064 42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40064.lean#L42) ([reading 48](../../Edition/P/AdditionalResults/U/UniformBoundsAndConditionalLangAssembly.lean#L48)) | 36 |
| `parity_restricted_expansion` | `BoxStabilityProperties` | [P.M40064 44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40064.lean#L44) ([reading 50](../../Edition/P/AdditionalResults/U/UniformBoundsAndConditionalLangAssembly.lean#L50)) | 36 |
| `graded_space_base_change` | `DerivationSpaceBaseChange` | [P.M40064 45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40064.lean#L45) ([reading 51](../../Edition/P/AdditionalResults/U/UniformBoundsAndConditionalLangAssembly.lean#L51)) | 65, 67 |
| `polynomial_reduction_properties` | `DerivationSpaceProperties` | [P.M40064 46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40064.lean#L46) ([reading 52](../../Edition/P/AdditionalResults/U/UniformBoundsAndConditionalLangAssembly.lean#L52)) | 36, 47, 58, 61, 62, 65–67 |
| `homogeneous_quotient_factorization` | `CubicResidualsSpan` | [P.M40064 54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40064.lean#L54) ([reading 60](../../Edition/P/AdditionalResults/U/UniformBoundsAndConditionalLangAssembly.lean#L60)) | 66, 67 |

*The explicit-constants statement (P.M71412).* `UniformGenerationBound` at [P.M71412 7–8](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71412.lean#L7-L8) ([reading 13–14](../../Edition/P/UniformPoints/E/ExplicitConstantsSectionGeneration.lean#L13-L14)) quantifies over $`n`$ and over $`m`$ with `m ≥ ack 9 (n + 1)`. It quantifies over fields $`k`$, $`K`$ with `CharZero k` and `Algebra k K`. Here `ack` is Mathlib's Ackermann function. It also quantifies over `z : Fin n → K` and `D : Fin n → Derivation k K K`. Its hypotheses are four. The first is `UniformBounds2.FinitenessOverClosure k K` ([P.M91941 10](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M91941.lean#L10) ([reading 16](../../Edition/P/AdditionalResults/G/GeneralTypeAndUniformPointBounds.lean#L16))): every element of $`K`$ algebraic over $`k`$ lies in `⊥`. The others are `GeneralType2 k K`, `IsTranscendenceBasis k z`, and `D i (z j)` forming the identity matrix. The conclusion is that `IntermediateField.adjoin k` of all quotients `g / g'` equals `⊤`, where both `Regular2 D m g` and `Regular2 D m g'` hold. Since `g / 0 = 0` in Lean, quotients with `g' = 0` only add $`0`$. By [P.M44114 11–13](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M44114.lean#L11-L13) ([reading 16–18](../../Edition/P/AdditionalResults/G/GeneralTypeForDynamicalModuli.lean#L16-L18)), `Regular2 D m g` concerns every valuation subring $`O`$ of $`K`$ that is a discrete valuation ring and contains the image of $`k`$. For each such $`O`$ there are `a : O` and `u : Fin n → O` with `g = a * (Matrix.of fun i j => D i (u j)).det ^ m`. `GeneralType2 k K` ([P.M44114 14–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M44114.lean#L14-L16) ([reading 19–21](../../Edition/P/AdditionalResults/G/GeneralTypeForDynamicalModuli.lean#L19-L21))) asks that `⊤` be finitely generated over $`k`$. It also asks for its own $`n,z,D`$, an $`m>0`$ and $`g\ne0`$ such that $`z`$ is a transcendence basis and `D i (z j)` is the identity matrix. Moreover `Regular2 D m g` and `Regular2 D m (g * z i)` must hold for every $`i`$. The definition binds these witnesses separately from the $`n,z,D,m`$ in the statement. The two transcendence bases have the same size.

A second definition `ImportedFramework.UniformGenerationBound` at [P.M57616 6](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M57616.lean#L6) ([reading 11](../../Edition/P/AdditionalResults/A/AckermannPeriodicityBound.lean#L11)) is `AckermannBounds4.UniformEventualPeriodicity fun σ => ack (20 * σ + 40) σ`. P.M44144 does not use it. Line 68 states its type as `UniformPoints2.UniformGenerationBound`. The name in `uniformFromCore` (P.M33989 97) is written inside `UniformPoints2.W`, where `ImportedFramework` is not opened, and P.M33989 imports P.M71412.

*Box estimates (P.M71097).* `computable_bound_of_box_estimates` takes eleven `UniformBounds2` propositions and `tow`. It sets $`a(n)=1+2\cdot2^n\cdot3n\cdot2\,\mathrm{growthConstant}(n)`$ and $`C(n,m)=(2a(n)+2+(2a(n)+2)mn+1+a(n))^{n+1}`$. The `Control` growth calculus gives `C n m ≤ E 100 (n + m)`. For the existence claim, a component of `DerivationSpaceProperties`, applied to the hypothesis `GeneralType2 k K`, supplies the index for `HasBoxAtLevel`. The hypotheses `w ≤ μ * b` and `b ^ n < finrank k (inWidth D w)` supply `HasLargeGrowth`. The proof then applies `exists_bounded_level_of_trdeg_lt` at [P.M30747 82–102](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30747.lean#L82-L102) ([reading 87–107](../../Edition/P/UniformPoints/B/BoxBoundsAndTranscendenceDescent.lean#L87-L107)) with `F = k`, `s = n + 1` and `d = n`. Its box hypothesis is `box_descent_bound` at [P.M30747 13–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30747.lean#L13-L48) ([reading 18–53](../../Edition/P/UniformPoints/B/BoxBoundsAndTranscendenceDescent.lean#L18-L53)). The equation `Algebra.trdeg k K = n` comes from the transcendence basis and `card σ = n`. The lemma's bound with `s = n + 1` is exactly `C n m * μ`.

*Polynomial relations for quotients of sections (P.M45815).* `uniform_quotient_denominator_bound` assumes `DerivationSpaceProperties` and chooses `a s = s * (s * (s + 1)) ^ s`. The `Control` calculus bounds it by `E (100 ^ 1) s`. The hypothesis `hasSectionGrowth D s l x u` ([P.M55354 25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55354.lean#L25) ([reading 31](../../Edition/P/UniformPoints/U/UniformLevelBoundReduction.lean#L31))) gives `u ≠ 0` and a tagged-index condition. It also gives `finrank k (inWidth D (l * b)) ≤ (s * b) ^ card σ` for `b > 0`. `taggedIndex_inv_iff` at [P.M87254 158–170](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87254.lean#L158-L170) ([reading 164–176](../../Edition/P/AdditionalResults/R/ResidueSpecializationIndependence.lean#L164-L176)) turns the tagged condition into `u ∈ inWidth D l` and `u * x i ∈ inWidth D l` for every $`i`$. If `x b ≠ 0`, the proof takes `c = u * x b`, so that `c * y i = u * x (J i)`. If `x b = 0`, then `y = 0` by Lean's division, and it takes `c = u * 1`. In both cases `GradedDimensionBounds.exists_poly_valuation_mul_div_le` at [P.M16758 102–122](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16758.lean#L102-L122) ([reading 107–127](../../Edition/P/UniformPoints/D/DimensionGrowthAndPolynomialRelations.lean#L107-L127)) gives the polynomial. It needs `card σ ≤ s` and finite generation of each `inWidth D m`, the first component of `DerivationSpaceProperties`. When `t' = 0` that lemma takes `p = 1`. The hypothesis `AlgebraicIndependent k y` is not used.

*Common denominators (P.M92235).* `bounded_common_section_denominator` assumes `DualDerivationsAndJacobianChange`, `adaptedBasisProperties` and `derivationPreservationEtaleAdjoin`. It chooses `c σ = langFieldDegreeBound σ σ σ`, a polynomial in $`σ`$ defined in P.M63292. `diagonal_parameter_le_ack` at [P.M92235 8–11](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M92235.lean#L8-L11) ([reading 13–16](../../Edition/P/UniformPoints/E/ExplicitSectionDenominatorBound.lean#L13-L16)) bounds it by `E (100 ^ 1) σ`. For `N ≤ σ` and `m ≤ σ` the proof applies `exists_uniform_denominator2` at [P.M76646 214–317](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M76646.lean#L214-L317) ([reading 220–323](../../Edition/P/AdditionalResults/U/UniformDenominatorClearing.lean#L220-L323)). It uses `B = σ` and `a = 2 * N * m`. It also sets `t = N * (σ * (σ + σ))` and `L = σ * N * a + (t * σ + 1) * m + σ * σ`. This gives `d ≠ 0` with `d * g` in a power of `span k (insert 1 (range ξ))`. The exponent `(N * L + t) * σ + (σ + 1) * σ` is `langFieldDegreeBound N σ m` by definition. `span_pow_le_diagonal_span_pow` (P.M63292) raises it to `langFieldDegreeBound σ σ σ`. This works because the span contains $`1`$, so its powers increase.

*Representatives (P.M09791).* `localPairing` takes the function $`b`$ of `BoundedIrreducibleCover` (`HasUniformBound 2`) and $`c`$ of `UniformRelationDegreeForRatios` (`HasUniformBound 1`). It chooses `σ ↦ b σ * (c (b σ + σ + 1) + 1) ^ σ`. `representative_count_le_ack` at [P.M09791 7–8](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09791.lean#L7-L8) ([reading 12–13](../../Edition/P/UniformPoints/B/BoundedChannelRepresentatives.lean#L12-L13)) gives a `Control` bound from `b σ ≤ E (100 ^ 2) σ` and `c s ≤ E (100 ^ 1) s`. `Control.mono` turns it into the bound by `E (100 ^ 3) σ`. The existence claim is `CoefficientValuation.exists_bounded_translate_cover` at [P.M91111 59–89](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M91111.lean#L59-L89) ([reading 65–95](../../Edition/P/UniformPoints/G/GenericPointsAndFiniteFibers.lean#L65-L95)), with inputs `heightNoetherNormalization` and `linearProjectionSpecialization`. It receives the cover of $`X`$ by at most `b σ` irreducible pieces and the relation bound at parameter `b σ + σ + 1`. It returns $`S`$ with `S.encard ≤ b σ * (c (b σ + σ + 1) + 1) ^ σ`. Every `x ∈ X` equals some `s ∈ S` or satisfies `CurveConnected X x s`.

## Where do the valuation inputs for adapted tuples come from?

Several theorems in this part of the guide quote facts about a valuation ring $O$ at which a transcendence basis is adapted. Seven short modules of project-04 prove these facts. They are used in the following places.

- The cancellation criterion w296086 in [P.M70638 7–9](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70638.lean#L7-L9) ([reading 12–14](../../Edition/P/UniformPoints/B/BoundedProjectorRealizationAssembly.lean#L12-L14)) applies w872861 of P.M50877 twice, once for each of its two conclusions.
- In P.M69536 the row-expansion lemma [P.M69536 66–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69536.lean#L66-L79) ([reading 71–84](../../Edition/P/UniformPoints/L/LogarithmicJacobianResidueBounds.lean#L71-L84)) uses w803168 of P.M50957. The adaptedness test [P.M69536 96–106](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69536.lean#L96-L106) ([reading 101–111](../../Edition/P/UniformPoints/L/LogarithmicJacobianResidueBounds.lean#L101-L111)) uses the polynomial induction w451839, the update formula w292125 and w220534 of P.M50877. The bound [P.M69536 110–119](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69536.lean#L110-L119) ([reading 115–124](../../Edition/P/UniformPoints/L/LogarithmicJacobianResidueBounds.lean#L115-L124)) uses w834566 and v873229 of P.M50957. The dichotomy [P.M69536 123–164](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69536.lean#L123-L164) ([reading 128–169](../../Edition/P/UniformPoints/L/LogarithmicJacobianResidueBounds.lean#L128-L169)) uses w288552 and w872861. The residue computation [P.M69536 166–183](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69536.lean#L166-L183) ([reading 171–188](../../Edition/P/UniformPoints/L/LogarithmicJacobianResidueBounds.lean#L171-L188)) uses the quotient criterion w269440.
- The monomial alternative w239808 in [P.M99919 13–77](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99919.lean#L13-L77) ([reading 18–82](../../Edition/P/UniformPoints/L/LocalJacobianAndOrderCriteria.lean#L18-L82)) repeats the polynomial-induction argument with w451839, w292125, w220534 and w873529. The order criterion [P.M99919 99–166](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99919.lean#L99-L166) ([reading 104–171](../../Edition/P/UniformPoints/L/LocalJacobianAndOrderCriteria.lean#L104-L171)) uses w872861.
- The finiteness statement w733844 in [P.M63506 35–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63506.lean#L35-L45) ([reading 40–50](../../Edition/P/UniformPoints/U/UniformOrdersForFiniteCoordinateSets.lean#L40-L50)) uses the counting bound w361913 of P.M81897 and the coordinate update w215508 of P.M50957.
- The reindexing lemma [P.M85737 12–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M85737.lean#L12-L15) ([reading 17–20](../../Edition/P/UniformPoints/C/ChartsForSimpleTranscendentalExtensions.lean#L17-L20)) and the chart extension w667821 in [P.M85737 22–121](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M85737.lean#L22-L121) ([reading 27–126](../../Edition/P/UniformPoints/C/ChartsForSimpleTranscendentalExtensions.lean#L27-L126)) use the unit, denominator, derivative and reindexing lemmas of P.M10538.
- The local chart alternative of P.M49758 uses P.M82055 in all three of its theorems ([P.M49758 20–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M49758.lean#L20-L28) ([reading 25–33](../../Edition/P/UniformPoints/L/LocalChartsFromScaledBounds.lean#L25-L33)), [P.M49758 30–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M49758.lean#L30-L45) ([reading 35–50](../../Edition/P/UniformPoints/L/LocalChartsFromScaledBounds.lean#L35-L50)), [P.M49758 48–118](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M49758.lean#L48-L118) ([reading 53–123](../../Edition/P/UniformPoints/L/LocalChartsFromScaledBounds.lean#L53-L123))).
- The assembly [P.M61970 29–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61970.lean#L29-L30) ([reading 35–36](../../Edition/P/UniformPoints/A/AuxiliaryInputAssembly.lean#L35-L36)) instantiates the theorems of P.M98788 and P.M14640 with the proved base inputs. This gives the named statements w943397 and w938007, defined in [P.M33989 60–64](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M33989.lean#L60-L64) ([reading 65–69](../../Edition/P/UniformPoints/U/UniformFieldBoundStatements.lean#L65-L69)). This w938007 is `UniformPoints2.W.JacobianOrPowerRatioBasis`. The hypothesis `log` of P.M69536, called the logarithmic specialization input later in this guide, has the same original name and reading name, but it is the different proposition `UniformBounds2.JacobianOrPowerRatioBasis`.

These inputs take as hypotheses the frame theorem w846000, the adapted-basis properties w866873, the derivation extension theorem w951829 and the monogenicity statement w494866. The last two are discussed in the section "The local Jacobian bound: separation, a unit derivative, and integral derivations". In this section only, write $J_D(h)=\det(D_a h_b)$. The Lean name `map_log_jacobian_det` denotes this plain determinant. The logarithmic Jacobian of the consumers is $J_D(h)/\prod_a h_a$.

A tuple $u$ is *adapted at* $`i`$ for $O$ (w220459) if it is a transcendence basis over $`k`$, $v_O(u_i)<1$, and $v_O(P(u))=1$ for every nonzero $P$ in which $X_i$ does not occur. An element $\pi$ is a *uniformizer* (w369767) if $\pi\ne0$, $v_O(\pi)<1$, and $v_O(a)\le v_O(\pi)$ whenever $v_O(a)<1$. A *frame* $(z,D)$ (w387038) consists of a transcendence basis $z$ of the finitely generated extension $K/k$ and derivations $D$ with $D_az_b=\delta_{ab}$.

### How a Jacobian bound or a power-ratio tuple is produced

P.M50877 opens with three elementary steps. The polynomial induction and the assertion about nonzero natural numbers use characteristic zero. The update formula and the assertion about nonzero field constants hold in arbitrary characteristic.

- **Polynomial induction.** [P.M50877 10–39](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50877.lean#L10-L39) ([reading 15–44](../../Edition/P/UniformPoints/V/ValuationsOfJacobiansAndDerivations.lean#L15-L44)) (original `w451839`, reading `induction_on_nonzero_pderiv`) concerns a property $`p`$ of polynomials. Suppose $`p`$ holds for every nonzero constant. Suppose also that $p(\partial_jP)$ implies $p(P)$ for every $P$ and every $j\in S$. Then $`p`$ holds for every nonzero $P$ whose variables lie in $S$. The proof is a strong induction on total degree. A nonconstant $P$ has a monomial containing some $X_j$, and then $\partial_jP\ne0$ has smaller degree.
- **Update formula.** [P.M50877 41–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50877.lean#L41-L48) ([reading 46–53](../../Edition/P/UniformPoints/V/ValuationsOfJacobiansAndDerivations.lean#L46-L53)) (`w292125`, reading `jacobian_update_aeval`) states that replacing $y_j$ by $P(y)$ gives $J_D(y)$ multiplied by $(\partial_jP)(y)$.
- **Constants are units.** [P.M50877 51–58](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50877.lean#L51-L58) ([reading 56–63](../../Edition/P/UniformPoints/V/ValuationsOfJacobiansAndDerivations.lean#L56-L63)) shows that nonzero constants of $`k`$ and nonzero natural numbers have value one at every $O$ over $`k`$.

The main dichotomy is [P.M50877 60–127](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50877.lean#L60-L127) ([reading 65–132](../../Edition/P/UniformPoints/V/ValuationsOfJacobiansAndDerivations.lean#L65-L132)) (original `w288552`, reading `jacobian_bound_or_power_ratios`). It assumes w846000, w866873 and w951829, a frame $(z,D)$, a tuple $v$ adapted at $`i`$ with $v_i$ a uniformizer, and $h$ with $h_j\in O$ and $v_O(v_i)^N\le v_O(h_j)$ for all $j$. It concludes that either

$$
v_O(J_D(h))\le v_O\Bigl(J_D(v)\prod_j h_j\Bigr),
$$

or there are $i_0$ and a tuple $y$ adapted at $i_0$ with $y_{i_0}=h_{i_0}$ and, for each $j\ne i_0$, there are $p,q\le N$ with $y_j=h_j^p/h_{i_0}^q$. The exponents may depend on $j$.

*Outline.* Pass to the frame $E$ dual to $v$, so that $J_D(h)=J_D(v)J_E(h)$ and $E$ preserves $O$. Write $h_j=v_i^{a_j}\varepsilon_j$ with units $\varepsilon_j$ and $a_j\le N$. Suppose the first alternative fails. Then some $a_{i_0}$ is nonzero, since otherwise $J_E(h)\in O$ already gives the bound. Put $y_{i_0}=h_{i_0}$ and $y_j=h_j^{a_{i_0}}/h_{i_0}^{a_j}$, so these $y_j$ are units and $v_O(y_{i_0})<1$. Column operations with logarithmic derivatives give $J_E(y)=\prod_j s_j\cdot J_E(h)$ for explicit $s_j$, and the failed alternative becomes $v_O(J_E(y))>v_O(h_{i_0})$. Polynomial induction now proves both remaining clauses. If $P(y)=0$, the update formula produces a zero column. If $v_O(P(y))<1$, then $v_O(P(y))\le v_O(v_i)$, and the determinant bound of w866873 contradicts the strict inequality. Since $y$ has as many entries as a transcendence basis, it is one.

The other theorem is [P.M50877 129–187](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50877.lean#L129-L187) ([reading 134–192](../../Edition/P/UniformPoints/V/ValuationsOfJacobiansAndDerivations.lean#L134-L192)) (`w872861`, reading `derivation_mem_and_valuation_le`). It takes $u$ adapted at $`i`$ and a $`k`$-derivation $\delta$ with $\delta(u_j)\in O$ for $j\ne i$. It concludes two things:

1. If a $`k`$-subalgebra $R$ generates $K$ as a field, $R\subseteq O$ and $\delta R\subseteq R$, then $\delta O\subseteq O$.
2. If some $\beta\ne0$ has $v_O(\beta)<1$ and $\delta\beta/\beta\in O$, then $v_O(\delta c)\le v_O(c)$ for all $c\in K$.

*Outline.* Choose a uniformizer $\pi$ and replace $u_i$ by $\pi$. By w951829, $\delta$ preserves $O$ as soon as $\delta\pi\in O$. For the second claim write $\beta=\pi^ew$ with $e\ge1$ and $w$ a unit. Then $`\delta\beta/\beta=\delta w/w+e\,\delta\pi/\pi`$. Here $\delta w-\delta\pi\cdot b\in O$ for $b=E_iw\in O$. Since $v_O(e)=1$, the element $e+\pi bw^{-1}$ is a unit, and solving gives $\delta\pi/\pi\in O$. Hence $\delta c/c\in O$ for every nonzero $c\in O$. The case $c\notin O$ follows by applying this to $c^{-1}$. *Summary:* the first claim reaches $\delta\pi\in O$ through the normalization lemma `derivation_uniformizer_mem` of P.UniformPoints.D.DiscreteValuationDerivations.

[P.M14640 7–8](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M14640.lean#L7-L8) ([reading 12–13](../../Edition/P/UniformPoints/V/ValuationAndQuotientInputAssembly.lean#L12-L13)) (`v222264`, reading `log2`) restates w288552 as the named proposition w938007, under the same three hypotheses.

### Which determinant and coordinate estimates are elementary?

P.M50957 collects lemmas that assume nothing about adapted tuples.

- [P.M50957 8–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50957.lean#L8-L19) ([reading 14–25](../../Edition/P/UniformPoints/D/DeterminantValuationEstimates.lean#L14-L25)): if $v_O(M_{ab})\le\gamma_b$ for all entries, then $v_O(\det M)\le\prod_b\gamma_b$ (`w803168`). If instead $v_O(h_aM_{ab})\le v_O(u_b)$ for all $a,b$, with all $u_b\in O$, then $v_O(\prod_a h_a\cdot\det M)\le v_O(u_i)$ for each $`i`$ (`w834566`).
- [P.M50957 23–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50957.lean#L23-L24) ([reading 29–30](../../Edition/P/UniformPoints/D/DeterminantValuationEstimates.lean#L29-L30)): for $b\ne0$, $a/b\in O$ if and only if $v_O(a)\le v_O(b)$. This equivalence is `div_mem_iff_valuation_le_of_ne_zero` (original `w269440`).
- [P.M50957 26–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50957.lean#L26-L43) ([reading 32–49](../../Edition/P/UniformPoints/D/DeterminantValuationEstimates.lean#L32-L49)): assume $J,\beta\ne0$. With $v_O(Pw)\le t$ and $t^N\le v_O(\beta)$, `v873229` turns $v_O(g)\le v_O(Jw)^m$ into $(g(P/J)^m)^N/\beta^m\in O$. The second lemma, `v310244`, starts from this membership. If $P,N\ne0$, $v_O(\beta)\le t^N$ and $v_O(J)t\le v_O(wP)$, it concludes $v_O(g)\le v_O(w)^m$.
- [P.M50957 53–73](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50957.lean#L53-L73) ([reading 59–79](../../Edition/P/UniformPoints/D/DeterminantValuationEstimates.lean#L59-L79)) (`w215508`, reading `update_transcendence_coordinate`): suppose $O$ is over $`k`$, $u$ is a transcendence basis with all $u_j\in O$, and $v_O(P(u))=1$ for every nonzero $P$ without $X_i$. Replace $u_i$ by any $\beta\ne0$ with $v_O(\beta)<1$. The new tuple is again a transcendence basis, its $`i`$-th entry has value below one, and the polynomial condition still holds. Thus it is adapted at $`i`$. *Outline.* Factor a relation as $X_i^rQ$ with $X_i\nmid Q$. Split $Q$ as $X_i$ times a quotient plus a remainder free of $X_i$. The remainder has value one, yet it equals $-\beta$ times an integral element.
- [P.M50957 45–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50957.lean#L45-L50) ([reading 51–56](../../Edition/P/UniformPoints/D/DeterminantValuationEstimates.lean#L51-L56)) and [P.M50957 75–77](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50957.lean#L75-L77) ([reading 81–83](../../Edition/P/UniformPoints/D/DeterminantValuationEstimates.lean#L81-L83)) are a degree check for the constant $1$ and the algebraicity of $K$ over $k(A)$ when $A$ contains a transcendence basis.

### How the coordinate valuations bound the number of adapted places

P.M81897 fixes $y$ and $`i`$ and quantifies over all $O$ at which $y$ is adapted at $`i`$.

- [P.M81897 8–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81897.lean#L8-L23) ([reading 13–28](../../Edition/P/UniformPoints/C/CoordinateValuationsAndExtensionDegree.lean#L13-L28)): $v_O(P(y))\le1$ for every polynomial $P$.
- [P.M81897 25–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81897.lean#L25-L46) ([reading 30–51](../../Edition/P/UniformPoints/C/CoordinateValuationsAndExtensionDegree.lean#L30-L51)) (`v121985`, reading `ord2`): for every nonzero $P$ there is $a\le\deg P$ such that $v_O(P(y))=v_O(y_i)^a$ for **every** such $O$. The exponent does not depend on $O$. The proof splits $P=X_iQ+R$, where $R$ is free of $X_i$, and inducts on degree. The extra natural-number argument is only an induction bound.
- [P.M81897 49–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81897.lean#L49-L54) ([reading 54–59](../../Edition/P/UniformPoints/C/CoordinateValuationsAndExtensionDegree.lean#L54-L59)) (`w097097`): every nonzero $c\in k(y)$ has an integer $`m`$ with $v_O(c)=v_O(y_i)^m$ for every such $O$.
- [P.M81897 55–73](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81897.lean#L55-L73) ([reading 60–78](../../Edition/P/UniformPoints/C/CoordinateValuationsAndExtensionDegree.lean#L60-L78)) (`v224196`, reading `exists_coeff_valuation_eq_mul_pow_of_eval2_eq_zero`): if $\theta\ne0$ is a root of a nonzero polynomial $Q$ whose coefficients are mapped injectively into $K$, then two nonzero coefficients satisfy $v_O(Q_a)=v_O(Q_b)v_O(\theta)^t$ with $0<t\le\deg Q$. Two terms of maximal value must tie.
- [P.M81897 74–81](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81897.lean#L74-L81) ([reading 79–86](../../Edition/P/UniformPoints/C/CoordinateValuationsAndExtensionDegree.lean#L79-L86)) (`v498322`, reading `ramificationBound`): if $[K:k(y)]\le s$ and $\pi$ is a uniformizer, then $v_O(\pi)^s\le v_O(y_i)$. Apply the previous item to the minimal polynomial of $\pi$ over $k(y)$. The tie gives $v_O(\pi)^t=v_O(y_i)^m$ with $m>0$.
- [P.M81897 82–106](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81897.lean#L82-L106) ([reading 87–111](../../Edition/P/UniformPoints/C/CoordinateValuationsAndExtensionDegree.lean#L87-L111)) (`w361913`, reading `encard_adapted_places_le_finrank`): suppose each such $O$ has an $h_O$ with $v_O(h_O)=1$ and $v_{O'}(h_O)<1$ for every other such $O'$. Then the number of such $O$ is at most $[K:k(y)]$. *Outline.* The $h_O$ are linearly independent over $k(y)$. In a relation $\sum c_Oh_O=0$, pick $O$ whose coefficient has the least exponent $m(c_O)$. At that $O$ its term strictly dominates.
- [P.M81897 107–117](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81897.lean#L107-L117) ([reading 112–122](../../Edition/P/UniformPoints/C/CoordinateValuationsAndExtensionDegree.lean#L112-L122)) and [P.M81897 119–141](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81897.lean#L119-L141) ([reading 124–146](../../Edition/P/UniformPoints/C/CoordinateValuationsAndExtensionDegree.lean#L124-L146)) (`opt`, `dim`): suppose $`k`$ has characteristic zero, $K=k(x)$ with $x$ finite, $y$ is a transcendence basis, and every $\theta$ in the $`k`$-span of $x$ satisfies a nonzero polynomial over $k[y]$ of degree at most $s$ with coefficients of total degree at most $s$. Then $[K:k(y)]\le s$. A primitive element is chosen inside the span of $x$, which avoids the finitely many proper intermediate fields.

The assembly [P.M98788 7–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M98788.lean#L7-L44) ([reading 12–49](../../Edition/P/UniformPoints/C/CoordinateValuationBoundAssembly.lean#L12-L49)) (`w059429`, reading `adapted_valuation_count_and_bounds`) proves w943397 from w846000, w866873, w494866 and w951829. Fix a frame $(z,D)$, generators $x$ of $K$ with $1$ among them, $y$ with entries among the $x$, and $s$ such that every dependent family of at most $|x|+1$ elements of the $`k`$-span of $x$ has a nonzero relation of total degree at most $s$. Then at most $s$ valuation rings have $y$ adapted at $`i`$. For each of them and each uniformizer $\pi$:

$$
v_O(\pi)^{s\deg P}\le v_O(P(y))\ (P\ne0),\qquad
v_O(\pi)^{s^2}\le v_O(x_l)\ (x_l\ne0),\qquad
v_O(\pi^sJ_D(u))\le v_O(J_D(y))\ (u\in O^\sigma).
$$

*Outline.* The relation hypothesis, applied to $(\theta,y)$, feeds `opt` and `dim`, which give $[K:k(y)]\le s$. The count follows from w361913, using the separating element in the first clause of w494866. The first inequality combines `v498322` with `v121985`. For the second, the case $v_O(x_l)\ge1$ is trivial. Otherwise apply `v224196` to the relation of $x_l$. *Summary:* the third inequality changes to the frame dual to the tuple with $y_i$ replaced by $\pi$, and uses $v_O(\pi)^{s+1}\le v_O(y_i)$.

### Unit tests and derivations used in the chart extension

P.M10538 contains short lemmas used by w667821.

- [P.M10538 9–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M10538.lean#L9-L18) ([reading 15–24](../../Edition/P/UniformPoints/V/ValuationUnitsAndChartDerivations.lean#L15-L24)): $v_O(x)=1$ if and only if $x\ne0$, $x\in O$ and $x^{-1}\in O$. This criterion is transferred along $O\cap F$ for a ring map $j:F\to K$, under the name `flattenMatrix` (`w427383`). If $x,y\in O$ and $v_O(xy)=1$, then $v_O(x)=1$.
- [P.M10538 19–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M10538.lean#L19-L38) ([reading 25–44](../../Edition/P/UniformPoints/V/ValuationUnitsAndChartDerivations.lean#L25-L44)): $k[s]\subseteq O$ when $s\subseteq O$ and $O$ is over $`k`$ (`v121055`, reading `sub2`). A derivation that maps $s$ into $k[s]$ preserves $k[s]$. If $K$ is algebraic over $k[s]$, every $c$ has one $d\ne0$ with $d,dc\in O$ for every $O$ over $`k`$ containing $s$ (`den`).
- [P.M10538 39–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M10538.lean#L39-L49) ([reading 45–55](../../Edition/P/UniformPoints/V/ValuationUnitsAndChartDerivations.lean#L45-L55)): if $\delta u=eu$ and $\delta b=lb$, then $\delta\bigl(u/(u-b)\bigr)=\frac{u}{u-b}\bigl(\frac{u}{u-b}-1\bigr)(l-e)$ (`v974390`). If $w\ne0$, $u=w^{\pm1}$ and $`\delta w\in\{w,0\}`$, then $\delta u=eu$ for some $e\in\mathbb Z$. The proof uses only $e=1,0,-1$ (`w080424`, reading `hErrorLe`).
- [P.M10538 50–65](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M10538.lean#L50-L65) ([reading 56–71](../../Edition/P/UniformPoints/V/ValuationUnitsAndChartDerivations.lean#L56-L71)): an adapted tuple forces $O$ to be over $`k`$. These lines also give monotonicity of algebraicity, a one-element transcendence basis, reindexing of a frame along an equivalence (`w253920`), and a criterion for an intermediate field to be all of $K$.

### Scaled heights and the strict-bound chart lemma

P.M82055 supplies the local chart alternative of P.M49758. Here $H_b(O)=\max(1,\max_jv_O(b_j))$. An element $l$ is *Top* at $O$ if $l\ne0$, $v_O(l)<1$, and every nonzero $y$ has some $`m`$ with $v_O(l)^m\le v_O(y)$.

- [P.M82055 15–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82055.lean#L15-L41) ([reading 21–47](../../Edition/P/UniformPoints/V/ValuationEstimatesForLocalFrames.lean#L21-L47)): for each $a\in k[z]$ there is a threshold $c_0$ such that $v_O(a)\le H_z(O)^c$ for all $c\ge c_0$ and all $O$ over $`k`$ (`w236842`). Suppose moreover $z$ is a transcendence basis and $\tau\in K$. Then for every sufficiently large $c$ there is $\varphi\ne0$ with $v_O(\varphi)H_{(\tau)}(O)\le H_z(O)^c$ for all $O$ over $`k`$ (`w293545`). In the proof $\varphi$ is the leading coefficient of an algebraic relation of $\tau$ over $k[z]$.
- [P.M82055 43–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82055.lean#L43-L46) ([reading 49–52](../../Edition/P/UniformPoints/V/ValuationEstimatesForLocalFrames.lean#L49-L52)) (`w747704`): if $l$ is Top at $O$ and all $h_i\ne0$, a single $B$ makes every $l^Bh_i$ and $l^B/h_i$ integral.
- [P.M82055 48–72](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82055.lean#L48-L72) ([reading 54–78](../../Edition/P/UniformPoints/V/ValuationEstimatesForLocalFrames.lean#L54-L78)): an adjoin induction for integrality together with derivative closure (`w006465`). It also gives the formula for $\delta(x^{-1})$ and several quotient-membership rewritings. For $f\ne0$, `inv_mem_iff_one_le_valuation` (`w641148`) says that $f^{-1}\in O$ if and only if $1\le v_O(f)$.
- [P.M82055 79–84](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82055.lean#L79-L84) ([reading 85–90](../../Edition/P/UniformPoints/V/ValuationEstimatesForLocalFrames.lean#L85-L90)) (`v418731`): from a frame, a transcendence basis indexed by $\operatorname{Fin}|\sigma|$ and one $\theta$ that together generate $K$.

[P.M82055 86–97](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82055.lean#L86-L97) ([reading 92–103](../../Edition/P/UniformPoints/V/ValuationEstimatesForLocalFrames.lean#L92-L103)) (`v113605`, reading `exists_uniformizer_jacobian_quotient_bound`) assumes w931621, w846000 and w866873, a frame $(z,D)$, a second frame $(h,D')$, a tuple $w$ adapted at $`i`$, and $v_O(h_aD'_ac)\le v_O(c)$ for all $a,c$. It gives a uniformizer $\pi$ such that for all $m,g$, the degree-$`m`$ bound w588642 for $g$ with factor $1$ implies

$$
v_O\Bigl(g\big/\bigl(J_D(h)/\textstyle\prod_ah_a\bigr)^m\Bigr)\le v_O(\pi)^m .
$$

*Outline.* By w931621 the hypothesis is $v_O(g)\le v_O(J_D(w'))^m$, where $w'$ is $w$ with $w_i$ replaced by $\pi$. The chain rule gives $J_D(w')=J_D(h)J_{D'}(w')$. Lemma `w834566` bounds $v_O(\prod_ah_a\cdot J_{D'}(w'))$ by $v_O(\pi)$.

[P.M82055 99–131](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82055.lean#L99-L131) ([reading 105–137](../../Edition/P/UniformPoints/V/ValuationEstimatesForLocalFrames.lean#L105-L137)) (`w542240`, reading `exists_scaled_jacobian_chart_of_strict_bound`) assumes w831040, $O\subseteq O_1$ with $O$ over $`k`$, and that every nonzero $b$ with $v_{O_1}(b)<1$ is Top at $O$. It also assumes $m>0$, $g\ne0$, and that w588642 for $g$ in degree $`m`$ with factor $1$ holds at $O_1$ whenever $O_1$ is a relative DVR over $`k`$. Finally it assumes a chart $h$ with $J_D(h)\ne0$ and $v_{O_1}\bigl(g/(J_D(h)/\prod h)^m\bigr)<1$. It gives $\varepsilon$ Top at $O$ and a chart $h'$ with $J_D(h')\ne0$ and

$$
g\big/\bigl(\varepsilon J_D(h')/\textstyle\prod h'\bigr)^m\in O .
$$

*Summary of the proof.* If $O_1$ has no uniformizer, use density to choose $a$ with $v_{O_1}(a)<1$ large enough that $v_{O_1}\bigl(g/(J_D(h)/\prod h)^m\bigr)\le v_{O_1}(a)^{m+1}$. Then $\varepsilon=a$ with the old chart works, because the quotient has value below one at $O_1$ and is therefore Top, hence integral, at $O$. If $\pi$ is a uniformizer of $O_1$, then $O_1$ is a DVR. The hypothesis supplies $u$ integral at $O_1$, and w831040 at $(O_1,\pi,u)$ supplies elements $e_j\in O_1$, a chart $h'$ and a monomial certificate for $\pi$. Their product $E=\prod e_j$ has $v_{O_1}(E)<1$, and $`Y=g/(E\,J_D(h')/\prod h')^m\in O_1`$. If $Y\in O$ take $\varepsilon=E$. Otherwise $Y^{-1}\in O$; take $\varepsilon=EY$, and the quotient becomes $(Y^{-1})^{m-1}$.

## Valuation tests from a finite chart and the unique adapted place

The local-section construction uses two distinct inputs, w455496 and w383113 in project 04.
Their statements occur in [P.M61470 80–83](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L80-L83), and the proofs are w654679 in P.M63736 and w281308 in P.M21297.
The first constructs a family of valuation tests sufficient to recover membership in the global weighted section space.
The second isolates a valuation by finitely many integral elements and supplies a separate finiteness assertion for a specified coordinate chart.
These are inputs to the later argument attaining equality at a zero-weight place, not yet the construction of the section attaining equality.

Let $k\subseteq K$ be the characteristic-zero finitely generated field extension, with the finite derivation frame $(z,D)$.
For a valuation subring $O$ of $K$, write $v_O$ for its intrinsic multiplicative valuation.
An inequality $v_O(a)\le1$ means exactly $a\in O$.
The tests at a discrete valuation subring use a uniformizer $\pi$ with $0<v_O(\pi)<1$ and maximal value among values strictly below one.
No identification of the value groups of different valuation subrings is needed.
In particular the exponent of a uniformizer used below is a natural number, not an element of one common real-valued valuation group.

The weight function $\mu$ takes values in the natural numbers.
There is a finite set $T_0$ of elements of $K$ such that $\mu(O)=1$ at discrete valuation subrings over $`k`$ containing $T_0$.
There is also a finite tuple $b$ and a natural number $w$ satisfying the precise dichotomy

$$
\begin{cases}
0<\mu(O)\le w,& b_i\in O\text{ for every }i,\\
\mu(O)=0,&\text{otherwise}.
\end{cases}
$$

The weight bound in this hypothesis is not an assertion that the weights are positive everywhere.
The zero case is essential for the finiteness conclusion.
For a natural degree $`m`$, put $r_O=m\lceil/\rceil\mu(O)$, using the natural-number ceiling division of the source.
In particular $m\lceil/\rceil0=0$.
The local membership test w056814 in the statement is the condition on $g\pi^{m-r_O}$ for every uniformizer $\pi$, in the determinant bound w588642.
Write $R_m=w608293(D,\mu,m)$ for the global section submodule, the span of the elements passing all the defining tests ([P.M61470 17–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L17-L18)).
The theorem w455496 supplies a finite tuple $x$ and a set of valuation subrings $\mathcal G$.
Every $O\in\mathcal G$ has a coordinate chart w544874 from $x$, and the subset of $\mathcal G$ where $\mu=0$ is finite.
If $g$ satisfies the local membership test at all $O\in\mathcal G$, then $g\in R_m$.
The whole family $\mathcal G$ is not asserted to be finite.

### Uniform natural orders on a finite collection of coordinates

The preliminary order lemmas occur in [P.M63506 10–33](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63506.lean#L10-L33).
In w690472 take a discrete valuation ring $O$ and a nonzero $a\in O$.
Choose an irreducible element $\varpi$ of $O$.
The discrete valuation ring factorization of a nonzero element gives a unit times a power of $\varpi$.
The intrinsic valuation of the unit is one.
Thus there exists a natural $n$ with $v_O(a)=v_O(\varpi)^n$.
For any uniformizer $\pi$ in the sense of w369767, maximality of its value among values below one gives $v_O(\varpi)\le v_O(\pi)$.
Apply the same factorization to $\pi$.
Its exponent in the factorization cannot be zero, since $v_O(\pi)<1$.
Hence $v_O(\pi)\le v_O(\varpi)$.
The two values coincide, so the same $n$ works for every uniformizer.
The lemma does not choose a canonical element of the field as uniformizer.

For w414643 consider the supremum of the set of natural $e$ for which $v_O(a)\le v_O(\pi)^e$ for every uniformizer.
The preceding factorization identifies that supremum with the integer $n$ occurring in the value of $a$.
Because the value of a uniformizer is positive and strictly less than one, its powers reverse the order of the exponents.
Consequently $v_O(a)\le v_O(\pi)^s$ implies $s\le n$.
Conversely $v_O(\pi)^s\le v_O(a)$ implies $n\le s$.
The original uses this comparison with the supremum definition of the natural order.
It uses $a\ne0$ and $a\in O$, rather than taking a finite order of the zero element or a negative order outside the ring.

The ceiling-division inequality w364621 is used with positive $\mu$ bounded by $w$:

$$
Nm\le (m\lceil/\rceil\mu)(Nw).
$$

Indeed $m\le \mu(m\lceil/\rceil\mu)$, and multiplication by $N$ and the bound $\mu\le w$ give the result.
The lemma v745273 converts a determinant-ratio estimate into a uniformizer exponent.
For $r\le m$ and $\pi\ne0$, the hypothesis

$$
(g\pi^{m-r}c)/\pi^m\in O
$$

is exactly the valuation inequality $v_O(gc)\le v_O(\pi)^r$.
The source writes $m=r+t$ to justify the cancellation, and uses nonvanishing of the denominator.
These elementary comparisons are used in different branches of the global valuation test.

Next fix a finite set $W$ of elements of $K$ and a nonzero element $a$.
The assertion w733844 in [P.M63506 35–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63506.lean#L35-L45) concerns places with $v_O(a)<1$.
Suppose $O$ has an adapted tuple $u$ with distinguished index $`i`$ and all its other coordinates in $W$.
Replace the distinguished coordinate $u_i$ by $a$.
The adapted-coordinate replacement lemma w215508 applies because $a$ is nonzero and has value below one.
The remaining coordinates are unchanged.
Thus the resulting adapted tuple takes all its values in $`W\cup\{a\}`$.
There are only finitely many such tuples, since the coordinate type is finite.
There are only finitely many choices of the distinguished index as well.

For a fixed tuple and index, either no adapted valuation exists or one can use an existing adapted valuation to obtain a transcendence basis.
The frame theorem supplies the finite-dimensional extension and its frame.
The local-separation theorem w494866 associates to any such valuation its center condition.
The finite-center bound w361913 bounds the number of adapted valuations with this tuple and index.
This shows that the set for the fixed tuple and index is finite, including the empty case.
Taking the finite union over all tuples and indices proves w733844.
This is finiteness of valuation subrings with adapted data, not of all uniformizer choices.

The uniform-order statement w375114 at [P.M63506 46–51](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63506.lean#L46-L51) now gives a positive integer $N$.
For every nonzero $a\in W$, every adapted valuation with its nondistinguished coordinates in $W$, and every uniformizer $\pi$ at that valuation, it satisfies

$$
v_O(\pi)^N\le v_O(a).
$$

When $v_O(a)\ge1$, this follows for every $N$ from $v_O(\pi)<1$.
Otherwise w733844 supplies a finite set of possible $O$ for this $a$.
At each such $O$, w690472 supplies a finite natural exponent for $a$.
Choosing $N$ at least that exponent gives the inequality for every uniformizer.
The source uses eventual statements at the filter atTop to take the simultaneous bound over the finite set of nonzero $a$ and their finite sets of valuation subrings.
It also includes the eventual condition $N\ne0$.
The resulting $N$ is independent of the adapted tuple within the specified collection.
The use of finiteness precedes the choice of $N$; a bound for all arbitrary places would not follow.

Two more elementary inputs in P.M63506 52–59 concern a frame rather than its valuation.
By the primitive-element theorem, the finite separable extension of the rational field generated by the frame coordinates is generated by a single $\theta$.
The intermediate-field adjoin identities give $k(z,\theta)=K$ (v418731).
Reindexing the frame by an equivalence of finite index types preserves the frame w347363.
The transcendence basis is transported by the equivalence, and the duality condition follows from preservation of equality of the indices.
In particular the frame may be indexed by $`\operatorname{Fin}(\#\sigma)`$ when calling the uniform field-bound theorem.
See [the order and reindexing lemmas](../../Edition/P/UniformPoints/U/UniformOrdersForFiniteCoordinateSets.lean#L15-L64).

### The finite family of logarithmic frames

The definitions underlying w147498 are in [P.M33989 19–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M33989.lean#L19-L29).
For a finite set $A$, the predicate w231743 says that an element belongs to every valuation subring over $`k`$ containing $A$.
The predicate w563048 selects valuation subrings containing $A$ which have an adapted tuple with all nondistinguished entries in $A$.
The more elaborate structure w873598 for $(T,A,\beta,h)$ requires the following data.
The element $`\beta`$ is a nonzero element of $A$, and every entry of $h$ belongs to $A$.
Whenever a valuation subring over $`k`$ contains $A$ and $v_O(\beta)=1$, every element of $T\cup\operatorname{range}h$ has value one.
Finally there exists a frame $D_h$ dual to $h$ for which the elements $h_iD_{h,i}\beta/\beta$ satisfy w231743.
The same predicate is preserved by the logarithmic derivation $h_iD_{h,i}$.
The family condition w775528 means that at every valuation subring over $`k`$ one can choose such data with $A$ contained in one fixed finite set $\Xi$ and $A\subseteq O$.

In [P.M63736 14–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63736.lean#L14-L30), w147498 constructs this $\Xi$ for any finite $T$ not containing zero.
The proof uses the uniform field-bound theorem w108480 as an earlier result.
First reindex the frame by an equivalence with the standard finite type.
Choose the primitive element $\theta$ using v418731.
For an element $\tau$, the coefficient-height theorem w681056 supplies a nonzero multiplier $d$ and an exponent $l$ such that

$$
v_O(d)H_\tau(O)\le H_z(O)^l
$$

at every valuation subring over $`k`$.
Here the height is the maximum of one and the coordinate values.
Since the height is at least one, every exponent $s\ge l$ works with that same multiplier.
Thus the predicate w806956 for each singleton $\tau$ holds eventually in $s$.
Use this eventual assertion for $\theta$ and every element of $T$.
Combine it with the eventual lower bounds on $s$ given by the number of coordinates, the finite extension degree over $k(z)$ and the cardinality of $T$.
A single $s$ satisfies all these conditions simultaneously.
The tuple and primitive element satisfy the generation and degree hypotheses of the uniform field-bound input w108480.
The set $T$ satisfies its cardinality, nonvanishing and height hypotheses.
Apply that input at this $s$.
It produces $\Xi$ and the local data for the reindexed frame.
The last step of w147498 transports the tuple $h$ and its frame back along the original equivalence.
The assertions for all coordinates are transported by the same equivalence.
Thus the family condition w775528 holds for the original index type.
The numerical size bound on $\Xi$ delivered by w108480 is not used in this conclusion.

### Passing from a subalgebra to local logarithmic bounds

The subalgebra used in the proof is constructed explicitly in [P.M75970 10–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75970.lean#L10-L32).
It is the subalgebra of $K$ consisting of elements satisfying w231743 for $A$.
Closure under multiplication and addition holds in every valuation subring in the predicate.
The image of $`k`$ belongs to each such subring by the over-$`k`$ assumption.
Each element of $A$ belongs to this subalgebra by definition.
Moreover an element integral over the subalgebra belongs to it.
For each of the valuation subrings, the inclusion of the subalgebra factors through that ring.
The integrality transfers along the factored map.
A valuation ring is integrally closed, so the element lies in the valuation ring.
Taking all those rings proves the assertion w881329.

If $A$ contains a transcendence basis of $K/k$, the field generated by this subalgebra is $K$ (w911543).
Indeed any $x\in K$ is algebraic over the field generated by the basis.
The source uses the integral-multiple lemma to obtain a nonzero element $b$ of the subalgebra such that $bx$ is integral over it.
The product $bx$ belongs to the subalgebra by w881329.
Dividing by $b$ shows that $x$ belongs to the field generated by the subalgebra.
This establishes the field-generation hypothesis needed in the derivation-extension lemma w296086.

An adapted tuple also shows that the valuation subring contains the ground field.
The proof w159780 uses the constant polynomial with a nonzero coefficient $c\in k$ in the defining condition for an adapted tuple.
The polynomial does not use the distinguished variable. It evaluates to the image of $c$, whose valuation is one.
The zero coefficient belongs to the ring without this argument.
Thus w563048 implies that $O$ is over $`k`$.

The theorem w758666 of [P.M75970 35–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75970.lean#L35-L54) proves w300620.
Take $(T,A,\beta,h)$ satisfying w873598 and a frame $D_h$ dual to $h$.
The frame in the data agrees with $D_h$ by uniqueness of dual derivations.
Let $O$ satisfy w563048.
The logarithmic derivation $\delta_i=h_iD_{h,i}$ preserves the subalgebra constructed above by the hypothesis w107538.
That subalgebra lies in $O$, contains $A$, and generates $K$ as a field.
Apply the first clause of w296086.
Its conclusion is $\delta_i(a)\in O$ for every $a\in O$.
When $v_O(\beta)<1$, apply the second clause of w296086.
The required conditions $\delta_i(b)\in O$ for $b\in A$ and $\delta_i(\beta)/\beta\in O$ are supplied by the preceding membership and w107538.
This gives the stronger inequality

$$
v_O(\delta_i(c))\le v_O(c)\qquad(c\in K).
$$

No bound on the valuation of an arbitrary derivative is deduced just from the existence of the frame.

For a fixed $\tau\in T$, the theorem also needs $\delta_i(\tau)/\tau$ to satisfy w231743.
The reduction theorem w560818 allows this to be checked on valuation subrings satisfying w563048, since $A$ contains a transcendence basis.
At such a subring, $v_O(\beta)\le1$ because $\beta\in A$.
If equality holds, $v_O(\tau)=1$ by the unit clause in w873598.
Then $\tau\in O$, its logarithmic derivative is integral by the first conclusion above, and division by $\tau$ preserves integrality.
If $v_O(\beta)<1$, the stronger valuation inequality directly gives the desired bound for the quotient.
The source uses the totalized field division in this step; it does not introduce a separate arbitrary nonzero assumption on $\tau$.
These two cases establish the first conclusion of w300620 by w560818.
In the equality case for $`\beta`$, every $h_i$ is a unit.
From integrality of $h_iD_{h,i}a$ for $a\in O$, cancellation of the unit $h_i$ shows that $D_{h,i}a\in O$.
Together with the frame and the coordinate membership this is the predicate w351783 required by the second conclusion of w300620.
In the strict case the stronger valuation inequality is the other required conclusion.
See [the supported subalgebra and derivative-bound proof](../../Edition/P/UniformPoints/S/SupportedSubalgebraAndDerivativeBounds.lean#L15-L59).

### Enlarging the set of integral generators

The local comparison v233583 in [P.M63736 32–73](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63736.lean#L32-L73) takes a larger finite set $A'$.
It assumes $A\subseteq A'$ and that each element of $A'$ lies in $A$, belongs to $T$, or is zero.
Let $O$ satisfy w563048 for $A'$ and let $\pi$ be a uniformizer.
The frame-change theorem supplies the nonzero determinant $J_D(h)$ and its determinant transformation formula with the frame $D_h$.
Write

$$
C_h=\frac{\prod_j h_j}{J_D(h)}.
$$

The goal has two alternatives.
For $v_O(\beta)=1$, the ordinary degree-$`m`$ determinant bound for $g$ implies $gC_h^m\in O$.
For $v_O(\beta)<1$, a determinant bound for $g\pi^{m-r}$ with $r\le m$ implies $v_O(gC_h^m)\le v_O(\pi)^r$.

The proof of these alternatives uses a derivative-stable subalgebra for the enlarged set.
Take the algebra generated over $`k`$ by the union of the subalgebra of elements satisfying w231743 for $A$ and the set $A'$.
It contains $A'$ and generates $K$ as a field by the earlier generation lemma.
To show that it lies in $O$ and is preserved by each $\delta_i=h_iD_{h,i}$, use algebra-adjoin induction.
For a generator from the first subalgebra, integrality at $O$ follows because $A\subseteq A'$ and $A'\subseteq O$.
The derivative is still in the first subalgebra by w107538.
For a generator in $A'$, integrality follows from the assumption on $O$.
If the generator is zero, its derivative is zero.
If it belongs to $A$, the w231743 predicate and derivative preservation apply.
Otherwise it belongs to $T$ and is nonzero.
For this generator $\tau$, w300620 gives w231743 for the logarithmic derivative $\delta_i(\tau)/\tau$.
Multiplying that quotient by the generator proves that the derivative belongs to the enlarged algebra.
Scalars are killed by the derivation.
The addition and multiplication steps use the additive and Leibniz identities, respectively.
This proves both integrality and derivative preservation on the whole enlarged subalgebra.

Apply w296086 at $A'$.
Its first clause now controls $\delta_i$ on the entire valuation subring, rather than just the chosen algebra generators.
In the equality case for $`\beta`$, transform the determinant witness for w588642 to the frame $D_h$.
The entries of the witness tuple are integral.
The first clause of w296086 gives integral logarithmic derivatives of those entries.
The determinant bound w834566 for the adapted coordinate index applies with all height factors equal to one.
The comparison v873229 then gives the claimed integrality of $gC_h^m$.
The proof uses the frame-change identity before applying the determinant estimate.

In the strict case for $`\beta`$, use the adapted-basis theorem to replace the distinguished coordinate by $\pi$.
The determinant comparison in w931621 applies to the assumed bound for $g\pi^{m-r}$.
At the same time w296086 gives the stronger valuation bound for each $\delta_i$ on the new adapted tuple.
Its hypotheses on $A'$ and on the logarithmic derivative of $`\beta`$ were established in the subalgebra argument.
The determinant estimate w834566 is used with the distinguished-coordinate factor updated at $`i`$.
After the frame transformation, v873229 gives the integrality of the expression with denominator $\pi^m$.
Apply v745273 to remove the powers of $\pi$ and conclude the claimed estimate with exponent $r$.
The assumption $r\le m$ is used for this last conversion.
Thus the same local comparison handles both the unweighted and the uniformizer-twisted test.
See [the enlarged-set comparison](../../Edition/P/UniformPoints/V/ValuationTestsForGradedMembership.lean#L38-L79).

### Constructing the testing family

We now follow w654679 in [P.M63736 75–145](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63736.lean#L75-L145).
Choose a finite set $B$ equal to the range of the given tuple $b$.
Apply w147498 to $`(T_0\cup B)\setminus\{0\}`$ to obtain the finite set $\Xi$.
The exclusion of zero is required by the uniform field-bound input.
At each valuation subring over $`k`$, the resulting local data consist of $A\subseteq\Xi$, a nonzero $\beta\in A$, a frame $h$ and the properties w873598.
Apply w375114 to $\Xi\cup B$ to obtain the positive bound $N$ on orders of its nonzero elements.
The finite set $W$ used for the test family consists of $\Xi\cup B$ together with the quotients

$$
a^p/c^q,\qquad
a,c\in\Xi,\quad 0\le p,q\le NwN.
$$

The exponent limit is $NwN$, not $Nw$.
The source takes the finite image of the finite sets of powers under division, so this definition includes all required quotients even when some other choices of $a,c$ vanish.
In the later application the denominators are nonzero.

The coordinate tuple for the testing family is obtained by the subset-product chart lemma v347419 of [P.M09188 30–36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09188.lean#L30-L36).
For clarity, its proof w667821 at lines 14–24 starts with a finite tuple $w_i$.
At a fixed valuation subring $O$, take the subset $S$ of indices for which $w_i\notin O$.
The product of the $w_i$ over $S$ is nonzero, since zero belongs to $O$.
For any subset $I$, the quotient of its product by the product over $S$ belongs to $O$.
Cancel the common factors indexed by $I\cap S$.
The remaining numerator factors come from $I\setminus S$, hence belong to $O$.
The inverses of the remaining denominator factors come from $S\setminus I$, and belong to $O$ by the valuation-ring dichotomy.
This proves the quotient membership.
For any entry $w_j\in O$, the index $j$ is outside $S$.
The product indexed by $`S\cup\{j\}`$ divided by the product indexed by $S$ equals $w_j$.
This proves that every integral entry occurs among the normalized products.

Enumerate all subsets of the tuple's finite index set by a finite type of cardinality $`2^{\#\iota}`$.
Let $x$ be the tuple of their products.
The range contains every original entry by using singleton subsets.
For each valuation subring there is a nonzero denominator entry of $x$ such that all normalized products lie in that ring, and every integral original entry is a normalized product.
Apply this construction to the tuple enumerating $W$.
Define $\mathcal G$ to consist of all valuation subrings admitting an adapted tuple whose nondistinguished coordinates lie in $W$.
For $O\in\mathcal G$, those coordinates are integral by adaptedness.
The normalized product chart therefore realizes them and gives w544874 as required.
The chosen denominator and tuple may depend on $O$; the tuple $x$ is common to all of them.
See [the subset-product chart lemmas](../../Edition/P/UniformPoints/S/SubsetProductValuationCharts.lean#L20-L50).

If $\mu(O)=0$, the weight hypothesis forces some $b_i\notin O$.
Such a $b_i$ is nonzero.
Its inverse has value below one.
For each such index the finiteness assertion w733844 with $a=b_i^{-1}$ applies to the family defined from $W$.
The zero-weight part of $\mathcal G$ is contained in the union of those finitely many finite sets.
This proves the finiteness clause without asserting that every place has weight zero or that every adapted place belongs to the family.

### Recovering global section membership

Assume now that $g$ passes the degree-$`m`$ test at every $O\in\mathcal G$.
By `Submodule.subset_span` ([P.M63736 93–94](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63736.lean#L93-L94)), membership in $R_m$ follows by checking the defining test at an arbitrary discrete valuation subring $O$ over $`k`$ and an arbitrary uniformizer there.
Choose local data $(A,\beta,h)$ from the family $\Xi$ at that $O$.
Use $G=gC_h^m$ for the corrected element.
The entries $h_j$ are nonzero by algebraic independence.
We first derive bounds at auxiliary valuation subrings $O'$ satisfying w563048 for some set $A'$ with $A\subseteq A'\subseteq A\cup B$.
Such an $O'$ belongs to $\mathcal G$ because its nondistinguished coordinates belong to $A'\subseteq W$.
It is discrete by the adapted-basis theorem.
Choose a uniformizer $\pi'$ there.
The uniform-order bound for $\Xi\cup B$ applies to all nonzero elements of $A$.
In particular $v_{O'}(\pi')^N\le v_{O'}(\beta)$ and the analogous inequality holds for each $h_j$.
The assumed test at $O'$ can now be fed into v233583.

If $v_{O'}(\beta)=1$, the unit property makes all the elements of $`(T_0\cup B)\setminus\{0\}`$ and all $h_j$ units there.
The elements of $T_0$ that are zero also lie in $O'$.
The hypothesis on $T_0$ implies $\mu(O')=1$.
The natural ceiling division is then $m\lceil/\rceil1=m$, so the twisting exponent of the local test is zero.
The equality branch of v233583 gives $G\in O'$.
It also gives, from the unit property, $v_{O'}(h_j)=1$.
If $v_{O'}(\beta)<1$, use the strict branch of v233583 with $r=m\lceil/\rceil\mu(O')$.
The natural-number bound $r\le m$ holds including $\mu(O')=0$ by the ceiling-division conventions.
It gives $v_{O'}(G)\le v_{O'}(\pi')^r$.
These are the two alternatives assembled as the local statement at P.M63736 104–118.

First specialize this auxiliary statement to $A'=A$.
Both alternatives imply $G\in O'$ for all the adapted test rings containing $A$.
In the strict case this uses $v_{O'}(\pi')^r\le1$.
The reduction theorem w560818 applies because $A$ contains the basis $h$.
It gives the predicate w231743 for $G$, hence $G\in O$ at the arbitrary original ring.
The comparison theorem w916509 now relates integrality of $G$ to the original section bound, with a separate predicate v904517 for a logarithmic place of the tuple $h$.
If that predicate fails, the first implication of the theorem gives the desired bound from $G\in O$.
If the predicate holds but some $b_i$ is not integral at $O$, then $\mu(O)=0$.
The required extra natural order is $m\lceil/\rceil0=0$, so the integrality of $G$ supplies the other implication of w916509.
It remains to treat the case where the logarithmic-place predicate holds and every $b_i$ is integral at $O$.

Use the auxiliary statement with $A'=A\cup B$.
At every corresponding $O'$, the weight satisfies $0<\mu(O')\le w$ since all $b_i$ belong to that ring.
The proof establishes two more integrality assertions at these auxiliary rings:

$$
G^{Nw}/\beta^m\in O',\qquad \beta^N/h_j\in O'.
$$

In the equality case for $`\beta`$, the first follows from $G\in O'$ and the second from the unit values of $`\beta`$ and $h_j$.
In the strict case, the bound for $G$ gives

$$
v_{O'}(G)^{Nw}
\le v_{O'}(\pi')^{(m\lceil/\rceil\mu(O'))Nw}
\le v_{O'}(\pi')^{Nm}
\le v_{O'}(\beta)^m.
$$

The middle inequality reverses the inequality of the exponents because the uniformizer has value below one, and uses w364621.
The last inequality uses the uniform-order bound for $`\beta`$.
For the second assertion, maximality of the uniformizer gives $v_{O'}(\beta)\le v_{O'}(\pi')$.
Hence $v_{O'}(\beta)^N\le v_{O'}(\pi')^N\le v_{O'}(h_j)$.
The quotient membership follows since the denominators are nonzero.

Since $A\cup B$ contains $h$, the reduction theorem w560818 applies again.
The original valuation subring contains $A\cup B$ in the branch under consideration.
Thus the two quotient integrality statements hold at $O$ itself.
The source rewrites these as

$$
v_O(G)^{Nw}\le v_O(\beta)^m,\qquad
v_O(\beta)^N\le v_O(h_j).
$$

There are now two cases for the comparison of $v_O(\beta)$ and $v_O(\pi)^{Nw}$.

If $v_O(\beta)\le v_O(\pi)^{Nw}$, then

$$
v_O(G)^{Nw}\le v_O(\pi)^{mNw}.
$$

The exponent $Nw$ is nonzero because $N>0$ and the positive weight is bounded by $w$.
Taking the power comparison in the ordered value group yields $v_O(G)\le v_O(\pi)^m$.
For nonzero $G$, w414643 implies that the natural order of $G$ is at least $`m`$.
The comparison $m\lceil/\rceil\mu(O)\le m$ then supplies the required order.
The version of the implication in w916509 uses this bound for nonzero $G$ and the already established integrality of $G$.
This completes that case, also allowing $G=0$ through the stated implication.

In the other case, $v_O(\pi)^{Nw}\le v_O(\beta)$.
The second inequality above gives $v_O(\pi)^{NwN}\le v_O(h_j)$ for every $j$.
Use w414643 with the nonzero integral $h_j$ to conclude that their natural orders are all at most $NwN$.
The logarithmic-place predicate v904517 supplies an adapted tuple $y$ with distinguished index $`i`$.
Its other coordinates are expressed as quotients of powers of the entries $h_j$, with exponents given by these natural orders.
Since all $h_j$ belong to $\Xi$, and the exponents have the just-proved bound, those coordinates lie in $W$.
Hence the original valuation subring $O$ belongs to $\mathcal G$.
The assumed local test at $O$ directly proves the required condition.
The construction of $W$ with the exponent bound $NwN$ is precisely for this last case.
All cases of the global definition have now been checked, which proves w455496.

### A finite set distinguishing an adapted valuation

The theorem w281308 in [P.M21297 8–36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M21297.lean#L8-L36) proves both parts of w383113. Lines 8–28 establish the first.
Fix $O$ with an adapted tuple $u$, distinguished coordinate $u_i$ a uniformizer, and a finite set $T\subseteq O$.
The aim is a finite $A\supseteq T$ satisfying w219439, not merely a finite set whose elements happen to lie in $O$.
The local-separation input w494866 gives an element $h$ with $v_O(h)=1$.
At any other ring with the same adapted data, the alternative of that input separates it by the value of $h$.
It also gives monogenicity data at the distinguished uniformizer.
The frame-existence input produces the dual derivations $D$ of $u$.
The adapted-basis theorem supplies the fact that $O$ is over $`k`$ and that every entry of $u$ lies in $O$.

Use the monogenicity data and w416336 to choose an integral element $\eta$ so that a set containing it and the entries of $u$ generates $K$ as a field.
The inverse $h^{-1}$ belongs to $O$ by $v_O(h)=1$.
Apply the derivation-closed finite-set lemma w050415 to the set

```math
\{\eta,h^{-1}\}\cup T\cup\operatorname{range}u.
```

All of this set belongs to $O$, as verified by the preceding conditions.
The lemma returns a larger finite set $A\subseteq O$, with the derivative membership properties of w050415.
It contains $T$ and the basis coordinates.
Any set containing $A$ generates $K$ as a field, by the earlier choice of $\eta$.
In particular the subalgebra generated by $A$ generates $K$ as a field.

To establish the required w116281 derivative condition of w219439, use the reduction theorem w560818.
It suffices to check the relevant derivative at each valuation subring with an adapted tuple and nondistinguished coordinates in $A$ that contains $A$.
Such a ring is over $`k`$ by the adapted-basis theorem.
The subalgebra generated by $A$ is contained in it.
The derivations of the generators satisfy the property returned by w050415.
Derivation induction on the algebra generated by $A$ yields stability of that subalgebra under each $D_j$.
The extension lemma w296086 applied to this subalgebra and the test ring gives integrality of the derivative of an integral element.
Apply it to the element specified by the w116281 condition, then use w560818 to obtain the predicate for every valuation ring over $`k`$ containing $A$.
This supplies the required frame and derivative conditions in w219439.

Finally let $U$ contain $A$ and admit the same adapted tuple and distinguished index.
The separation property of $h$ gives either $U=O$ or $v_U(h)<1$.
The element $h^{-1}$ is in $A$ and hence in $U$.
Its value is at most one.
Since $h\ne0$, the inverse-value formula implies $v_U(h)\ge1$, eliminating the strict alternative.
Thus $U=O$.
Together with the original adaptedness, uniformizer condition, and membership of $A$ in $O$, this proves the unique adapted-place statement w219439.
The proof does not say that $O$ is the only valuation subring containing $A$ without the specified adapted data.

The second part of w383113 is proved at [P.M21297 29–36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M21297.lean#L29-L36).
Take a finite coordinate tuple $x$ and a nonzero $a\in K$.
Consider $O$ with $v_O(a)<1$ and a chart w544874 from $x$.
Such a chart supplies a denominator index $c$ and an adapted tuple $u$ with distinguished index $`i`$.
The nondistinguished entries of $u$ are ratios $x_{J(j)}/x_c$ of coordinates of $x$.
Choose an index function $J$ realizing those entries.
For the remaining entry an index is available since the denominator index makes the coordinate index type nonempty.
Replace the distinguished coordinate of the ratio tuple by $a$.
The adapted-coordinate replacement theorem w215508 makes this an adapted tuple at the same $O$.
For each fixed triple $(c,i,J)$, the set of valuation subrings with this resulting adapted tuple and index is finite by the center finiteness theorem and w494866.
The type of triples is finite.
The set under consideration lies in their finite union.
This proves the stated finiteness for a fixed chart tuple and $a$, including the case of an empty set of eligible charts.
See [the adapted-place realization and finiteness assembly](../../Edition/P/UniformPoints/P/ProjectorRealizationAssembly.lean#L13-L41).
See also [the main finite valuation-test assembly](../../Edition/P/UniformPoints/V/ValuationTestsForGradedMembership.lean#L81-L151).
The next use of w455496 and w383113 in the assembly P.M16515 combines them with the separate uniformizer-division and finite-dimensional section argument.
Those later proofs use the finite zero-weight family and the uniquely specified adapted data established here; neither conclusion is itself the attainment assertion.

---

Previous · [The Gauss valuation and the full tuple](GaussValuation.md)

Next · [Derivations, discrete valuations and residue maps](NormalizedPlaces.md)
