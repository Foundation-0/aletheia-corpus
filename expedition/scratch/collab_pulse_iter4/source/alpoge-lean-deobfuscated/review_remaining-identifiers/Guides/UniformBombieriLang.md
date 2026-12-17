# Uniform Bombieri–Lang, one cover and three consequences

The key object is a cover of the points by irreducible sets that admit no nontrivial general-type quotient in the sense below. Once you know this cover, you can multiply equations to prove non-density or show that each piece contains at most one point. The two deductions need different hypotheses.

The [project-04 reading edition](../EntryPoints/project-04/UniformBombieriLang.lean#L37-L59) follows `Statements.UniformBombieriLangProved 4–22`. Eleven definition comparisons are reflexive. The final `w823025.w765667` uses a second reflexive equality with a conjunction of three theorem types. In `P.M99965 4–6` the three proofs are projections of `v566686` in `P.M84170 6–7`. This is a source walkthrough of the Alpöge–Anonymous–Claude release. The checks here concern file hashes and locations. They do not independently verify the mathematical inputs or rebuild Lean.

For a first pass, read [the statement](#what-is-uniform) and then [the short deductions](#the-short-deductions-worth-reading-first). Each deduction starts from the same cover.

| Question | Where the proof answers it |
| --- | --- |
| How does one cover give both non-density and a point count? | Compare [the generic points](#which-generic-point-does-each-argument-use), then follow [the product of equations](#one-polynomial-for-the-whole-cover) and [the one-point argument](#why-each-piece-contributes-at-most-one-point). |
| Where does the cover come from? | Start with [the height estimate](#how-regular-ratios-bound-the-height-of-a-specialization). Follow [the obstruction on a fibre power](UniformBombieriLang/RecursiveCut.md#how-the-lattice-model-gives-the-obstruction-on-a-fibre-power) to [a separator for one point](UniformBombieriLang/RecursiveCut.md#from-an-obstruction-on-a-fibre-power-to-a-single-point-separator). |
| How does the proof control the field of definition? | Look at [coefficient replacement](UniformBombieriLang/BoundedGenerators.md#how-coefficient-replacement-bounds-the-relation-degree-from-below), [independent field copies](UniformBombieriLang/FibrePowers.md#why-independent-copies-give-the-universal-relation-inclusion) and [descent to the original field](UniformBombieriLang/FinalBound.md#descending-the-component-and-image-bounds-to-the-original-field). |
| Why can the same bound work for every input of a given size? | Follow [the recursive cut](UniformBombieriLang/RecursiveCut.md#how-the-recursive-cut-controls-both-the-number-and-the-degree), [the component bound](UniformBombieriLang/FinalBound.md#bounding-irreducible-components-via-universal-equations) and [the final estimate](UniformBombieriLang/FinalBound.md#the-final-common-ackermann-bound). |

## What is uniform?

Read `Statements.UniformBombieriLang 66–74, 86–100`. Fix an algebraically closed field $k$ of characteristic zero and $N\le\sigma$. Choose a set $t\subseteq k$ algebraically independent over $\mathbb Q$ and put $\Omega=\mathbb Q(t)$. Take an intermediate field $K$ between $\Omega$ and $k$ with module rank at most $\sigma$ over $\Omega$. There is no finite size requirement on $t$.

The affine set $X\subseteq k^N$ is the common zero set of a family of polynomials over $k$ of total degrees at most $\sigma$. The family need not be finite. No coefficient height or field discriminant occurs in the final bound. Write $X(K)$ for the points of $X$ with every coordinate in $K$, even if the chosen equations have coefficients outside $K$. Every clause uses the same bound

$$
B=\operatorname{ack}(23,\sigma+1).
$$

- **Uniform.** If `Dominates e X` holds for some $e$, there is a polynomial over $k$ of degree at most $B$ vanishing on $X(K)$ and nonzero at some point of $X$. The witness $e$ may be arbitrarily large.
- **Lang.** Without the dominance assumption, $X(K)$ is covered by at most $B$ irreducible closed subsets $Z$ of $X$. Each is cut out in the ambient space in degree at most $B$, and none satisfies `Dominates e Z` for any $e$. The cover need only contain $X(K)$.
- **Count.** Suppose for every extension $L/k$ and every $\xi\in L^N$ satisfying every polynomial equation over $k$ that holds throughout $X$, the field $k(\xi)$ is of general type over $k$. Then $|X(K)|\le B$.

There is a crucial difference between the generic points in the first clause and the tuples in the third. For `Dominates e X`, the polynomials vanishing at $\xi$ must be **exactly** those vanishing on $X$. There must be $e$ numerators $a_i$ and one denominator $b$, all of degrees at most $e$, for which $W=k(a_i(\xi)/b(\xi):i<e)$ is of general type and strictly larger than the bottom intermediate field. This last test also rules out $b(\xi)=0$, since Lean's division by zero would give only zeros. For `Count` the implication goes one way. It applies to the generic point of every irreducible piece contained in $X$.

The definitions in `Statements.UniformBombieriLang 19–23, 42–48` explain the geometric language. Irreducibility requires relative closedness, nonemptiness and the test that a product vanishing everywhere forces one factor to vanish everywhere. General type requires a finitely generated field extension with a transcendence basis $z_i$, derivations $D_i$ satisfying $D_i(z_j)=\delta_{ij}$, an integer $m>0$ and $g\ne0$. Each of $g,gz_i$ must be regular in the following sense. In every discrete valuation ring $O$ of the field containing the base, the element must be expressible as $a\det(D_i(u_j))^m$ for $a,u_j\in O$.

## How regular ratios bound the height of a specialization

This step is [P.M29257 8–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29257.lean#L8-L53), with reading module [ExceptionalOrBoundedSpecialization](../Edition/P/UniformPoints/E/ExceptionalOrBoundedSpecialization.lean#L14-L59). The first theorem (`w338592`) uses a monotone function $G$ and the projective level estimate of P.M93700. Its inputs include a tuple $x$ of length $M\le g$ generating a general-type field $K/\mathbb Q$, a selected transcendence basis $x\circ T$ of length $n$, and a size-$`g`$ algebraic relation for every coordinate. Here the integer polynomial has total degree at most $`g`$ and the sum of the absolute values of its coefficients is at most $2^g$. The specialized tuple $y$ lies in a number field $F$ with degree and absolute discriminant at most $`g`$. The kernel inclusion $I(x)\subseteq I(y)$ allows $y$ to satisfy additional equations.

**Regular ratios and the projective site (lines 13–27).** The map $T$ is injective because $x\circ T$ is algebraically independent, so $n\le M\le g$. The hypothesis $2^{2^{g+12}}\le m$ therefore gives $2^{2^{n+12}}\le m$ and $m>0$. The call to `exists_regular_independent_ratios` (P.M68881, original `w229921`) gives derivations $D_i$ dual to the chosen transcendence basis, and nonzero regular elements $f_0,\ldots,f_n$ whose ratios $f_i/f_0$ for $1\le i\le n$ are algebraically independent. The next call (original `w257994`) packages these derivations as a basis of the derivation space, with the same values $D_i$.

The site has projective coordinates $(1,x_0,\ldots,x_{M-1})$, with the selected indices shifted by one. This preserves field generation and the chosen transcendence basis. Put $q=m+g+1$. The original coordinates have algebraic relations of size at most $g\le q$, and the added coordinate $1$ has the relation $X_{\mathrm{none}}-1$ of size one. Thus the entire site satisfies the size-$`q`$ predicate. In particular, the proof does not suppose that $x$ has bounded arithmetic height.

**The local condition (lines 28–36).** For each valuation appearing in the projective estimate, the proof obtains the discrete-valuation condition from the supplied adapted-basis input, using the residue tuple of length $n-1$ and finite generation of $K$. The auxiliary regularity lemma `exists_unit_coords_regular_quotient` (P.M68881, original `w674872`) then supplies coordinates $u_j$ of valuation one and

$$
J_D(u)=\det\bigl(D_r(u_j)/u_j\bigr)_{1\le r,j\le n}\ne0,
\qquad f_i/J_D(u)^m\in O.
$$

Here $O$ is the valuation subring, with multiplicative valuation. In that lemma, the original regular expression is $`f_i=a\det(D_r(v_j))_{1\le r,j\le n}^{\,m}`$ with $a,v_j\in O$. A coordinate of valuation strictly less than one is replaced by $1+v_j$. A unit coordinate is unchanged. Derivatives remain unchanged, and all resulting coordinates have valuation one. Hence replacing ordinary by logarithmic derivatives does not change the determinant's valuation. Nonvanishing follows from $f_i\ne0$ and $m>0$. The quotient has the valuation of $a$ and belongs to $O$. Back in P.M29257 the determinant of the site's matrix equals $J_D(u)$ by transpose invariance of the determinant and equality of the two derivation families. With the constant form $1$ and exponent zero, this is precisely the local domination condition used by the projective estimate.

**Specialization and elimination of the counting term (lines 37–45).** Apply the projective level estimate with size parameter $`q`$, one form $B_0=1$, exponent $e_0=0$, and specialized coordinates $(1,y)$. The nonzero-form condition holds because the constant form evaluates to one. The counting term vanishes. At each place, a witness for the constant equation would have to satisfy an impossible condition at index zero. The finite sum over that empty proposition vanishes.

For an integer polynomial in the extended coordinates, substitute $1$ for its first variable to obtain a polynomial over $\mathbb Q$ in the remaining coordinates. The evaluation identity of P.M68881 (original `w754557`) identifies its evaluation with evaluation of the extended polynomial. The kernel inclusion $I(x)\subseteq I(y)$ then transfers any vanishing relation on $(1,x)$ to $(1,y)$. This proves the specialization condition without requiring equality of the kernels.

**The two branches (lines 46–50).** The exceptional branch yields an integer polynomial relation on $y\circ T$ with size parameter $G(q)$. By monotonicity of $G$ and $g+1\ge1$, this is at most the final parameter $G(q+g)(g+1)$. The nonexceptional branch, after removing the counting term, gives the projective height bound

$$
h(1,y)\le G(q+[F:\mathbb Q])\bigl(1+\log|\operatorname{disc}(F)|\bigr).
$$

Each coordinate height $h(y_i)$ is bounded by $h(1,y)$ using the projection to $(y_i,1)$. Since $[F:\mathbb Q]\le g$, $|\operatorname{disc}(F)|\le g$ and $\log r\le r$ for $r\ge0$ in the source's real-log convention, the result is

$$
h(y_i)\le G(m+(g+1)+g)(g+1).
$$

The second theorem (original `w864067`, lines 51–53) takes $m=2^{2^{g+12}}$ and $G(v)=\operatorname{ack}(19,v+5)$, the precise function in the recursive projective level estimate. The resulting alternative uses

$$
C(g)=\operatorname{ack}\bigl(19,2^{2^{g+12}}+(g+1)+g+5\bigr)(g+1).
$$

The final `bound` lemma of P.M68881 proves $C(g)\le\operatorname{ackIterate}(19,100,g)$ by the indexed `Control` arithmetic. This is the growth requirement of `ExceptionalOrBoundedHeight` (P.M16746 26–28). The inputs for adapted valuation bases and the recursive projective estimate come from earlier parts of the published proof. The regular ratio generation is traced below.

**Where the regular ratios come from.** The ratio construction is [exists_regular_independent_ratios](../Edition/P/UniformPoints/R/RegularRatiosAndEffectiveHeightTools.lean#L93-L132) in P.M68881. It first replaces the base field by its algebraic closure $\Omega$ in $K$. The transcendence basis and the general type hypothesis survive this change.

A supplied frame input gives derivations dual to the basis. The generation input says that ratios $a/b$ of regular elements generate $K$ over $\Omega$. First find a nonzero regular $g$. When $n=0$, take $g=1$. For $n>0$, if every regular element were zero, every generating ratio would be zero. The generated field would be $\Omega$ itself, contradicting the transcendence of the first basis element.

Now $a/b=(a/g)/(b/g)$. Both $a/g$ and $b/g$ lie in $\{u : ug \text{ is regular}\}$, so this set also generates $K$ over $\Omega$. Inside it there is a transcendence basis of $K$ over $\Omega$. It has $n$ elements $e_1,\ldots,e_n$, by equality of transcendence degrees. Set $f_0=g$ and $f_i=e_ig$. Each $f_i$ is nonzero and regular, and the ratios $f_i/f_0$ are the $e_i$, hence algebraically independent.

Regularity over $\Omega$ restricts to regularity over the original base field. Let $O$ be a valuation ring of $K$ containing the base field. Every element of $\Omega$ is algebraic over the base field, hence integral over $O$. Since $O$ is integrally closed, it contains $\Omega$. The frame input, the generation input and base change stability are used at their statements.

**Why the derivations form a basis.** The packaging step is [exists_basis_eq_derivations](../Edition/P/UniformPoints/R/RegularRatiosAndEffectiveHeightTools.lean#L79-L92) in P.M68881. For linear independence, apply a relation $\sum_i c_iD_i=0$ to the basis element $z_j$. Duality, $D_i(z_j)=\delta_{ij}$, leaves $c_j=0$.

For spanning, the chain rule writes any derivation $\delta$ as $\sum_i \delta(z_i)D_i$. Both sides agree on every element once the values on the transcendence basis match. The chain rule step is used at its statement. The resulting basis has the same values $D_i$, which is why the determinant in the local condition does not change.

**Why setting the first coordinate to one commutes with evaluation.** The evaluation identity is [aeval_dehomogenize_one](../Edition/P/UniformPoints/R/RegularRatiosAndEffectiveHeightTools.lean#L152-L159) in P.M68881. It is proved by induction on the polynomial. Constants and sums are immediate. For a product with a variable, the first variable is replaced by $1$ on both sides.

Every other variable is replaced by the matching coordinate. So substituting $1$ for the first variable and then evaluating at $x$ gives the same value as evaluating at $(1,x)$. This is the step that moves a vanishing relation from $(1,x)$ to $(1,y)$ through the kernel inclusion.

- [Weighted sections and field generators](UniformBombieriLang/WeightedSections.md). What changes when the coefficient field grows?
- [Regular sections and Galois descent](UniformBombieriLang/GaloisDescent.md). How can one recover the original section space and bound its automorphisms?
- [Denominators and scaled powers](UniformBombieriLang/ScaledPowers.md). Which local bounds put all the relevant powers in a finite-dimensional span?
- [The local Jacobian estimate](UniformBombieriLang/LocalJacobian.md). How does a unit derivative give control of derivations on the local ring?
- [Wronskians and Cartier operators](UniformBombieriLang/Cartier.md). Which independence and span statements survive reduction?
- [Adapted bases and regularity at every valuation](UniformBombieriLang/Regularity.md). How do local derivative estimates give a homogeneous determinant certificate?

## Where the cover comes from

1. **Obtain a height alternative.** In `P.M29257 8–16, 28–53` the proof uses the generation of the field by ratios of regular forms for $m\ge 2^{2^{n+12}}$ (`P.M45545 17`) and the height input with $G(g)=\operatorname{ack}(19,g+5)$ (`P.M93700 35`). It puts a leading $1$ in front of the specialized tuple and shows the counting term for the constant equation vanishes. In `P.M16746 26–28` a tuple generating a general-type field over $\mathbb Q$ comes with bounded algebraic descriptions relative to selected basis coordinates. A specialization respecting its relations in a number field of degree and absolute discriminant at most $`g`$ either has a bounded relation on those coordinates or has every coordinate of bounded logarithmic height. The chosen bound is $G(2^{2^{g+12}}+(g+1)+g)(g+1)$.
2. **Vary the equations.** The intermediate results in `P.M16746 54–63` use several points in the same fibre. First the coefficients and a generic array of points together generate a field containing a nontrivial general-type subfield. Then a polynomial in the coefficients and the array vanishes on rational specializations satisfying the parameter relations, yet stays nonzero on at least one array in the given fibre. In `P.M65767 22–48, 52–63` the proof reduces a family of equations to finitely many, treats coefficients as additional variables and applies this machinery to obtain a cut for equations over $\Omega$. The composition of inputs is visible in `P.M93940 20–30`.
3. **Cut repeatedly.** In `P.M24442 43–101, 120–131` the induction requires $N<\operatorname{ht}(I_Z)+n$ on each irreducible piece. Split into components. Keep a component with no dominance witness. Otherwise intersect it with the new equation, preserving all relevant points. This is a proper cut because the equation is nonzero somewhere on the component. Every resulting irreducible piece has a strictly larger prime vanishing ideal, so the height increases by at least one and the recursion can use $n-1$. The call starts at $s+1$ for ambient dimension at most $s$.
4. **Recover the finite extension.** In `P.M93769 111–120` a linear map from $k^{N\sigma}$ to $k^N$ lets each $K$-coordinate tuple lift to an $\Omega$-coordinate tuple. Cover the inverse image and take the Zariski closures of the linear images. The proof transports any hypothetical dominance witness on such a closure back to the corresponding piece. The separate bound on the equations of these closures appears in `P.M16746 64–66`. Finally `P.M87477 7–20` obtains a cover with at most $a$ pieces of degree bound $b$ and $ab+a+b\le B$.

- [Taylor estimates and residue bases](UniformBombieriLang/TaylorCharts.md). How does the proof choose local coordinates and lift a basis from the residue field?
- [Bounds for polynomial operations](UniformBombieriLang/AlgebraicBounds.md). How does one keep bounds through elimination and the choice of a point in a fibre?
- [From heights to one equation](UniformBombieriLang/HeightDichotomy.md). Where do the height estimates produce a polynomial on the model?
- [General type in a tower of fields](UniformBombieriLang/FieldTowers.md). How are the witnesses on the base and the fibre combined?
- [Field embeddings and specialization](UniformBombieriLang/Specialization.md). What ensures that specialization preserves the general-type witness?
- [The Gauss valuation and the full tuple](UniformBombieriLang/GaussValuation.md). How does the parameter valuation extend to the other coordinates?
- [Bounded charts and adapted places](UniformBombieriLang/BoundedCharts.md). Which valuation tests single out the adapted place?
- [Derivations, discrete valuations and residue maps](UniformBombieriLang/NormalizedPlaces.md). How do the chart equations lead to the ramification and inertia calculation?
- [Lifting residue sections](UniformBombieriLang/ResidueSections.md). How are powers of sections lifted through a rational variable?
- [Dimension growth in the residue field](UniformBombieriLang/ResidueDimension.md). How does the distinguished residue map carry the growth condition through induction?
- [Logarithmic residues and descent](UniformBombieriLang/LogResidues.md). Where do the other valuation places and the ramification weights enter?
- [Generators of bounded degree](UniformBombieriLang/BoundedGenerators.md). How do coefficient replacement, logarithmic derivatives and trace estimates control the degree?
- [Determinant ratios and graded spans](UniformBombieriLang/DeterminantRatios.md). How does Frobenius extraction reduce the degree of a witness?
- [Taylor vanishing and intermediate fields](UniformBombieriLang/IntermediateFields.md). How does a high order of vanishing produce an intermediate field?
- [Scalar derivations and determinant ratios](UniformBombieriLang/ScalarDerivations.md). Which derivations have to act by scalars, and why does that matter for the field extension?
- [Order of vanishing and the box estimate](UniformBombieriLang/OrderOfVanishing.md). What connects the order of the Taylor expansion with the size of a box?
- [Weighted coefficients and high-order series](UniformBombieriLang/HighOrderSeries.md). How do high-order series produce a large family over an intermediate field?
- [Section bounds and generic fibre powers](UniformBombieriLang/FibrePowers.md). How does the proof pass from local charts to relations among independent copies?
- [Trace and relations between fibres](UniformBombieriLang/FibreRelations.md). Which coefficient bounds allow polynomial relations to pass from one fibre to another?
- [The lattice obstruction and the recursive cut](UniformBombieriLang/RecursiveCut.md). How does a relation on a fibre power separate one point?
- [Components, images and the final bound](UniformBombieriLang/FinalBound.md). How do the degree and coefficient bounds fit into a single Ackermann estimate?

## The short deductions worth reading first

For **Uniform**, choose a generic tuple for $X$. Every covering piece has a defining equation nonzero at that tuple, since otherwise it would equal $X$ and inherit the forbidden dominance witness. Multiply these equations. The product still evaluates nontrivially at the generic tuple, vanishes on the cover and has degree at most $ab$. See `P.M93769 72–84`.

For **Count**, choose a generic tuple for each piece $Z$. If its coordinate field were larger than $k$, the coordinate polynomials and denominator $1$ would witness `Dominates N Z` by the count hypothesis. Thus each generic coordinate equals some scalar $c_i\in k$. Each equation $X_i-c_i=0$ holds on all of $Z$. This forces any two of its points to coincide, giving the bound $a$ in `P.M93769 85–110`.

Use parts 5 and 6 of the [source archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and the [inventory command](../CONTRIBUTING.md#trace-the-mathematics) to follow the two deductions and the recursion.

```sh
python3 scripts/inventory.py --read . project-04 P.M93769 | cat -n | sed -n '72,120p'
python3 scripts/inventory.py --read . project-04 P.M24442 | cat -n | sed -n '43,101p'
```

## Which generic point does each argument use?

<!-- passage-translation:start -->
The common input is a [cover](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L23)
of $P$ by **at most** $c$ pieces $Z\subseteq X$, each cut out in degree at
most $d$. No piece satisfies [the dominance condition](../Edition/P/AdditionalResults/U/UniformGeneralTypePointBounds.lean#L18-L21)
at any parameter. The two arguments use this last fact differently.
All line numbers below refer to project 04, `P.M93769`.

### One polynomial for the whole cover

[The polynomial argument](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L78-L90)
(`v879284`, lines 72–84) starts from a witness that $X$ satisfies the
dominance condition. This gives a tuple $\xi$ at which a polynomial
vanishes exactly when it vanishes throughout $X$.

For each $Z$, choose a defining equation $A_Z$ with
$A_Z(\xi)\ne0$. Why must one exist? If every defining equation vanished
at $\xi$, all would vanish on $X$. They cut out $Z$, so $X\subseteq Z$.
Together with $Z\subseteq X$ this would give $Z=X$, contradicting the
absence of dominance for $Z$ (lines 77–79).

Put $A=\prod_Z A_Z$. Its total degree is at most $cd$. At every point of
$P$ at least one factor vanishes. At **the same tuple $\xi$ for all
factors**, the product is nonzero. If $A$ vanished throughout $X$, it
would vanish at $\xi$ too. Thus some point of $X$ escapes the hypersurface
(lines 80–84).

### Why each piece contributes at most one point

[The counting argument](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L91-L116)
(`v655071`, lines 85–110) assumes that $k(\xi)$ is of general type for
every tuple over an extension field satisfying all the equations of $X$.
Here the implication goes **one way**. The tuple may satisfy extra equations.

Now choose a generic tuple $\xi$ for **one piece $Z$**. Its equations
include those of $X$ since $Z\subseteq X$ (lines 89–92). The hypothesis
therefore gives the general-type condition on $k(\xi)$. If this field
were strictly larger than $k$, we could use the $N$ coordinate polynomials
and denominator $1$ as witnesses for dominance of $Z$ at parameter $N$.
Their values generate $k(\xi)$, and the degree checks are immediate
(lines 93–101). This is forbidden, so $k(\xi)=k$.

For each $i$, write $\xi_i=c_i$ with $c_i\in k$. The equation
$X_i-c_i=0$ holds at the generic tuple of $Z$ and therefore at every
point of $Z$. Any two points agree in every coordinate (lines 102–110).
With at most $c$ pieces, the cover gives $|P|\le c$.
<!-- passage-translation:end -->

## How the bounded generic tuple is chosen

The generic-point input in the fibre construction is `heightNoetherNormalization` ([P.M16746 31–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L31-L32), original `w273120`). Its proof is [P.M70673 45–97](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70673.lean#L45-L97), original `w853816`, reading `generic_point_principle_of_framework`. Let $K$ be an uncountable algebraically closed extension of $\overline{\mathbb Q}$, let $\iota$ be a finite index set with $d=|\iota|$, and let $t\in K^\iota$. The statement takes a monotone function $G:\mathbb N\to\mathbb N$ with $m\le G(m)$ for every $m$. Put $R=\overline{\mathbb Q}[X_i:i\in\iota]$ and write $I(z)$ for the kernel of evaluation of $R$ at a tuple $z$.

The target is a tuple $\xi\in K^\iota$ with $I(\xi)\subseteq I(t)$, such that every polynomial satisfying `productCoeff (G n)` and vanishing at $t$ belongs to $I(\xi)$. The additional requirement `BoundedDefectTuple n ξ` means $d\le n$ and that $I(\xi)$ is generated by its members satisfying `productCoeff n`. These are bounds on both total degree and the permitted algebraic coefficients. The proof does not claim that the full kernels $I(\xi)$ and $I(t)$ are equal. The stated upper bound for $n$ is the $(d+1)$-st iterate in the recurrence

$$
b_0=d,\qquad b_{j+1}=U(30,G(b_j)).
$$

In [P.M70673 37–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70673.lean#L37-L43), original `w736350`, the evaluation kernel $I(t)$ is prime. Given an ideal $J\subseteq I(t)$ generated by polynomials of size $G(m)$ with $d\le m$, choose a minimal prime $\mathfrak q$ over $J$ lying inside $I(t)$. The supplied tuple-and-ideal closure bound, used with an empty auxiliary index set, gives bounded generators for $\mathfrak q$ at size $U(30,G(m))$. This is the step that accounts for the factor $U(30,-)$ in the recurrence.

The induction at stage $j$ has two alternatives (lines 53–54). Either the desired tuple already exists with $n\le b_j$, or there is a prime ideal $\mathfrak p\subseteq I(t)$ generated by its size-$`b_{j+1}`$ members and of height at least $j$. For $j=0$, take the ideal generated by all size-$`G(d)`$ polynomials vanishing at $t$ and apply the preceding minimal-prime step. Height at least zero is automatic. A previously successful tuple stays successful because $b_j\le b_{j+1}$.

In the prime-ideal branch, test whether all size-$`G(b_{j+1})`$ relations of $t$ lie in $\mathfrak p$ (lines 68–72). If so, realize $\mathfrak p$ as an evaluation kernel $I(\xi)$ in $K$ and take $n=b_{j+1}$. This realization is [P.M66159 7–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M66159.lean#L7-L29), original `v602423` and `gen`. The coefficient field is countable, so the fraction field of the polynomial ring modulo $\mathfrak p$ is countable. The uncountable algebraically closed field $K$ has an infinite transcendence basis over the coefficient field. A transcendence basis of that countable fraction field embeds into it. The resulting injection on the algebra generated by the basis extends to the whole fraction field by algebraic closedness. The images of the residue classes of the variables then give the tuple with precisely kernel $\mathfrak p$.

Otherwise, choose a size-$`G(b_{j+1})`$ polynomial vanishing at $t$ but not in $\mathfrak p$ (lines 73–76). Add all such bounded vanishing relations to $\mathfrak p$ by taking the sum with the ideal generated by the size-$`G(b_{j+1})`$ relations of $t$. The old generators have size $b_{j+1}\le G(b_{j+1})$, so the sum is generated at the new input size. It is still contained in $I(t)$. Apply the minimal-prime step again, now with $m=b_{j+1}$, obtaining $\mathfrak q\subseteq I(t)$ with bounded generators at size $b_{j+2}$. Since the missing relation lies in $\mathfrak q$ but not in $\mathfrak p$, the inclusion $\mathfrak p\subsetneq\mathfrak q$ is strict. The prime-height inequality gives $\operatorname{ht}(\mathfrak q)\ge\operatorname{ht}(\mathfrak p)+1\ge j+1$ (lines 77–93).

At stage $d+1$ the prime-ideal alternative is impossible. Every prime of $R$ has height at most $d$, by the Krull dimension of a polynomial ring over a field (lines 29–35 and 94–97). Thus the successful tuple exists with $n\le b_{d+1}$, exactly the stated iterated bound. Compare [the reading proof](../Edition/P/UniformPoints/B/BoundedGenerationOfVanishingIdeals.lean#L23-L103) and [the prime-realization lemma](../Edition/P/UniformPoints/G/GenericPointsInLargeFields.lean#L13-L35).
