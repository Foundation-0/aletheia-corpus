# From heights to one equation

[Uniform Bombieri–Lang](../UniformBombieriLang.md) · [Short deductions](../UniformBombieriLang.md#the-short-deductions-worth-reading-first)

## Which field and fibre-power bounds enter the three point estimates?

Six project-04 modules state the estimates that the next proof combines. Here is where the proof uses each one.

- The final theorem in the next section, [P.M93940 34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93940.lean#L34) ([reading 39](../../Edition/P/UniformPoints/U/UniformLangAndCountingAssembly.lean#L39)), proves `Uniform3 ∧ Lang2 ∧ Count2`, defined in [P.M27893 6–12](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27893.lean#L6-L12) ([reading 11–17](../../Edition/P/UniformPoints/A/AckermannPointBoundStatements.lean#L11-L17)), from the height input `ExceptionalOrBoundedHeight`. The proposition `PointBoundsFromFieldInputs` at [P.M16746 67](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L67) ([reading 72](../../Edition/P/UniformPoints/E/EffectivePointBoundStatements.lean#L72)) has the same conclusion.
- `generalTypeSubfieldInPowers` of [P.M78811 6–10](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M78811.lean#L6-L10) ([reading 12–16](../../Edition/P/UniformPoints/G/GeneralTypeSubfieldAfterPowers.lean#L12-L16)) is a hypothesis of five propositions in P.M16746, at lines 54, 57, 62, 66 and 67, among them `GeneralTypeSubfieldOfFiberPower` ([P.M16746 54–56](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L54-L56), [reading 59–61](../../Edition/P/UniformPoints/E/EffectivePointBoundStatements.lean#L59-L61)). It is also the first argument of `exists_general_type_algebraic_cover` at [P.M19827 533–548](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L533-L548) ([reading 538–553](../../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L538-L553)). It is proved as `general_type_subfield_in_powers` at [P.M91425 25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M91425.lean#L25) ([reading 30](../../Edition/P/UniformPoints/L/LieAndHeightPointBoundAssembly.lean#L30)) by the implication chain `FiberPowerBoundFromGrowthBases` of P.M00897.
- `BoundedAlgebraicPresentation` of [P.M00897 34–35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M00897.lean#L34-L35) ([reading 40–41](../../Edition/P/UniformPoints/L/LieDomainReductionStatements.lean#L40-L41)) is a hypothesis of `BoundedGeneralTypePresentation` at [P.M16746 49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L49) ([reading 54](../../Edition/P/UniformPoints/E/EffectivePointBoundStatements.lean#L54)).
- The ratio map `ratioOfLinearForms` and the degree `lastGeneratorDegree` of P.M63038 appear in `GeneralTypeFromSpecialization` and `ConstancyOfGeneralTypeSubfields` ([P.M16746 33–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L33-L41), [reading 38–46](../../Edition/P/UniformPoints/E/EffectivePointBoundStatements.lean#L38-L46)). They also appear in P.M87057.
- Five propositions from [P.M63038 14–39](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63038.lean#L14-L39) ([reading 20–45](../../Edition/P/UniformPoints/S/SpecializationOfGeneralTypeSubfields.lean#L20-L45)) appear as hypotheses in three proofs. The minimal relation degree and bounded rational basis assumptions enter the parameterization at [P.M87057 178–241](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87057.lean#L178-L241) ([reading 184–247](../../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L184-L247)). The isolated-point estimate gives the degree bound in `degree_bound_of_iso_input` at [P.M12507 6–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M12507.lean#L6-L15) ([reading 12–21](../../Edition/P/UniformPoints/I/IsomorphismDrivenDegreeBound.lean#L12-L21)). Adding component counts and uniqueness on fibres gives `scaled_chart_comparison_of_component_bounds` at [P.M45208 8–52](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45208.lean#L8-L52) ([reading 13–57](../../Edition/P/UniformPoints/T/ThetaSpecialSetAssembly.lean#L13-L57)). The theorem at [P.M16681 6](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16681.lean#L6) ([reading 11](../../Edition/P/UniformPoints/F/FiniteDegreeBoundInstance.lean#L11)) proves `polynomialMapDegreeBound` directly. All ten propositions of P.M63038 are discharged in [P.M23543 15–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M23543.lean#L15-L24) ([reading 20–29](../../Edition/P/UniformPoints/G/GeneralTypeCertificateAssembly.lean#L20-L29)). The implication `TM` gives the affine presentation bounds. `SectionGrowthBoundsFromAffinePresentation` uses them to bound the number of fields via section growth.
- P.M16746 imports P.M58522, but none of its declarations names `IrreducibleCoverFromFramework`. That proposition is proved by `uniform_points_of_context_capacity` at [P.M12089 5–6](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M12089.lean#L5-L6) ([reading 10–11](../../Edition/P/AdditionalResults/U/UniformPointContextCapacityBound.lean#L10-L11)).

In these applications $k$ has characteristic zero. The predicate `GeneralType2` describes fields of general type. For a field $K$ over $k$, `GeneralType2 k K` says that $K$ is finitely generated over $k$. It also asks for a transcendence basis $z_1,\dots,z_n$ with dual derivations ($D_i z_j=\delta_{ij}$), an integer $m>0$ and $g\ne0$ such that $g$ and every $g z_i$ are regular $m$-forms. A set $X\subseteq k^N$ is *cut out in weight* $\delta$ if it is the common zero set of some (possibly infinite) set of polynomials of total degree $\le\delta$. A *generic point* of $X$ below is a tuple $\xi\in L^N$ with $P(\xi)=0\iff P|_X=0$ for all $P$. Its kernel is a proper prime ideal, so it exists only for nonempty irreducible $X$.

### The three point bounds (P.M27893)

`Uniformly2 p` ([P.M27893 6–8](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27893.lean#L6-L8), [reading 11–13](../../Edition/P/UniformPoints/A/AckermannPointBoundStatements.lean#L11-L13)) quantifies over the following data.

- an algebraically closed field $k$ of characteristic zero and natural numbers $N\le\sigma$,
- a subset $t\subseteq k$ that is algebraically independent over $\mathbb Q$ (it may be infinite),
- an intermediate field $K$ between $\mathbb Q(t)$ and $k$ with $\operatorname{rank}_{\mathbb Q(t)}K\le\sigma$,
- a set $X\subseteq k^N$ cut out in weight $\sigma$.

For all such data it asserts $p(B,K,X)$ with $B=\operatorname{ack}(23,\sigma+1)$, which depends only on $\sigma$. Bounding the cardinal $\operatorname{rank}$ by a natural number forces $K$ to be finite over $\mathbb Q(t)$. The $K$-points are $`X(K)=\{x\in X: x_i\in K\text{ for all }i\}`$ (`points2`).

- `Uniform3` (line 9) applies if `Dominates2 e X` holds for some natural number $e$. Such a witness gives a generic point $\xi$ of $X$ and $e$ polynomials $a_i$ and $b$ of degree $\le e$. The field $W=k(a_i(\xi)/b(\xi))$ must strictly contain $k$ and be of general type. Thus $b(\xi)\ne0$, since division by zero in Lean would make all the generators zero. For such $X$ there is $P$ with $\deg P\le B$ that vanishes on $X(K)$ but not on all of $X$.
- `Lang2` (line 10) covers $X(K)$ by at most $B$ sets $Z$. Each $Z$ is closed and irreducible in $X$ (`Irred2 X Z`, hence $Z\subseteq X$) and cut out in weight $B$, and no $Z$ has a dominance witness of any degree $e$.
- `Count2` (lines 11–12) bounds $`\#X(K)\le B`$ under a hypothesis. Let $L$ be any extension of $k$ and $\xi\in L^N$ any tuple at which every polynomial vanishing on $X$ vanishes. Then $k(\xi)$ must be general type. The hypothesis covers every such $\xi$, not only generic points, so it also applies to points of $X$ itself (take $L=k$).

### Independent copies (P.M78811)

`generalTypeSubfieldInPowers` uses a tower $k\subseteq\Omega\subseteq R$ with $\operatorname{char}k=0$. The base field can be arbitrary subject to the relative algebraic closure condition below. The data are $s,q,d$, a tuple $t\in\Omega^q$, a tuple $y\in R^d$, an element $\theta\in R$ and a polynomial $P\in k[x_\ast,x_1,\dots,x_{q+d}]$, where $x=(\theta,t,y)$. The hypotheses are:

- $k$ is algebraically closed in $\Omega$ and $\Omega$ is algebraically closed in $R$ (`FinitenessOverClosure`);
- $R$ is general type over $\Omega$;
- $t$ is a transcendence basis of $\Omega/k$ and $y$ is one of $R/\Omega$;
- $k(x)=R$;
- $P\ne0$, $P(x)=0$ and $q+d+\deg P\le s$.

The conclusion holds for every $n\ge\operatorname{ack}(8,s+1)$ and every $L$ with compatible $\Omega$- and $k$-algebra structures. Let $\iota_1,\dots,\iota_n:R\to L$ be $\Omega$-embeddings that form an independent compositum, meaning that their images generate $L$ and $`\operatorname{trdeg}_\Omega L=n\operatorname{trdeg}_\Omega R`$. Then some intermediate field $W$ of $L/k$ is general type over $k$ and $L$ is algebraic over $\Omega(W)$. P.M19827 uses this with exactly $n=\operatorname{ack}(8,s+1)$ and with $R$ an intermediate field $D$.

### The Lie-domain chain (P.M00897)

P.M00897 defines 15 propositions, five of them with parameters. [P.M91425 15–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M91425.lean#L15-L24) ([reading 20–29](../../Edition/P/UniformPoints/L/LieAndHeightPointBoundAssembly.lean#L20-L29)) proves the ten without parameters, and line 25 applies `FiberPowerBoundFromGrowthBases` to deduce the fibre-power statement.

- `BoundedAlgebraicPresentation k s z` (lines 34–35) requires $|\sigma|\le s$, that $z$ is a transcendence basis of $K/k$ and that $[K:k(z)]\le s$. It also requires some $\theta$ with $k(z,\theta)=K$ and `Db k z s ![θ]`: for a fixed $\varphi\ne0$, at every valuation ring over $k$ the height of $\theta$ times the valuation of $\varphi$ is at most the $s$-th power of the height of $z$. Because $K=k(z)(\theta)$ is finite over $k(z)$, the Mathlib convention $\operatorname{finrank}=0$ for infinite extensions plays no role here.
- `GeneralTypeSubfieldExists k s` (lines 41–42) is the existential analogue of P.M78811. It applies when $\Omega$ is finitely generated over $k$ with transcendence basis $t$, $\Omega$ is algebraically closed in $R$, $R$ is general type over $\Omega$, and $(y,D)$ satisfies the frame hypothesis `TranscendenceBasisWithDualDerivations`. If $(t,y)$ has a bounded algebraic presentation of size $s$ over $k$, then *some* $n$ with $0<n\le\operatorname{ackIterate}(6,100^3(s+1),s)$ works for every independent compositum of $n$ copies.
- `FiberPowerBoundFromGrowthBases` (line 44) is the implication
  `generalTypeRatiosGenerate → lieDomainOverQBar → GrowthBasisOverFinitelyGeneratedExtensions → SubfieldExistenceFromGrowthBasis → generalTypeSubfieldInPowers`.
  It is proved by `fiber_power_bound_of_growth_bases` at [P.M57393 9–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M57393.lean#L9-L26) ([reading 14–31](../../Edition/P/UniformPoints/C/CoordinateComparisonAndGaloisAssembly.lean#L14-L31)), which is not traced here. The middle premises pass through `GrowthFunctionBasis k Q` (lines 30–31), a ratio-generating basis of width $m\le2^{2^{|\kappa|+14}}$ with a `Good` commutator bound. `lieDomainOverQBar` (line 32) gives it over $\overline{\mathbb Q}$ with $Q=0$, and `GrowthBasisOverFinitelyGeneratedExtensions` (line 33) transfers it to finitely generated $k\supseteq\overline{\mathbb Q}$ with $\operatorname{trdeg}\le Q$. `SubfieldExistenceFromGrowthBasis` (line 43) is `GrowthFunctionBasis k s → GeneralTypeSubfieldExists k s`.

Each use of `HasUniformBound` depends on its namespace. P.M00897 uses $\operatorname{ackIterate}(6,100^d)$, the definition imported by P.M58522 uses $\operatorname{ackIterate}(7,100^d)$, and P.M16746 uses a two-parameter bound.

### Degree, component and subfield bounds (P.M63038)

Let $\iota$ be a finite index set.

- `polynomialMapDegreeBound` (lines 14–15) concerns a field $K$ over $k$ with $K=k(x)$, $x\in K^\iota$, and polynomials $g_i\in k[\iota]$ of degree $\le\delta$. If the values $g_i(x)$ are algebraically independent, then $\operatorname{finrank}_{k(g(x))} K\le(\delta+1)^{|\iota|}$. The monomial count in P.M71471 explains the exponent.
- `BezoutIsolatedPoints` (lines 16–17) and `componentCountBound` (lines 18–19) take $k$ algebraically closed and $X$ the zero set of any set $T$ of polynomials of degree $\le\delta$. The first bounds by $(\delta+1)^{|\iota|}$ the number of points $x\in X$ isolated by some $q$, meaning $q(x)\ne0$ and $x$ is the only point of $X$ where $q\ne0$. The second gives at most $(2\delta+4)^{|\iota|}$ irreducible closed sets with union exactly $X$.
- `ForAllCutOutTuples` (lines 20–21) quantifies over the following data. $k$ algebraically closed, $X\subseteq k^N$ cut out in weight $\delta$, and a generic point $\xi$ of $X$ with $k(\xi)=L$.
- `lastGeneratorDegree k w` (line 22) is the `natDegree` of the minimal polynomial of $w_\ast$ over $k(w_o:o\in\sigma)$. By the Mathlib convention it is $0$ when $w_\ast$ is transcendental.
- `ratioOfLinearForms β c o` (line 29) is the ratio $\sum_l c(o,l)\beta_l\big/\sum_l c(\ast,l)\beta_l$. In Lean this definition returns a field element.

Lean uses $a/0=0$. We indicate where a nonzero denominator is an explicit hypothesis.

- `minimalRelationDegreeBound` (lines 23–25) is stated over cut-out tuples. Fix $c\ge\delta$ and polynomials $a_o,b$ of degree $\le c$, and put $w_o=a_o(\xi)/b(\xi)$. Suppose $`(w_o)_{o\in\sigma}`$ is algebraically independent and $`w`$ is not. Then the relation ideal of $`w`$ is principal, $`(R)`$, with $`\deg_{x_\ast}R=`$ `lastGeneratorDegree k w` and $\deg R\le(N+1)(c+2)^N$.
- `boundedRationalTranscendenceBasis` (lines 26–28) assumes `generalTypeRatiosGenerate`. Take any general-type $W$ over $k$, given as an abstract field, with at least one $k$-embedding into $L$. Then there are $d\le N$ and generators $w_\ast,w_1,\dots,w_d$ of $W$, where $w_1,\dots,w_d$ is a transcendence basis. For *each* embedding $j$ there are $a,b$ of degree $\le(\delta+2)^{2^{N+16}}$ with $b(\xi)\ne0$ and $j(w_o)=a_o(\xi)/b(\xi)$.
- `generalTypeSpecializes` (lines 30–32) has the following hypotheses: $k$ algebraically closed, $K/k$ finitely generated, and $j:K\to L$ with $L=F(j(K))$ and $\operatorname{trdeg}_F L=\operatorname{trdeg}_k K$. The data are $\eta$ generating $F$ and a coefficient tuple $p\in k^\pi$ satisfying every $k$-relation of $\eta$. The coefficients $p$ build $`w`$ in $K$, and the coefficients $\eta$ build $w'$ in $L$. Further hypotheses are a nonzero denominator for $`w`$, independence of $`w`$ away from $\ast$, dependence of $w'$, and $\operatorname{lastGeneratorDegree}(w')\le\operatorname{lastGeneratorDegree}(w)$. Then $k(w)$ general type implies $F(w')$ general type.
- `generalTypeFiberUnique` (lines 33–36) has the following data: $k$ algebraically closed, $L$ finitely generated over $k$, $Z\subseteq k^\pi$ irreducible and $R$ with coefficients in $k[\pi]$ whose specialization vanishes at $w(p)$ whenever the denominator is nonzero. Then $p\mapsto k(w(p))$ is constant on the points of $Z$ where the following hold: the denominator and the specialized $R$ are nonzero, $`(w(p)_o)_{o\in\sigma}`$ is independent, $\deg_{x_\ast}R\le$ `lastGeneratorDegree`, and $k(w(p))$ is general type.
- `GeneralTypeSubfieldCount` (line 37) assumes `generalTypeRatiosGenerate`. It bounds the number of general-type intermediate fields of a cut-out $L$ by $2^{(\delta+2)^{2^{2N+24}}}$. As an `encard` bound it includes finiteness.

*Proof outline.* P.M45208 derives `GeneralTypeSubfieldCount` from `componentCountBound`, `minimalRelationDegreeBound`, `boundedRationalTranscendenceBasis` and `generalTypeFiberUnique`. P.M12507 derives `minimalRelationDegreeBound` from `BezoutIsolatedPoints`. Neither proof is traced here.

### Field and embedding counts (P.M36075)

`GeneralTypeFieldAndEmbeddingBounds B k L` ([P.M36075 6–7](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M36075.lean#L6-L7), [reading 11–12](../../Edition/P/UniformPoints/G/GeneralTypeFieldCountingBounds.lean#L11-L12)) has two parts. At most $B$ intermediate fields of $L/k$ are general type. For every general-type $W$ over $k$, at most $B$ $k$-embeddings $W\to L$ exist, counted by `ENat.card`, so infinitely many count as $\top$. Two propositions use this predicate.

- `GeneralTypeBoundsOfAffinePresentation` (lines 8–9) states it with $B=2^{(\delta+2)^{2^{2N+24}}}$ for every cut-out tuple.
- `FieldCountFromSectionGrowth` (lines 10–12) takes $k$ algebraically closed, $L/k$ general type, a transcendence basis $z\in L^n$ with dual derivations $D$, and eventual growth $`\dim_k\operatorname{span}\{g:\text{regular }j\text{-form}\}\le v j^n`$. Under these it states the predicate with $B=2^{(v+2)^{2^{4n+44}}}$. The dimension is `finrank`, which is $0$ for an infinite-dimensional span. At such $j$ the growth hypothesis therefore holds automatically.

In P.M63038, `TM` (line 38) turns a subfield count into bounds for affine presentations. Its type is `generalTypeRatiosGenerate → FiniteGeneralTypeEmbeddings → GeneralTypeSubfieldCount → GeneralTypeBoundsOfAffinePresentation`. `SectionGrowthBoundsFromAffinePresentation` (line 39) is `generalTypeRatiosGenerate → GeneralTypeBoundsOfAffinePresentation → FieldCountFromSectionGrowth`. Together these implications pass from subfield counts to bounds for both fields and embeddings.

### The irreducible-cover implication (P.M58522)

`IrreducibleCoverFromFramework` ([P.M58522 7](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M58522.lean#L7), [reading 12](../../Edition/P/UniformPoints/I/ImportedIrreducibleCoverImplication.lean#L12)) is an implication. Its premise is the imported `fiberIdealAndSubspaceBounds`, which bounds minimal primes and generators of fibre ideals and generators of certain subspaces. Its conclusion is `W.BoundedIrreducibleCover`. It gives a decomposition into irreducible closed sets. There is $c(\sigma)\le\operatorname{ackIterate}(7,100^2,\sigma)$ with the following property. For $k$ algebraically closed, of characteristic zero and uncountable, every $X\subseteq k^N$ with $N\le\sigma$ cut out in weight $\sigma$ is the union of at most $c(\sigma)$ sets $Z$. Each $Z$ is irreducible and closed in $X$ and cut out in weight $c(\sigma)$.

### How the ten propositions are discharged (P.M23543)

P.M23543 consists of twelve one-line theorems, [P.M23543 15–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M23543.lean#L15-L26) ([reading 20–31](../../Edition/P/UniformPoints/G/GeneralTypeCertificateAssembly.lean#L20-L31)). Line numbers in this subsection are archive lines unless marked as reading lines. Lines 15–24 prove the ten propositions of P.M63038 using imported lemmas, sometimes with results from earlier lines. Lines 25–26 apply lines 23 and 24 respectively to prove the two certificates `GeneralTypeBoundsOfAffinePresentation` and `FieldCountFromSectionGrowth`, which are described above under P.M36075.

| Line | Theorem | Proves | Through |
| --- | --- | --- | --- |
| 15 | `finrank_le_of_independent_evaluations` | `polynomialMapDegreeBound` | `finrank_adjoin_image_bound_holds`, [P.M16681 6](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16681.lean#L6) ([reading 11](../../Edition/P/UniformPoints/F/FiniteDegreeBoundInstance.lean#L11)) |
| 16 | `first_joint_condition2` | `BezoutIsolatedPoints` | `first_joint_of_inputs`, [P.M50880 7–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50880.lean#L7-L17) ([reading 12–22](../../Edition/P/UniformPoints/L/LinearDescentFromGenericPoint.lean#L12-L22)), from line 15 and `vertex_pairing_input` |
| 17 | `bounded_irreducible_decomposition` | `componentCountBound` | `component_count_of_linear_descent`, [P.M30008 9–27](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30008.lean#L9-L27) ([reading 14–32](../../Edition/P/UniformPoints/C/ComponentCountFromLinearDescent.lean#L14-L32)), from line 16 |
| 18 | `bounded_principal_relation` | `minimalRelationDegreeBound` | `degree_bound_of_iso_input`, [P.M12507 6–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M12507.lean#L6-L15) ([reading 12–21](../../Edition/P/UniformPoints/I/IsomorphismDrivenDegreeBound.lean#L12-L21)), from line 16 |
| 19 | `bounded_general_type_generators` | `boundedRationalTranscendenceBasis` | `box_section_comparison_of_inputs`, [P.M74744 12–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M74744.lean#L12-L42) ([reading 18–48](../../Edition/P/UniformPoints/B/BoxSectionComparisonAssembly.lean#L18-L48)), from line 18 and three outside inputs |
| 20 | `general_type_of_parameter_extension` | `generalTypeSpecializes` | `specialization_bound_of_inputs`, [P.M92118 6–10](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M92118.lean#L6-L10) ([reading 12–16](../../Edition/P/UniformPoints/S/SpecializationAssembly.lean#L12-L16)), from five outside inputs |
| 21 | `general_type_parameters_subsingleton` | `generalTypeFiberUnique` | `fiber_bound_of_compatible_tensor_coordinates`, [P.M99527 8–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99527.lean#L8-L48) ([reading 13–53](../../Edition/P/UniformPoints/F/FiberDifferentialAssembly.lean#L13-L53)), from line 20 and two outside inputs |
| 22 | `joint_presentation_consequence` | `GeneralTypeSubfieldCount` | `scaled_chart_comparison_of_component_bounds`, [P.M45208 8–52](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45208.lean#L8-L52) ([reading 13–57](../../Edition/P/UniformPoints/T/ThetaSpecialSetAssembly.lean#L13-L57)), from lines 17, 18, 19 and 21 |
| 23 | `tm_of_presentation_bounds` | `TM` | `teichScale`, [P.M20994 14–67](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M20994.lean#L14-L67) ([reading 20–73](../../Edition/P/UniformPoints/P/PrimeRelationZeroTransfer.lean#L20-L73)), from lines 17, 18, 19 and one outside input |
| 24 | `fixed_prime_is_homogeneous_linear` | `restrictTo` | `restricts_of_homogeneous_coefficients`, [P.M85480 33–51](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M85480.lean#L33-L51) ([reading 39–57](../../Edition/P/UniformPoints/T/TranscendenceRelationSetup.lean#L39-L57)), from one outside input |
| 25 | `generic_point_certificate` | `GeneralTypeBoundsOfAffinePresentation` | line 23 applied to `ratio_generation_certificate`, `uniform_and_finite_embeddings.2` and line 22 |
| 26 | `derivation_growth_certificate` | `FieldCountFromSectionGrowth` | line 24 applied to `ratio_generation_certificate` and line 25 |

The degree bound (line 15) gives the isolated-point bound (line 16). That bound gives both the component count (line 17) and the minimal relation degree (line 18). The relation degree gives bounded generators (line 19). Separately, specialization (line 20) gives uniqueness on fibres (line 21). Lines 17, 18, 19 and 21 together give the subfield count (line 22). Line 23 proves the implication `TM` and line 24 proves `restrictTo`; neither is a bound by itself. Line 25 feeds the subfield count (line 22) into `TM`, and line 26 feeds line 25 into `restrictTo`. Line 24 uses none of the earlier lines.

*Outside inputs.* `vertex_pairing_input` at [P.M50321 31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50321.lean#L31) ([reading 36](../../Edition/P/UniformPoints/S/SymplecticAndLocalPairingInputs.lean#L36)) has type `UniformPoints2.heightNoetherNormalization`. It is defined as `UniformPoints2.TranscendenceHeights.generic_point_principle_of_framework`, which is not traced here. `ratio_generation_certificate` at [P.M22716 78](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22716.lean#L78) ([reading 84](../../Edition/P/UniformPoints/U/UniformCertificateAssembly.lean#L84)) proves `CertificateWiring.generalTypeRatiosGenerate`; P.M22716 is treated separately. The `UniformBounds2.Top` theorems are short proofs of named `UniformBounds2` propositions.

| Theorem | Proves | Location |
| --- | --- | --- |
| `analytic_frame_coordinates2` | `AnalyticFrameCoordinates` | [P.M30292 63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L63) ([reading 68](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L68)) |
| `adapted_basis_properties` | `adaptedBasisProperties` | [P.M30292 64](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L64) ([reading 69](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L69)) |
| `theta_coordinate_derivative_relations` | `derivationPreservationEtaleAdjoin` | [P.M30292 66](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L66) ([reading 71](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L71)) |
| `dense_period_subspace_is_top3` | `GeneralTypeStableUnderBaseChange` | [P.M30292 72](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L72) ([reading 77](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L77)) |
| `twisted_tensor_addition_and_spans` | `BaseChangeProperties2` | [P.M30292 82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L82) ([reading 87](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L87)) |
| `comparison_of_descent_and_theta` | `GeneralTypeBasisSpecialization` | [P.M30292 127](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L127) ([reading 132](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L132)) |
| `arithmetic_frame_comparison_input` | `ValuationExtensionExistence` | [P.M30292 129](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L129) ([reading 134](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L134)) |
| `basis_degree_of_algebraic_span` | `gaussLemmaStatement` | [P.M53619 13](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53619.lean#L13) ([reading 20](../../Edition/P/AdditionalResults/T/TopLevelFinitenessAssembly.lean#L20)) |
| `uniform_and_finite_embeddings` | `RegularSubfieldCount ∧ FiniteGeneralTypeEmbeddings` | [P.M53619 20–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53619.lean#L20-L21) ([reading 27–28](../../Edition/P/AdditionalResults/T/TopLevelFinitenessAssembly.lean#L27-L28)) |
| `general_type_subfield_descent` | `GeneralTypeSubfieldsDescend` | [P.M53619 22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53619.lean#L22) ([reading 29](../../Edition/P/AdditionalResults/T/TopLevelFinitenessAssembly.lean#L29)) |
| `polynomial_reduction_properties` | `DerivationSpaceProperties` | [P.M40064 46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40064.lean#L46) ([reading 52](../../Edition/P/AdditionalResults/U/UniformBoundsAndConditionalLangAssembly.lean#L52)) |

Line 25 uses only the second conjunct of `uniform_and_finite_embeddings`.

*The degree bound (P.M16681).* `finrank_adjoin_image_bound_holds` passes all its arguments to `finrank_le_of_degree_bound` at [P.M71471 20–51](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71471.lean#L20-L51) ([reading 26–57](../../Edition/P/UniformPoints/D/DegreeBoundForPolynomialImages.lean#L26-L57)). That lemma takes fields $k$ and $K$ with $K$ a $k$-algebra, a finite type $\iota$, $x\in K^\iota$, polynomials $g_i\in k[\iota]$ for $i\in\iota$ and $\delta\in\mathbb N$. Its hypotheses are `adjoin k (range x) = ⊤`, `totalDegree` $g_i\le\delta$ for every $i$, and algebraic independence of the values $g_i(x)$ over $k$. Its conclusion is $\operatorname{finrank}_{k(g(x))}K\le(\delta+1)^{|\iota|}$. There are exactly as many $g_i$ as variables. The lemma needs no characteristic hypothesis; `polynomialMapDegreeBound` adds `CharZero k` through `ForAllFieldExtensions`. The bound is on `finrank`, which Mathlib sets to $0$ for an infinite extension, and the Lean statement does not assert finiteness separately. The proof is by contradiction and compares two monomial counts, as noted above for P.M71471.

*Isolated points (P.M50880).* `BezoutIsolatedPoints` ([P.M63038 16–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63038.lean#L16-L17) ([reading 22–23](../../Edition/P/UniformPoints/S/SpecializationOfGeneralTypeSubfields.lean#L22-L23))) quantifies over algebraically closed $k$ of characteristic zero, finite $\iota$, $\delta$, and a set $T$ of polynomials, each of `totalDegree` $\le\delta$. With $X$ the common zero set of $T$, it bounds the `encard` of the isolated points of $X$ by $(\delta+1)^{|\iota|}$. Since `encard` of an infinite set is $\top$, the bound includes finiteness. `UniformPoints2.heightNoetherNormalization` ([P.M19671 46–47](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19671.lean#L46-L47) ([reading 52–53](../../Edition/P/UniformPoints/G/GaussValuationsAndChartPlaces.lean#L52-L53))) quantifies over fields $k$ of characteristic zero, extensions $K$, finite $\iota$ and $\xi\in K^\iota$. It gives $n\le|\iota|$ and $y\in K^n$ with four properties. The $y_i$ are algebraically independent over $k$. Each $y_i$ lies in the $k$-linear span of the $\xi_l$ (`toFamily2 k ξ`). For every valuation subring $O$ of $K$ containing the image of $k$ (`Over k O`), `ht ξ O = ht y O`. Here `ht b O` is `max 1 (maxValuation2 O b)` ([P.M32657 20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L20) ([reading 26](../../Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L26))). Every $\xi_l$ is integral over $k[y]$. The proposition of the same name in P.M16746 ([P.M16746 31–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L31-L32) ([reading 36–37](../../Edition/P/UniformPoints/E/EffectivePointBoundStatements.lean#L36-L37))) is a different statement.

`reduction_main` ([P.M67452 34–97](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M67452.lean#L34-L97) ([reading 39–102](../../Edition/P/UniformPoints/I/IsolatedPointIntegrality.lean#L39-L102)), statement at archive lines 34–38) assumes $k$ algebraically closed and $\iota$ finite. Its field $K$ is a fraction field of $k[\iota]$ with compatible scalar towers. It has five hypotheses for given $\delta,B\in\mathbb N$:

- `fd`: for every $g:\iota\to k[\iota]$ with all degrees $\le\delta$ whose images in $K$ are algebraically independent, $\operatorname{finrank}_{k(g)}K\le B$;
- `no`: for every finite set of polynomials there are $n$ and algebraically independent $y\in K^n$ in the $k$-span of their images, with each image integral over $k[y]$;
- `d`: every polynomial of a possibly infinite set $T$ has degree $\le\delta$;
- $P$ is a `Finset` of points;
- `h`: each $x\in P$ is a zero of $T$, and some $u$ has $u(x)\ne0$ and vanishes at every other zero of $T$.

The conclusion is `P.card ≤ B`. Hypothesis `no` bounds neither $n$ nor any height.

`first_joint_of_inputs` sets $K$ to `FractionRing (MvPolynomial ι k)` and uses the generic point $x$ = `algebraMap ∘ X`. The identity `e` states `aeval x g = algebraMap g` for every polynomial $g$. The goal is an `encard` bound, so the proof applies `encard_le_of_finset_card_le` ([P.M67452 99–103](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M67452.lean#L99-L103) ([reading 104–108](../../Edition/P/UniformPoints/I/IsolatedPointIntegrality.lean#L104-L108))). That lemma states that if every `Finset` $P\subseteq s$ has `P.card ≤ B`, then `s.encard ≤ B`. Each such $P$ is bounded by `reduction_main` with $B=(\delta+1)^{|\iota|}$. Hypothesis `no` comes from `heightNoetherNormalization`, applied with the finite set $T$ as index type and $\xi_t$ the image of $t$. The proof discards the bound $n\le|T|$ and the height equality. Hypothesis `fd` comes from `polynomialMapDegreeBound` applied to $x$. Its premise `adjoin k (range x) = ⊤` holds because every element of $K$ is a quotient $p/q$ (`IsFractionRing.div_surjective`). By `e`, $p/q$ equals $p(x)/q(x)$, which lies in $k(x)$ by `mem_adjoin_range_iff`. Rewriting with `e` turns $g_i(x)$ into the image of $g_i$, which matches `fd`. Both inputs need characteristic zero; it comes from the quantifier `ForAllAlgClosedCharZero` in the statement of `BezoutIsolatedPoints`.

*Specialization (P.M92118).* `specialization_bound_of_inputs` introduces the data of `generalTypeSpecializes` ([P.M63038 30–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63038.lean#L30-L32) ([reading 36–38](../../Edition/P/UniformPoints/S/SpecializationOfGeneralTypeSubfields.lean#L36-L38))). The first are an unnamed `IsAlgClosed k` hypothesis, `fg` ($K/k$ finitely generated) and `fr`. Here `fr` is `GridBoundary F j` ([P.M32657 30–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L30-L31) ([reading 36–37](../../Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L36-L37))), meaning $F(j(K))=L$ and `Algebra.trdeg F L = Algebra.trdeg k K`. Then come $\beta,i,p,\eta$, the ratio tuples $w$ and $w'$, `top` ($k(\eta)=F$) and `le` (`defectIdeal k η ≤ defectIdeal k p`). The last hypotheses are `n` (the denominator of $w$ is nonzero), `hN` ($w\circ$`some` independent over $k$), `hnSpec` ($w'$ not independent over $F$) and `gt`. The `lastGeneratorDegree` hypothesis is bound to `_` and is not used.

It then applies `general_type_of_specialization` ([P.M31416 65–121](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31416.lean#L65-L121) ([reading 71–127](../../Edition/P/UniformPoints/V/ValuationLiftOfIndependence.lean#L71-L127)), statement at archive lines 65–70). That lemma assumes `CharZero k`, `IsAlgClosed k`, `fg`, `fr`, `Finite π` and `Fintype σ`. It takes a field $R$ with scalar towers $F\subseteq R\subseteq L$, $k\subseteq R\subseteq L$ and $k\subseteq F\subseteq R$. It also takes $p:\pi\to k$ and $\eta:\pi\to F$ with $k(\eta)=F$. Its further hypotheses are as follows, writing $\operatorname{val}_O$ for `O.valuation`.

- `h0`: every polynomial relation of $\eta$ over $k$ vanishes at $p$;
- $w:\text{Option }\sigma\to K$, $v:\text{Option }\sigma\to R$ with $F(v)=R$;
- `c`: for every valuation subring $O$ of $L$ with $\operatorname{val}_O(j(a))=1$ for $a\ne0$ and $j(K)\subseteq O$, if $\operatorname{val}_O(\eta_l-p_l)<1$ for all $l$ then $\operatorname{val}_O(v_o-j(w_o))<1$ for all $o$;
- $w\circ$`some` independent over $k$, $v$ not independent over $F$, and $k(w)$ general type.

Its conclusion is `GeneralType2 F R`. The five `UniformBounds2` inputs are passed through unchanged. The proof splits on whether $\eta_l=p_l$ for all $l$ ([P.M31416 77](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31416.lean#L77) ([reading 83](../../Edition/P/UniformPoints/V/ValuationLiftOfIndependence.lean#L83))). If they are equal, the proof uses the trivial valuation ring and `GeneralTypeStableUnderBaseChange`. The other branch uses `ValuationExtensionExistence` ([P.M31416 86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31416.lean#L86) ([reading 92](../../Edition/P/UniformPoints/V/ValuationLiftOfIndependence.lean#L92))), `adaptedBasisProperties` ([P.M31416 88](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31416.lean#L88) ([reading 94](../../Edition/P/UniformPoints/V/ValuationLiftOfIndependence.lean#L94))), `gaussLemmaStatement` ([P.M31416 91](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31416.lean#L91) ([reading 97](../../Edition/P/UniformPoints/V/ValuationLiftOfIndependence.lean#L97))) and `GeneralTypeBasisSpecialization` ([P.M31416 117](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31416.lean#L117) ([reading 123](../../Edition/P/UniformPoints/V/ValuationLiftOfIndependence.lean#L123))), together with `GeneralTypeStableUnderBaseChange` again.

The five definitions are

* `ValuationExtensionExistence` at [P.M32657 103–104](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L103-L104) ([reading 109–110](../../Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L109-L110))
* `adaptedBasisProperties` at [P.M32657 44–47](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L44-L47) ([reading 50–53](../../Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L50-L53))
* `gaussLemmaStatement` at [P.M89480 11–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89480.lean#L11-L14) ([reading 17–20](../../Edition/P/AdditionalResults/S/SubfieldDescentAndFinitenessPipeline.lean#L17-L20))
* `GeneralTypeBasisSpecialization` at [P.M57935 8–12](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M57935.lean#L8-L12) ([reading 14–18](../../Edition/P/AdditionalResults/U/UniformBoundsDeductionPipeline.lean#L14-L18))
* `GeneralTypeStableUnderBaseChange` at [P.M32657 70](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L70) ([reading 76](../../Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L76))

The arguments are matched as follows. $R$ is `adjoin F (range w')` and $v$ is $w'$ viewed inside $R$. The instance `IsScalarTower k R L` is built by `rfl` at [P.M92118 8](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M92118.lean#L8) ([reading 14](../../Edition/P/UniformPoints/S/SpecializationAssembly.lean#L14)); no other instance is supplied explicitly. `h0` follows from `le`, since `defectIdeal k y` is the kernel of `aeval y` ([P.M33801 14–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M33801.lean#L14-L15) ([reading 20–21](../../Edition/P/AdditionalResults/P/PolarizedDynamicalSystemDefinitions.lean#L20-L21))). $F(v)=R$ is `UniformBounds2.ValuationSpecialization.gen w'` ([P.M76575 47–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M76575.lean#L47-L48) ([reading 53–54](../../Edition/P/AdditionalResults/V/ValuationSpecializationOfPoints.lean#L53-L54))). Hypothesis `c` comes from `valuation_sub_ratio_lt_one_of_coeff_close` ([P.M31416 27–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31416.lean#L27-L38) ([reading 33–44](../../Edition/P/UniformPoints/V/ValuationLiftOfIndependence.lean#L33-L44))), applied for each $o$. That lemma fixes $O$ with the same two conditions, $\beta:\rho\to K$, $a,b:\rho\to k$ and $a',b':\rho\to F$. It assumes $\operatorname{val}_O(a'_l-a_l)<1$ and $\operatorname{val}_O(b'_l-b_l)<1$ in $L$ for all $l$, and $\sum_l b_l\beta_l\ne0$. It concludes $\operatorname{val}_O\big(\sum a'_l j(\beta_l)/\sum b'_l j(\beta_l)-j(\sum a_l\beta_l/\sum b_l\beta_l)\big)<1$. It assumes nothing about the denominator $\sum b'_l j(\beta_l)$. The tuples are $a=p\circ i(\text{some }o)$, $a'=\eta\circ i(\text{some }o)$, the same with `none` for $b,b'$, and `n` for the nonzero denominator. Then `hN` is passed directly. Non-independence of $v$ follows from `hnSpec`. If $v$ were independent in $R$, then `AlgebraicIndependent.map'` along the injective inclusion $R\to L$ would make $w'$ independent.

## How the height input reaches the three conclusions

The intermediate assembly in [P.M93940 20–34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93940.lean#L20-L34) is a chain of applications of earlier theorems. Its single explicit height input in the final declaration is `w085426 : v805736`, the alternative of [P.M16746 26–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L26-L28) (reading name `ExceptionalOrBoundedHeight`). The table traces how this height alternative enters the final point count. It lists direct calls within P.M93940 only.

| Original declaration (line) | Reading name | Direct dependencies within P.M93940 |
| --- | --- | --- |
| `w969305` (20) | `lattice_model_of_height_bound` | height input |
| `w682375` (21) | `height_noether_normalization` | none |
| `w226404` (22) | `general_type_specialization` | none |
| `w739165` (23) | `dominance_of_parameter_relations` | `w226404` |
| `w714944` (24) | `connected_projection_consequence` | none |
| `w188317` (25) | `minimal_prime_bounded_points` | none |
| `w421287` (26) | `bounded_subfield_presentation` | `w714944`, `w188317` |
| `w299770` (27) | `bounded_general_type_presentation` | none |
| `w986313` (28) | `bounded_general_type_point_tuple` | `w421287`, `w299770` |
| `w638255` (29) | `point_bound_of_lattice_model` | `w986313`, `w421287`, `w969305` applied to the height input |
| `w897703` (30) | `dominated_chart_bound` | `w682375`, `w739165`, `w638255` applied to the height input |
| `w230295` (31) | `component_and_image_bounds` | none |
| `w043545` (32) | `period_representation_of_chart_bounds` | `w897703` applied to the height input, `w230295` |
| `w615590` (33) | `point_bound_of_period_representation` | `w043545` applied to the height input, `w230295` |
| `w056387` (34) | `uniform_lang_and_count_bounds` | `w615590` applied to the height input |

A row marked “none” uses results from earlier modules. The Lean result types explain the role of each step, which can be hard to see from the names alone.

Line 28 proves `GeneralTypeSubfieldOfFiberPower` (P.M16746 54–56): a bounded array in a fibre realizes the common relations of arrays in that fibre, and its coordinates together with the parameters generate a field containing a nontrivial general-type subfield. Line 29 uses that result, the bounded presentation of line 26 and the lattice-model result of line 20 to obtain `PolynomialObstructionOnFiberPower` (P.M16746 57–59). The resulting polynomial is nonzero on one array and vanishes on all arrays satisfying the rational specialization conditions. The height input first enters this part of the proof through line 20.

Line 30 then combines the generic-point principle, dominance transfer, and the obstruction to obtain the bounded separator for equations with coefficients in the field generated by independent parameters. Line 32 applies the recursive cover theorem to that separator and the component bound. Line 33 applies the finite-extension assembly to the resulting cover and the same component-and-image bound. Its result still takes the two general-type inputs required by P.M16746 67. Line 34 supplies those inputs explicitly (original `w287517` and `v440608`, reading names `ratio_generation_certificate` and `general_type_subfield_in_powers`). This completes the conjunction of the three conclusions.

See the [reading assembly](../../Edition/P/UniformPoints/U/UniformLangAndCountingAssembly.lean#L25-L39).

## How the height dichotomy gives a polynomial on the model

The first arrow of the assembly is [P.M09286 9–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09286.lean#L9-L26), original `v663616`, reading name `shearedGrading`. The result is the predicate `LatticeModel` ([P.M16746 29–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L29-L30)). For a bounded tuple $w:\sigma\to K$ whose generated field over $\overline{\mathbb Q}$ is of general type and not the bottom intermediate field, it provides a polynomial $P$ over $\overline{\mathbb Q}$ outside the evaluation kernel of $`w`$. This polynomial vanishes at every tuple $y$ with coordinates in the designated exceptional field at $g$ and with evaluation kernel containing that of $`w`$. The size bound controls both total degree and coefficients.

Let $C$ be the function supplied by the height dichotomy. The exact choices at lines 10–13 are

$$
h=U(40,g+g),\qquad b=C(h)+h,\qquad B(g)=U(4,b).
$$

Here $U(i,s)$ is the iterated growth function in the proof. The proof constructs the bound on $B(g)$ using [P.M69354 59–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69354.lean#L59-L61), namely $U(i,s)\le\operatorname{ackIterate}(7,21i,s)$, and the given bound on $C$. The indexed `Control` composition and addition rules yield the required bound $\operatorname{ackIterate}(19,100^2,g)$, without requiring monotonicity of $C$.

### The rational field used for the height alternative

The source first constructs a field generated over the rationals,
rather than applying the height input directly to the field over
$\overline{\mathbb Q}$. In the following let $k_0=\overline{\mathbb Q}$,
and write $I_k(t)$ for the evaluation kernel of the tuple $t$
over a coefficient field $k$.

**Restricting to a generated field.**
In [P.M73880 14–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73880.lean#L14-L21),
`v121055` starts with an arbitrary tuple $y:\iota\to K$
in a field of characteristic zero.
Let $E$ be the subfield closure of its range in $K$, let
$j:E\to K$ be the inclusion, and let $x_i\in E$ be the same
coordinate with its membership in the subfield attached.
Then $j\circ x=y$. The source proves $\mathbb Q(x)=E$,
where the intermediate field generated by $x$ is taken inside $E$.
Indeed the image of this intermediate field under inclusion
is a subfield of $K$ containing every coordinate of $y$.
By the defining minimality of the subfield closure, it contains $E$.
For an arbitrary element of $E$, membership in that image supplies
a preimage in $\mathbb Q(x)$ with the same value in $K$;
injectivity of the inclusion identifies the preimage with the
original element. This proves the required top-field equality.
The construction introduces no algebraic closure or choice
of a new algebraically independent tuple.

**Selecting a finite transcendence basis by coordinate indices.**
In [P.M73880 22–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73880.lean#L22-L28),
`v469795` assumes a finite tuple $y$ generating $K/k$.
The top-field equality makes the extension algebraic over the
algebra generated by $y$. The transcendence-basis existence
theorem chooses a subset $S\subseteq\operatorname{range}y$
that is a transcendence basis.
This set is finite because the coordinate range is finite.
Choose an enumeration $\operatorname{Fin}(r)\simeq S$,
and for each enumerated element choose a coordinate index
$\phi(i)$ at which that element occurs.
The equality of the two tuples, one enumerating $S$ and
one given by $y\circ\phi$, transports the basis property.
Thus the source returns an index map
$\phi:\operatorname{Fin}(r)\to\iota$,
not only a set of elements of the ambient field.
This is needed for using the same coordinate positions in a
rational model and in its specializations.
Algebraic independence of the resulting tuple implies that
the selected indices are distinct.

The evaluation lemma `w838459` at
[P.M73880 29–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73880.lean#L29-L31)
works for any homomorphism $j:A\to B$ between characteristic-zero
fields. It is compatible with their rational algebra structures.
For a rational polynomial $P$ one has

$$
P(j\circ x)=j(P(x)).
$$

Because $j$ is injective, vanishing on the two tuples is equivalent.
No assertion of equality between evaluation ideals over
different coefficient fields is made.

**Constructing the model and its integer relation certificates.**
In [P.M73880 34–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73880.lean#L34-L61), the lemma
`w539151` starts with a bounded-defect tuple $w:\sigma\to K$
generating $K$ over $`k_0`$, with $K/k_0$ of general type.
Let $e:\operatorname{Fin}(|\sigma|)\simeq\sigma$.
The first construction supplies $E$, $j:E\to K$ and $x$
with $j\circ x=w\circ e$ and $\mathbb Q(x)=E$.
Apply the coordinate-basis lemma to $w\circ e$ over $`k_0`$;
write its basis as $w\circ e\circ T$ for
$T:\operatorname{Fin}(n)\to\operatorname{Fin}(|\sigma|)$.
The basis is independent, so $T$ is injective and $n\le|\sigma|$.

The size hypothesis on $`w`$ gives both $|\sigma|\le g$ and
the bounded evaluation-ideal predicate at $g$.
The coordinate-size-and-ideal input is the third implication of
`w511577` in [P.M89610 56–57](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89610.lean#L56-L57).
For the pair of index sets in the present application,

$$
|\sigma|+n\le 2g.
$$

The proof enlarges the bounded-defect budget of $`w`$ from $g$
to $g+g$, and supplies the independence of the selected basis,
the inclusion of its range in the full coordinate range,
and algebraicity of every $w_{e(l)}$ over the selected basis field.
The last property follows from the transcendence-basis property.
Consequently the input gives, for each $l$, a nonzero integer
polynomial $H_l$ in the option variables with the prescribed
bounded-integer-polynomial predicate at $h=U(40,g+g)$,
and the identity

$$
H_l(w_{e(l)},w\circ e\circ T)=0.
$$

The distinguished variable corresponds to the coordinate $l$;
the other variables correspond to the selected basis.
These certificates come from the bounded relation input,
not from an estimate of the coefficients of an arbitrary
minimal polynomial chosen after constructing $E$.

Pull this identity back along $j$. The integer algebra maps
are compatible with $j$, and the equality $j\circ x=w\circ e$
identifies both option tuples, including their distinguished
coordinates. Since $j$ is injective,

$$
H_l(x_l,x\circ T)=0.
$$

The polynomial itself is unchanged: its nonzero condition
and size predicate are inherited directly from the certificate.
Thus every $x_l$ has the required bounded algebraic description
relative to $x\circ T$.

**Why the same positions give a basis over the rationals.**
In $K$, the image $j\circ x\circ T$ is independent over $`k_0`$.
Restrict scalars from $`k_0`$ to $\mathbb Q$ and use the
injectivity of $j$ to get independence of $x\circ T$ over $\mathbb Q$.
To show that this independent tuple is a transcendence basis of
$E/\mathbb Q$, the source shows that every $x_l$ is algebraic
over the algebra generated by $x\circ T$.
Otherwise the option independence criterion would make
$(x_l,x\circ T)$ independent over $\mathbb Q$.
Restricting the resulting vanishing test to integer coefficients
uses the injectivity of $\mathbb Z\to\mathbb Q$.
The nonzero integer relation $H_l$ just constructed contradicts
this independence.
All $x_l$ therefore lie in the algebraic closure in $E$
of the field generated by $x\circ T$.
Since the full tuple generates $E$, the whole extension is
algebraic over that field.
This proves maximality of the independent tuple in the form
of the source's transcendence-basis criterion.

Finally, to apply general-type descent `w825979` of
[P.M32657 79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L79-L79), the source supplies
finite generation of $E/\mathbb Q$ by $x$ and the two
conditions of `v810589` in
[P.M32657 30–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L30-L31).
The image $j(E)$ contains every $w_i$ since $e$ is surjective
and $j(x_l)=w_{e(l)}$.
Therefore $k_0(j(E))=K$ by the original generation hypothesis.
Moreover

```math
\operatorname{trdeg}_{k_0}K
=n=\operatorname{trdeg}_{\mathbb Q}E,
```

because the selected positions are transcendence bases over
the respective fields. These facts verify exactly the
generation and transcendence-degree conditions of the descent input.
The source invokes that input with general type of $K/k_0$
to conclude general type of $E/\mathbb Q$.
It does not infer general type merely from an equality of
transcendence degrees.

**Allowing an ambient field and transporting rational relations.**
The lemma `v452872` in
[P.M73880 63–89](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73880.lean#L63-L89)
does not require $`w`$ to generate its ambient $K$.
It instead sets $A=k_0(w)$ and regards each coordinate as an
element $u_i\in A$. Its inclusion $A\to K$ is injective.
The intermediate-field lifting identity proves $k_0(u)=A$;
compatibility of evaluation with the inclusion gives
$I_{k_0}(u)=I_{k_0}(w)$.
Thus the bounded-defect predicate for $`w`$ is also valid for $u$.
The previous model lemma applies to $u$, using the general-type
hypothesis on $A/k_0$ rather than on the ambient $K/k_0$.

The assumption $A\ne k_0$ ensures that the selected basis is
not empty. If $n=0$, its basis property would make $A/k_0$
algebraic. Since $`k_0`$ is algebraically closed, every element
of $A$ would lie in the image of $`k_0`$, making $A$ the bottom
intermediate field. This contradicts the hypothesis.
Accordingly the source writes the length as $n'+1$.
The new basis is independent in the ambient $K$ by injectivity
of $A\to K$.
The positive length permits use of the position $T(0)$ in
the exceptional-number branch below.

Now take $y:\sigma\to k_0$ satisfying
$I_{k_0}(w)\subseteq I_{k_0}(y)$, and a characteristic-zero
field $F$ with homomorphism $\varphi:F\to k_0$.
Assume the lifted tuple $y'$ satisfies $\varphi\circ y'=y\circ e$.
For $P\in\mathbb Q[X_{\operatorname{Fin}(|\sigma|)}]$ with
$P(x)=0$, first map its coefficients into $`k_0`$ and rename
the variables by $e$:

$$
Q=\operatorname{rename}_e(\operatorname{map}_{\mathbb Q\to k_0}P).
$$

The evaluation identities and $j\circ x=u\circ e$ give
$Q(u)=0$, hence $Q(w)=0$.
Kernel inclusion gives $Q(y)=0$.
Undo the renaming and coefficient mapping in this evaluation,
using $\varphi\circ y'=y\circ e$.
This yields $\varphi(P(y'))=0$, so $P(y')=0$ by injectivity.
Thus $I_{\mathbb Q}(x)\subseteq I_{\mathbb Q}(y')$.
This is precisely the relation condition for the rational height
alternative. No reverse inclusion or field homomorphism
from $E$ to $F$ is required.

### A single polynomial for both exceptional cases

In [P.M73880 91–110](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73880.lean#L91-L110),
`v122109` takes an independent subtuple $w\circ f$ with
$f:\operatorname{Fin}(n+1)\to\sigma$ and $|\sigma|\le b$.
Independence implies injectivity of $f$, hence
$n+1\le|\sigma|\le b$.
The ideal $`I_{k_0}(w)`$ is prime, being the kernel of evaluation
into a field.
The first prime-ideal product clause of the tuple-and-ideal
closure input, [P.M89610 52–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89610.lean#L52-L53),
applied at $U(2,b)$ with the extra index set empty, chooses

$$
P\notin I_{k_0}(w),\qquad
\operatorname{productCoeff}_{U(2,U(2,b))}(P).
$$

Every polynomial outside that prime ideal satisfying the
size predicate at $U(2,b)$ divides $P$.
The composition bound $U(2,U(2,b))\le U(4,b)$ gives the
stated size of the chosen $P$.
In particular the choice is made before any $y$ is specified.

For a specialized tuple $y$ in either exceptional case,
the source reduces the desired vanishing to constructing a
nonzero $Q$ on the selected positions with

$$
\operatorname{productCoeff}_{U(2,b)}(Q),\qquad Q(y\circ f)=0.
$$

In the exceptional-relation case the input gives a nonzero
integer polynomial $H$ with the bounded integer predicate
at $b$ and $H(y\circ f)=0$.
The integer-to-$`k_0`$ coefficient map is injective, so the
mapped $Q$ remains nonzero.
The polynomial-closure clause of
[P.M89610 29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89610.lean#L29-L29) bounds its size by $b+2$.
The inequalities $b+65536\le U(1,b)$ and
$b+65536\le U(2,b)$ from lines 93–94 allow weakening the
size bound to $U(2,b)$.
Vanishing is preserved by coefficient mapping.

In the exceptional-number case $a=y(f(0))$ satisfies the
exceptional-number predicate at $U(1,b)$.
Use the linear polynomial

$$
Q=C(a)-X_0.
$$

The constant term and the monomial with coefficient $-1$
satisfy the size predicate at $U(1,b)$, using the constant
and monomial lemmas and the bound for the integer $-1$.
There are two summands. The variable-count condition for the
sum closure is satisfied since $n+1+2\le b+2\le U(1,b)$.
Sum closure gives size $U(1,U(1,b))\le U(2,b)$.
Evaluating at the constant tuple with value $a+1$ gives $-1$,
which proves $Q\ne0$ in the source.
At $y\circ f$ the value of $X_0$ is $a$, so the polynomial vanishes.

For either choice, $`\operatorname{rename}_f Q`$ is outside
$`I_{k_0}(w)`$: otherwise evaluation on $w\circ f$ would vanish,
and algebraic independence would imply $Q=0$.
Injective renaming preserves the size predicate at $U(2,b)$.
The common-polynomial divisibility clause now gives a
factorization $P=(\operatorname{rename}_f Q)R$.
At $y$ the first factor evaluates to $Q(y\circ f)=0$.
Thus $P(y)=0$ while $P(w)\ne0$.
The two exceptional cases use the same $P$;
the auxiliary $Q$ and the quotient $R$ may depend on $y$.

### The exceptional field and its height normalization

In [P.M73880 112–118](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73880.lean#L112-L118),
`w086941` takes the exceptional field at $g$ itself
as the number field $F$, and its inclusion into $`k_0`$
as the map $\varphi$.
The number-field property and the degree and discriminant
bounds are obtained from the earlier exceptional-field result
`v952775` ([P.M09050 76–113](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09050.lean#L76-L113)).
The growth comparisons in line 115 enlarge both bounds to

$$
[F:\mathbb Q]\le U(1,g),\qquad
|\operatorname{disc}F|\le U(1,g).
$$

Every element of the exceptional field has a lift to $F$,
namely that same element regarded in the subfield.
There is no need to choose an extension containing all possible
values of a specialization separately for each tuple.

For $c\ge g$, inclusion of the exceptional fields puts
$\varphi(x)$ for $x\in F$ in the exceptional field at $c$.
The height comparison used in line 117 is

$$
h_{\mathrm{norm}}(\varphi(x))
=\frac{\operatorname{Height.logHeight}_1(x)}{[F:\mathbb Q]},
$$

where $h_{\mathrm{norm}}$ denotes original `v154339`.
The numerator is nonnegative and the finite degree is at least
one. Hence $`\operatorname{Height.logHeight}_1(x)\le c`$
implies $`h_{\mathrm{norm}}(\varphi(x))\le c`$.
The exceptional-number implication of `v952775` at $c$
and the growth monotonicity comparison give the
exceptional-number predicate at $U(1,c)$ for $\varphi(x)$.
The division by the field degree is important: the source
does not identify the two height normalizations.

Return to [P.M09286 14–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09286.lean#L14-L26).
With $h=U(40,g+g)$ and $b=C(h)+h$, the rational model
has all its algebraic descriptions at $h$.
The original count bound gives $|\sigma|\le h$, and the
degree and discriminant bounds $U(1,g)\le h$ allow the
height input at $h$ for the number field $F$.
For a tuple $y$ in the exceptional field at $g$ with kernel
containing that of $`w`$, lift its coordinates at the positions
$e(i)$ into $F$. The previous rational-kernel argument
establishes the required inclusion for the lifted tuple.

If the height input supplies an exceptional integer relation
on $y'\circ T$ at $C(h)$, keep the same integer polynomial and
its size certificate. Transport its vanishing through $\varphi$
using the evaluation identity (the transport lemma is
[P.M69567 19–20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69567.lean#L19-L20)).
The coordinate identity gives the relation on $y\circ e\circ T$,
and $C(h)\le b$ enlarges the budget as needed.
If instead the height input bounds every coordinate of $y'$
by $C(h)$, apply the preceding height-normalization result
at $c=b$ to $y'(T(0))$: we have $g\le b$ and $C(h)\le b$.
Its image is $y(e(T(0)))$, giving exactly the second
exceptional case of `v122109` with $f=e\circ T$.
Both branches therefore establish vanishing of the polynomial
already chosen at $b$, with size at most $U(4,b)$ and
nonvanishing at $`w`$.

See the [reading rational model constructions](../../Edition/P/UniformPoints/R/RationalModelsAndExceptionalLoci.lean#L20-L67),
[transport of relations](../../Edition/P/UniformPoints/R/RationalModelsAndExceptionalLoci.lean#L69-L95),
[exceptional polynomial and number field](../../Edition/P/UniformPoints/R/RationalModelsAndExceptionalLoci.lean#L97-L124),
and [height-to-lattice assembly](../../Edition/P/UniformPoints/L/LatticeModelAssembly.lean#L14-L31).

---

Previous · [Bounds for polynomial operations](AlgebraicBounds.md)

Next · [General type in a tower of fields](FieldTowers.md)
