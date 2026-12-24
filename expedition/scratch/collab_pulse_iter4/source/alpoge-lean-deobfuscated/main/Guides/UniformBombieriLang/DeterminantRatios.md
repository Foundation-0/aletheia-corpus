# Determinant ratios and graded spans

[Uniform Bombieri–Lang](../UniformBombieriLang.md) · [Short deductions](../UniformBombieriLang.md#the-short-deductions-worth-reading-first)

## Determinant products and the characteristic-zero specialization

The assembly at [P.M30292 113–116](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L113-L116) ([reading edition 118–121](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L118-L121)) first obtains `w175945` from `w451891` and `w868753` from `w632206`. It then uses these, together with the other named inputs, to obtain `w459012` (`w567192` in the assembly). The latter is one input of `w873850` at line 116. These are calls to the original results, not new assumptions or a replacement argument.

### The exact interfaces of the determinant witness

Original: [P.M69038 27–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69038.lean#L27-L44); reading: [WronskianCertificatesAndFiberPowerCriteria 33–50](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/9780e3dae32be75ae2d8cb1ce3e3bfa6e087500b/Edition/P/AdditionalResults/W/WronskianCertificatesAndFiberPowerCriteria.lean#L33-L50).

Write $k=\overline{\mathbb Q}$ in the final witness. The outer quantifier `w671555` ranges over fields $\Omega,R$ with the scalar tower $k\to\Omega\to R$, finite index types $\tau,\kappa$ with decidable equality, and tuples $t:\tau\to\Omega$, $y:\kappa\to R$ with derivations $D$ of $R$ over $\Omega$.
The outer hypotheses include finite generation of $\Omega/k$, transcendence-basis status of $t$, the three fields of `w387038` for $(y,D)$, relative algebraic closedness of $\Omega$ in $R$, and the general-type property `w909576 Ω R`. In particular the frame hypothesis already includes finite generation of $R/\Omega$.
The phrase “independent embeddings” below always means `v499093`, not merely pairwise distinct maps. In [P.M91941 10–12](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M91941.lean#L10-L12) ([reading 16–18](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/9780e3dae32be75ae2d8cb1ce3e3bfa6e087500b/Edition/P/AdditionalResults/G/GeneralTypeAndUniformPointBounds.lean#L16-L18)), the separate predicate `v775441` says that algebraic elements of $R$ over $\Omega$ lie in the bottom intermediate field. The following two conditions define `v499093`, the independent compositum of the maps $\iota_i$:

$$
\bigvee_i\operatorname{fieldRange}(\iota_i)=\top,\qquad \operatorname{trdeg}_{\Omega}L=|I|\operatorname{trdeg}_{\Omega}R.
$$

The regularity predicate is a hypothesis on $R/\Omega$, not part of `v499093`. The `w225957` quantifier in P.M69038 42–44 applies its conclusion to every field $L$ with the specified algebra structures and scalar tower $k\to\Omega\to L$, and every $I$-indexed family satisfying those two compositum conditions.
The frame on the compositum uses the combined index type $\tau\sqcup(I\times\kappa)$; `Z` is the tuple whose two components are

$$
Z(\operatorname{inl}a)=t_a\ \text{in }L,\qquad Z(\operatorname{inr}(i,b))=\iota_i(y_b).
$$

Original: [P.M32657 11–20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L11-L20); reading: [ValuationsDerivationsAndGeneralType 17–26](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/9780e3dae32be75ae2d8cb1ce3e3bfa6e087500b/Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L17-L26).

For a tuple $z$ and a family of $k$-derivations $D$, the record `w387038` has finite generation, the transcendence basis, and the identities $D_a(z_b)=\delta_{ab}$. The local Jacobian condition `w588642` is existential in an integral tuple; it is not a bound on the Jacobian of every integral tuple. With $v_O$ multiplicative and $J_D$ the determinant of the derivative matrix, it reads

$$
\exists u:\sigma\to K,\quad (\forall i,\ u_i\in O)\quad\text{and}\quad v_O(g)\le\gamma\,v_O(J_D(u))^m.
$$

The global predicate `w161820` requires that local condition at each $O$ satisfying `w927134 k O`, namely a discrete valuation ring containing the image of the base field. The function $\gamma$ is allowed to depend on $O$ and takes its value in the value group of that $O$.
The height in P.M32657 20 is $\max(1,\sup_i v_O(b_i))$. Thus `w767388` in P.M69038 29–30 uses $\gamma_O=\operatorname{ht}_O(b)^c$ for every dual frame on $Z(t,y,\iota)$. The three parameters $m,c,b$ are not chosen anew at each valuation.
The output `w459012` in [P.M69038 62–63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69038.lean#L62-L63) ([reading 68–69](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/9780e3dae32be75ae2d8cb1ce3e3bfa6e087500b/Edition/P/AdditionalResults/W/WronskianCertificatesAndFiberPowerCriteria.lean#L68-L69)) first chooses $m>0$, $c,l,r\in\mathbb N$, $b:\operatorname{Fin}(l)\to\Omega$ and $\psi:\operatorname{Fin}(r)\to R$.
Its `w450223` condition is the conjunction

$$
r>0,\qquad \operatorname{LinearIndependent}_{\Omega}(\psi),\qquad \Omega(\{\psi_i/\psi_j:i,j\in\operatorname{Fin}(r)\})=R.
$$

For every finite block index type $\Lambda$ with decidable equality the conclusion chooses $g\in\Omega\setminus\{0\}$ before quantifying over the field $L$ and the independent embeddings indexed by $\Lambda\times\operatorname{Fin}(r)$.
The element subject to `w767388` is

$$
g\mathbin{\cdot}\prod_{\lambda\in\Lambda}\det\bigl(\iota_{(\lambda,a)}(\psi_b)\bigr)_{a,b\in\operatorname{Fin}(r)}.
$$

No choice of $g$ depending on a particular target embedding family is allowed by this conclusion. This is why the assembly below transfers growth to all such families before specializing the coefficients.

Original: [P.M32608 42–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32608.lean#L42-L53); reading: [ModPSpanWitnessesAndAnalyticLifts 48–59](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/9780e3dae32be75ae2d8cb1ce3e3bfa6e087500b/Edition/P/AdditionalResults/M/ModPSpanWitnessesAndAnalyticLifts.lean#L48-L59).

The preceding mod-$p$ theorem used here is `w350496`; its construction is traced in the existing [Cartier chapter](Cartier.md). It takes the outer field/frame data and a compatible valuation family $W$ on $k$-extensions, then chooses $m>1,c,l,b$ and two $\Omega$-submodules $E,V\subseteq R$ and sets $F_p\subseteq R$.
Write $W_{K,p}=W(K,p)$ and $q_{K,p}$ for the reduction extended by zero outside $W_{K,p}$. The assertions on $E,V,F_p$ are

$$
V\text{ finitely generated},\quad 0\ne E\le V,\quad \Omega(\{e/e':e,e'\in E\})=R,
$$

$$
\forall v\in V,\quad \texttt{w161820}(D,m,1,v),\qquad E\cap W_{R,p}\subseteq F_p\subseteq V\cap W_{R,p}.
$$

The containment conditions hold for every $p$, not merely eventually. There is no submodule structure assumed for $F_p$.
For any fixed finite $I$ and admissible family in $L$, the theorem supplies a finitely generated $k$-submodule $M\subseteq L$, all of whose elements satisfy both the original growth predicate and the product-span condition

$$
M\subseteq\prod_{i\in I}\iota_i(V).
$$

For eventual primes satisfying $p\equiv1\pmod m$ and every instance of compatible reduction from $\Omega$ to $L$, set

$$
T_p=\operatorname{span}_{\overline\Omega_p}\{q_{L,p}(\prod_i\iota_i(f_i)): f_i\in F_p\}.
$$

The last assertion is precisely

$$
T_p\subseteq\operatorname{span}_{\overline\Omega_p}(T_p\cap q_{L,p}(M)).
$$

It is a spanning assertion involving an intersection, not a requirement that each generating product is itself the reduction of an element of $M$. The determinant extraction exploits this distinction.
The other input `w868753` (`UltralimitVanishing`) uses an ultrafilter below the prime-at-top filter, a family of block lengths $n:\mathbb N\to\mathbb N$, and tuples $T_p$ in the ground field indexed by the dependent sum of these blocks.
For each $N$ the hypothesis is $\sup_{i\in\operatorname{Fin}(n(N))}v_{W_{k,p}}(T_p(N,i))=1$ eventually. The supremum here is not the height with an extra $1$ inserted.
The conclusion gives a single tuple $T'$ in the same ground field, nonzero in each block, which kills every weighted-homogeneous polynomial with coefficients in an extension $\Omega$ having the `w682062` structure, if its values on $T_p$ have valuation below one eventually in $W_{\Omega,p}$.
The weighted degree of a variable in block $N$ is the finitely supported vector $\mathbf e_N$; the coefficient field does not contribute to this degree.
The implication `w175945` retains five antecedents, in the order `w846000`, `w931621`, `w896348`, `w868753`, `w350496`. In P.M58826 66 the proof introduces the second antecedent anonymously; this does not remove it from the published statement.
The independent-compositum input `w896348` supplies existence of a field for any finite index type; its second component has the hypotheses of finite generation and relative algebraic closedness of the source extension. It provides finite generation of the target, relative algebraic closedness there, preservation of the point property, the combined transcendence basis, independence of all products, the complementary-field base change property, and maps to other independent families along embeddings of index types. See [P.M32657 90–97](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L90-L97) ([reading 96–103](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/9780e3dae32be75ae2d8cb1ce3e3bfa6e087500b/Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L96-L103)).
Only the components needed in `w451891` are used below; in particular, the product independence is over $\Omega$ while the eventual coefficient normalization is over $k$.

### Block antisymmetrization and minor identities

Source: [P.M94764 13–37](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M94764.lean#L13-L37); reading edition: [AntisymmetrizedDeterminantProducts 20–44](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/1a80799d84cc3bb660feca36c9b46b6cb211960d/Edition/P/AdditionalResults/A/AntisymmetrizedDeterminantProducts.lean#L20-L44).

Work first over a commutative ring $A$. The index types $I,\Lambda,\rho,\nu$ are finite; the source assumes decidable equality on $I,\Lambda,\rho$. Let $B:\rho\to\nu\to A$ be a matrix of row functions. For $J:\rho\to\nu$, let $D_B(J)$ be the determinant of the square matrix with entries $B(x,J(y))$. This is the original `m768693`.

For $J:\Lambda\times\rho\to\nu$, `w681149` (`blockDetProduct`) takes the product of these minors, one for each block:

$$
W_B(J)=\prod_{l\in\Lambda}D_B(J(l,-)).
$$

For a family of permutations $\pi_l$ of $\rho$, `v458770` (`blockSign`) is the product of their integer signs. The map $\pi$ on the product index type fixes the block and permutes the within-block index. The coefficient function $a$ is antisymmetrized by `v365672` (`blockAntisymmetrize`):

$$
(\mathcal A a)(J)=\sum_{\pi:\Lambda\to\operatorname{Perm}(\rho)}\left(\prod_l\operatorname{sgn}(\pi_l)\right)a(J\circ\pi).
$$

The original definition uses integer scalar multiplication; `w760443` rewrites it as multiplication by the integer sign cast to $A$. No division by the number of permutations occurs. In particular this operation is not defined here as an averaging projection.

`v504839` (`prodEval`) is the coefficient function $J\mapsto\prod_i f(i,J(i))$ on a general finite index type $I$. For a function $u$ on one-block samples, `ad u J₀ i j` replaces the $i$-th sample of $J_0$ by $j$ before evaluating $u$. Write this updated value as $C_u(i,j)$.

The two polynomial defects are `rel` and `w638117` (`relRight`):

$$
\mathcal R(u,s;J_0,J)=s(J)\prod_{l,x}u(J_0)-s(J_0\circ\operatorname{snd})W_{C_u}(J),
$$

$$
\mathcal E(u,e;J_0,j)=e(j)u(J_0)-\sum_i e(J_0(i))C_u(i,j).
$$

Here $s$ is a function on block samples and $e$ is a single row function. In particular the first defect uses $s$ evaluated at the *repeated* sample $J_0\circ\operatorname{snd}$, not a product of separate evaluations of $s$.

The four results `w214155`, `w415576`, `v472061`, `w569300` show that a ring homomorphism $A\to A'$ commutes with the minor, antisymmetrization, and each defect, respectively. For the minor this is `map_det`; for the alternating sum one uses preservation of finite sums, products and integer casts. For the two defects the remaining equality is definitional after mapping their arithmetic operations. These identities will be used both for reduction of coefficients and for polynomial evaluation.

#### Cramer's rule without division

Source: [P.M94764 39–97](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M94764.lean#L39-L97); reading edition: [46–104](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/1a80799d84cc3bb660feca36c9b46b6cb211960d/Edition/P/AdditionalResults/A/AntisymmetrizedDeterminantProducts.lean#L46-L104).

`w228844` expands the product of a family of determinants. Expanding each determinant first and then distributing the product of sums gives one sum over the family of permutations. The sign product is an integer cast, and the product over pairs $(l,x)$ is the product of the entries selected in the $l$-th matrix.

`w564561` applies this to the transpose of each matrix of values $g((l,x),J(l,y))$. The transposes account for the order in which a permutation acts on the sample. Transpose invariance of the determinant yields

$$
\mathcal A\bigl(\operatorname{prodEval}(g)\bigr)(J)=\prod_l D_{g(l,-)}(J(l,-)).
$$

`w157487` multiplies a matrix of sampled columns on the left by a square matrix $\gamma$. Taking determinants gives

$$
D_{\gamma B}(J)=\det(\gamma)D_B(J).
$$

This identity does not assume that $\gamma$ is invertible. The source establishes the matrix equality entry by entry.

For `w627130`, the column replacement in `ad (m768693 B) J₀ i j` is exactly the $i$-th Cramer determinant for the sampled matrix and the column $B(-,j)$. The proof identifies `Matrix.updateCol` with `Function.update`, then invokes `Matrix.mulVec_cramer`. Thus

$$
\sum_i B(x,J_0(i))C_{D_B}(i,j)=D_B(J_0)B(x,j).
$$

No nonzero-minor hypothesis is needed for this equality. This is essential because it is used before a suitable pivot sample has been chosen.

In `w925014`, put $u=\mu D_B$. Multiply the sampled matrix at $J_0$ by the matrix of the updated values $C_u(i,J(y))$. The preceding row identity makes that product equal to the matrix at $J$ multiplied by the scalar $\mu D_B(J_0)$. Taking determinants of the matrix product and of the scalar multiple yields

$$
D_B(J_0)D_{C_u}(J)=D_B(J)\prod_{x\in\rho}\mu D_B(J_0).
$$

`w063502` multiplies these equalities over all blocks. With $s=cW_B$, factoring the common scalar $c$ from the defect shows $\mathcal R(u,s;J_0,J)=0$. This statement holds even if $\mu$, $c$ or the pivot minor is zero.

For `w662930`, suppose $e$ lies in the $A$-span of the rows of $B$. The same Cramer identity proves $\mathcal E(u,e;J_0,j)=0$ for each generating row. The proof proceeds by span induction: the zero vector gives zero, addition adds the two defects, and scalar multiplication scales the defect. Hence the relation holds for every row in the span.

#### Homogeneity and evaluation

Source: [P.M94764 99–165](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M94764.lean#L99-L165); reading edition: [106–172](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/1a80799d84cc3bb660feca36c9b46b6cb211960d/Edition/P/AdditionalResults/A/AntisymmetrizedDeterminantProducts.lean#L106-L172).

`w709522` now lets $u$ and $s$ take values in a multivariate polynomial ring. Assume every $u(J)$ is weighted homogeneous of degree $d$ and every $s(J)$ of degree $d'$. Each summand in the determinant expansion of the updated matrix has one $u$-factor for each row. Both terms of $\mathcal R$ consequently have degree $d'+\sum_l\sum_xd$. Their difference is weighted homogeneous of this same degree. `w748066` treats the second defect: the coefficients $e(j)$ and $e(J_0(i))$ are inserted as constant polynomials, so its degree is $d$. The source proves the two statements directly by the weighted-homogeneous product, sum and subtraction lemmas.

`w366384` makes $\mathcal A$ an $A$-linear map. Its additivity and compatibility with scalar multiplication follow by distributing the finite alternating sum. Given an $A$-algebra $S$ and an array $X:I\to\nu\to S$, the map `ev` is the linear combination map with generating family `prodEval X`. `w606511` makes the evaluation explicit:

$$
\operatorname{ev}_X(a)=\sum_J a(J)\mathbin{\cdot}\prod_i X(i,J(i)).
$$

`w367307` distributes the product of the row-wise sums, showing

$$
\operatorname{ev}_X(\operatorname{prodEval}g)=\prod_i\sum_jg(i,j)\mathbin{\cdot} X(i,j).
$$

`w320514` reindexes the finite sum by the equivalence of sample functions induced by a permutation $e:I\simeq I$. The permuted coefficient function evaluates to the original coefficient function against the permuted array $X\circ e$. Applying this to each summand in the antisymmetrization, `w891728` expresses its evaluation as the alternating sum of evaluations with permuted arrays.

In `w752149`, use `w564561` to write $W_B$ as the antisymmetrization of the product of the rows $B$. Expanding with `w891728` and `w367307`, then comparing with `w228844`, gives

$$
\operatorname{ev}_X(W_B)=\prod_l\det\left(\sum_j B(b,j)\mathbin{\cdot}X((l,a),j)\right)_{a,b\in\rho}.
$$

The row and column order here is the order in the original statement; the source handles the transpose in its earlier determinant expansion.

`w465004` maps this general linear-combination evaluation through an $A$-algebra homomorphism $S\to S'$, using preservation of sums, scalar multiplication and products. Finally `v492965` takes an element of the product of the images of $\operatorname{span}_A\{\psi_j\}$ under the maps $\iota_i$. Rewrite images and products of spans as spans of the corresponding products. Every generating product is $\prod_i\iota_i(\psi_{J(i)})$ for a sample $J$. Express the given element as a finite linear combination of that family. This gives an array of coefficients $a$ with $g=\operatorname{ev}_{\iota_i(\psi_j)}(a)$.

#### Extracting a nonzero alternating coefficient vector

Source: [P.M94764 170–224](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M94764.lean#L170-L224); reading edition: [177–231](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/1a80799d84cc3bb660feca36c9b46b6cb211960d/Edition/P/AdditionalResults/A/AntisymmetrizedDeterminantProducts.lean#L177-L231).

For a finite linearly independent family $P$ in a vector space over a field $\kappa$, `w925911` obtains injectivity of the linear combination map by applying the defining linear-independence test to a vector in the kernel.

`w744052` considers an injective linear map $f:V\to S$, a linear map $A:V\to V$, and a finitely generated submodule $M\subseteq S$. The preimage of $M$ is finitely generated because its image under $f$ lies in the finite-dimensional $M$ and $f$ is injective. Its image under $A$ is again finitely generated. Select a finite independent spanning family $w$ from that image; each $w_i$ has an antecedent $a_i$ with $f(a_i)\in M$ and $A(a_i)=w_i$. Injectivity of $f$ preserves independence of $f\circ w$. Every $A(a)$ for which $f(a)\in M$ is a linear combination of the $w_i$. The finite-generation hypothesis concerns $M$ as a submodule, not the entire target space.

For `w547036`, a linearly independent row family $B$ has a matrix of full row rank. Select a basis of the column span from the columns themselves. Its cardinality is $|\rho|$ by the rank equality; reindex that basis by $\rho$. The sampled square matrix has independent columns and hence unit determinant over the field. The resulting minor $D_B(J)$ is nonzero.

`v537254` assumes that the family $P_J$ indexed by block samples is independent and that $B$ is independent. A set $G$ contains the linear combination with coefficients $\operatorname{prodEval}(B\circ\operatorname{snd})$. Every element of $G$ is represented by a product of rows in $\operatorname{span}_\kappa B$. A further set $M$ satisfies

$$
\operatorname{span}_\kappa G\subseteq\operatorname{span}_\kappa\{z:z\in\operatorname{span}_\kappa G,\ z\in M\}.
$$

Write $C=\kappa^{(\Lambda\times\rho\to\nu)}$, let $L_P:C\to S$ be the linear combination map for the family $P$, and let $\mathcal A:C\to C$ be the linear map `w366384`.
For each $x\in G$, the supplied rows $g_i$ have a representation

$$
g_{(l,a)}=\sum_{b\in\rho}\gamma_l(a,b)B_b.
$$

Here the coefficient matrix $\gamma_l$ is chosen separately for each block; the proof does not require it to be invertible.
Taking the antisymmetrization of the representing product array and applying `w564561` and `w157487` block by block gives

$$
\mathcal A(\operatorname{prodEval}g)=\left(\prod_l\det\gamma_l\right)W_B.
$$

The scalar is a product of the determinants of the change-of-row matrices, not a product of their entries. In the Lean proof the equality in the singleton span has the scalar multiple on the left, and `w564561` is used in the reverse direction.
Consequently the image of the coefficient-space preimage contains the original span:

$$
\operatorname{span}_\kappa G\subseteq L_P\bigl(\mathcal A^{-1}(\operatorname{span}_\kappa\{W_B\})\bigr).
$$

This is `l1` at lines 204–214. Its right side is a submodule because both maps are linear.

Suppose the existential conclusion is false. For any $x\in\operatorname{span}G\cap M$, `l1` supplies an antecedent $a$ for $L_P$ and a scalar $c$ with $\mathcal A a=cW_B$. If $\mathcal A a\ne0$, these data would be the forbidden witness. Thus $\mathcal A a=0$.
Taking the span and then using the hypothesis of `v537254` gives the two inclusions

$$
\operatorname{span}G\subseteq\operatorname{span}(\operatorname{span}G\cap M)\subseteq L_P(\ker\mathcal A).
$$

The distinguished element $x_0=L_P(\operatorname{prodEval}(B\circ\operatorname{snd}))$ belongs to $G$. Membership in $L_P(\ker\mathcal A)$ supplies a second antecedent $a$ in the kernel; injectivity of $L_P$ identifies that antecedent with the original product array.
By `w547036` choose $J_*:\rho\to\nu$ with $D_B(J_*)\ne0$. Applying the zero array $\mathcal A a$ to $J_*\circ\operatorname{snd}$ would give

$$
0=(\mathcal A a)(J_*\circ\operatorname{snd})=\prod_{l\in\Lambda}D_B(J_*),
$$

which is impossible even for an empty block type (the empty product is one). This is the use of the row independence, distinct from the injectivity of $L_P$.
The contradiction establishes the original three conclusions $L_P(a)\in M$, $\mathcal A a\ne0$, and $\mathcal A a=cW_B$.

#### Lifting the alternating array from a residue field

Source: [P.M94764 228–291](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M94764.lean#L228-L291); reading edition: [235–298](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/1a80799d84cc3bb660feca36c9b46b6cb211960d/Edition/P/AdditionalResults/A/AntisymmetrizedDeterminantProducts.lean#L235-L298).

Let $O$ be a valuation subring of $\Omega$ and $r:O\to\kappa$ a ring homomorphism. `v040221` is the set of coefficient rows $r\circ a$ obtained from integral coefficients $a$ whose combination of the $\psi_j$ belongs to $F\subseteq R$. This is an image set, not a submodule by definition.

`w348959` assumes that each element of $F$ admits integral coefficients. The rows of $B$ belong to this residue set, the residue set is contained in their span, and the rows are independent. For embeddings $\iota_i:R\to L$, a map $q:L\to S$ has an independent family of images of the products of the $\iota_i(\psi_j)$. Two separate hypotheses give its evaluation formula for integral coefficients and force all coefficients to be integral whenever the image of their evaluation is nonzero. Every element of the set $M$ admits an evaluation representation. The span inclusion from the preceding argument is supplied for the span of the $q$-images of products from $F$, with $q''M$ in place of $M$.

For $i\in\Lambda\times\rho$ and $j\in\nu$, put $X_{ij}=\iota_i(\psi_j)$ and $P_J=q(\prod_i X_{i,J(i)})$. Thus the linear combination map in `v537254` will be over $\kappa$ with values in $S$, even though the unreduced evaluation is over $\Omega$ with values in $L$.
The identity named `key` at lines 242–249 applies to an array $a_{ij}\in O$ and reads

$$
q\left(\prod_i\iota_i\left(\sum_j a_{ij}\mathbin{\cdot}\psi_j\right)\right)=\sum_J\left(\prod_i r(a_{i,J(i)})\right)\mathbin{\cdot}P_J.
$$

To use the evaluation hypothesis `lc`, feed it the integral product coefficient array $J\mapsto\prod_i a_{i,J(i)}$. The inclusion $O\hookrightarrow\Omega$ carries this array to the product array of the included coefficients by preservation of products.
The expansion `w367307` identifies its evaluated image with the product of sums, and the algebra maps $\iota_i$ commute with each sum and scalar multiplication. The final coefficient equality is preservation of products by $r$.
Define $G$ in the residue vector space to be the set of $q$-images of products of embedded elements of $F$. For each row $B_b$, its membership in `v040221 r ψ F` provides an integral row $b_b$ with $r\circ b_b=B_b$ and $\sum_j b_b(j)\psi_j\in F$.
Repeat this chosen lift in each block: in slot $(l,b)$ take the element $\sum_j b_b(j)\psi_j$. Applying `key` gives the distinguished combination required by `v537254`.
For an arbitrary element of $G$, use the existence of an integral expression for each factor of the product; its reduced coefficient row belongs to `v040221` and hence to the span of the rows of $B$. Apply `key` again to obtain the second representation condition.
The hypothesis `h` in lines 238–239 applies to $T=\operatorname{span}G$ by reflexivity; it is exactly the span inclusion used by `v537254` with $q''M$ as its intersection set.

The output of `v537254` has a coefficient function $a_0$ over $\kappa$ and a scalar $c$ with $\mathcal A a_0=cW_B\ne0$. The membership in $q''M$ gives $g\in M$ and an equality $q(g)=L_P(a_0)$.
Use `hM` to represent $g=\operatorname{ev}_X(a)$ with $a$ over $\Omega$. If $q(g)=0$, the independent family $P$ would imply $a_0=0$, contrary to its nonzero antisymmetrization. The hypothesis `co` consequently implies $a(J)\in O$ for every sample $J$.
The proof uses the nonzero image of the original evaluation to infer coefficient integrality, before making any assertion about the alternating evaluation. In particular it does not use an unproved linearity of $q$ on all of $L$.

Regard $a$ as an $O$-valued array $a_1$. The integral evaluation formula and independence give $r\circ a_1=a_0$. Commutation of antisymmetrization with ring maps gives both $\mathcal A a=O.\operatorname{subtype}\circ\mathcal A a_1$ and $r\circ\mathcal A a_1=\mathcal A a_0=cW_B$. If the image of the evaluation of $\mathcal A a$ were zero, the same integral evaluation formula and independence would force $\mathcal A a_0=0$. This proves the required nonvanishing as well as the integral lift.

`w969694` specializes `w744052` to the evaluation map and the antisymmetrization map with scalars restricted to $Q$, where $Q\to\Omega\to L$ is the supplied scalar tower. Independence of the product family over $\Omega$ makes evaluation injective. A finitely generated $Q$-submodule of $L$ therefore gives a finite family of antisymmetrized coefficient functions, whose evaluations are independent over $Q$, and which spans every antisymmetrized coefficient function coming from that submodule.

For `w304660` and $1<m$, use the existence of primes arbitrarily large and congruent to one modulo $m$. This proves nontriviality of the intersection of the at-top filter with the principal filter of those primes. Choose an ultrafilter below this intersection. It is below at-top and the principal prime filter, and the congruence holds eventually.

`w200465` considers a varying field $\kappa_p$ and a set of rows $s_p\subseteq\kappa_p^\nu$. For each $p$ choose independent rows from $s_p$ spanning it. The dimension is between zero and $|\nu|$. Since there are only finitely many possibilities, the ultrafilter's finite-choice property selects one dimension $r$ eventually. Choose a family of $r$ rows for each $p$; on an eventual set it lies in $s_p$, spans $s_p$, and is independent. No assertion is made that these properties hold for every index $p$.

#### Passing both polynomial defects to characteristic zero

Source: [P.M94764 293–377](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M94764.lean#L293-L377); reading edition: [300–384](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/1a80799d84cc3bb660feca36c9b46b6cb211960d/Edition/P/AdditionalResults/A/AntisymmetrizedDeterminantProducts.lean#L300-L384).

The theorem `pass` is stated for a filter and a family of valuation subrings $O_p\subseteq\Omega$ with maps $r_p:O_p\to\kappa_p$. Its hypothesis `hr` says that if such a reduction is zero, the original integral element has valuation strictly less than one. Its hypothesis `H` transfers every weighted-homogeneous polynomial of eventually strictly smaller valuation at the arrays $T_p$ to a vanishing polynomial at the single array $T'$. This is a hypothesis of this particular lemma; the subsequent module constructs it.

For each block number $N$ the coefficient array is a combination of $w_{N,i}$ with coefficients $T_p(N,i)$. Eventually it is integral and its reduction is a scalar multiple of $W_{B_p}$. The source introduces polynomial arrays

$$
x_N(J)=\sum_i C(w_{N,i}(J))X_{(N,i)}.
$$

The weight of each variable in the $N$-th block is the unit finitely supported vector at $N$, so $x_N(J)$ is weighted homogeneous of that degree. Evaluation at a tuple $t$ gives exactly the array $\sum_i t(N,i)w_{N,i}$. Restricting the $N=1$ array along $J\mapsto J\circ\operatorname{snd}$ gives the one-block function used in both defects. The product of minors for this single block reduces to a single minor, by `Fin.prod_univ_one`.

For clarity, write $\Sigma=\sum_{N:\mathbb N}\operatorname{Fin}(n(N))$ for the dependent index type of the polynomial ring. The variables in distinct blocks are distinct even when the numerical indices $i$ coincide.
If $x_1^\flat(J)=x_1(J\circ\operatorname{snd})$, the polynomial to which `H` is applied in the first component is

$$
P_{N,J}=\mathcal R(x_1^\flat,x_N;J_0,J)\in\Omega[X_\Sigma].
$$

Its weight, given by `w709522` with $d=\mathbf e_1$, $d'=\mathbf e_N$, is

$$
\mathbf e_N+\sum_{l\in\operatorname{Fin}(N)}\sum_{a\in\rho}\mathbf e_1.
$$

When $N=1$, the two terms in this degree belong to the same weight coordinate; the proof uses the sum in the finitely supported weight monoid and does not require distinct blocks.
The second polynomial has the form $Q_{e,j}=\mathcal E(x_1^\flat,C\circ e;J_0,j)$ and weight $\mathbf e_1$, because all entries of $e$ are constants.

For the first conclusion fix $N,J$ and intersect the eventual set `h1` for the one-block array with `h N` for the $N$-block array. For a prime in that intersection let $a_1,a_N$ be their integral lifts, and $c_1,c_N$ their residue multipliers. By `v472061` applied first to the inclusion into $\Omega$, one has

$$
P_{N,J}(T_p)=\operatorname{incl}_p\bigl(\mathcal R(a_1,a_N;J_0,J)\bigr).
$$

The same homomorphism identity applied to $r_p$ gives the residue of this integral expression as

$$
\mathcal R(c_1D_{B_p},c_N W_{B_p};J_0,J)=0,
$$

where the last equality is `w063502`. The two multipliers can be different, and may vanish. No division is used during this step. Apply `hr` to the integral expression to get the strict valuation inequality for $P_{N,J}(T_p)$. Apply `H` with the indicated weight to obtain $P_{N,J}(T')=0$, which by the same evaluation identity is the first defect equality at the characteristic-zero tuple.

For the second conclusion take a row $e$ which eventually has an integral lift with reduction in the span of the rows of $B_p$. Insert $e$ as constant polynomials. Now `w748066` gives homogeneity and `w662930` gives the vanishing of the reduced row defect. The same argument applies `hr` and then `H` to get $\mathcal E=0$ for each $j$. Notice that this second statement needs the stated eventual span condition on $e$; it does not assert the identity for arbitrary rows.

`v870094` assumes a nonzero pivot $u(J_0)$ and a nonzero block array $s$. The first defect identity permits division by the product of copies of $u(J_0)$ in the field $\Omega$. It yields

$$
s=gW_{C_u},\qquad g=\frac{s(J_0\circ\operatorname{snd})}{\prod_{l,x}u(J_0)}.
$$

The scalar $g$ is nonzero because otherwise the equality would make the entire array $s$ zero. The proof does not normalize $g$ to one.

`v255836` says that if $\psi_j$ is an independent family and the coefficient matrix has a nonzero sampled minor, the row combinations of $\psi_j$ are independent. A relation among the combinations first gives, by independence of $\psi_j$, the zero coefficient vector on every column. Restrict to the columns in the nonzero minor and use invertibility of that square matrix to show that all original row coefficients vanish.

`w635653` converts the second defect identity into a span statement. Since $u(J_0)\ne0$, solving the equation for each $e(j)$ writes the row $e$ as the combination of the updated rows $C_u(i,-)$ with coefficients $e(J_0(i))/u(J_0)$. Distribute the finite sums against $\psi_j$ to get the membership of $\sum_j e(j)\psi_j$ in the span of the corresponding row combinations.

Finally `w546738` starts from a nonzero submodule $E$ contained in the span of an independent finite family $\psi$ and assumes the field generated by all ratios of elements of $E$ is the entire extension. The family cannot be empty, because otherwise $E$ would be bottom. Divide each element of the span by $\psi_0\ne0$; it becomes a linear combination over $\Omega$ of the ratios $\psi_i/\psi_0$, all in the field generated by the family ratios. Dividing two such normalized expressions gives every ratio of elements of $E$. The field generated by the family ratios therefore contains the top field, and so is top. The proof uses the field's division convention even when the second element of $E$ is zero.

### The weighted homogeneous specialization

Source: [P.M69629 8–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69629.lean#L8-L60); reading edition: [WeightedHomogeneousSpecializations 14–66](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/1a80799d84cc3bb660feca36c9b46b6cb211960d/Edition/P/AdditionalResults/W/WeightedHomogeneousSpecializations.lean#L14-L66).

For a block assignment $\pi:\sigma\to\mathbb N$, the weight of a variable is the unit finitely supported vector at its block. The identity `wt` says that a monomial's weighted degree records exactly the factors accumulated by scaling all variables in each block by the same scalar $u(a)$. It is proved by linear induction on finitely supported exponents (zero, addition and a single exponent), using the product rules for exponents. `v081207` expands a weighted-homogeneous polynomial $P$ over its monomial support and uses that identity at each monomial. In particular,

$$
P((t_vu_{\pi(v)})_v)=\left(\prod_a u_a^{d_a}\right)P((t_v)_v),
$$

with the stated coefficient map into the evaluation field. The finite product uses the support of $d$; no invertibility of the scaling factors is required by this identity.

In `v485645` there is a homomorphism $\psi:k[X_{(a,i)}]\to K$, a valuation subring $O\subseteq K$, and maps $\phi:k\to O$ and $\xi:O\to k$. Assume inclusion after $\phi$ agrees with $\psi$ on constants and $\xi\circ\phi$ is the identity on $k$. In each finite block at least one variable has nonzero image under $\psi$.

Choose in each block a variable $j_a$ whose image has maximal valuation. The presence of a nonzero image makes this chosen image nonzero. All the ratios of the variable images in that block to the chosen image have valuation at most one and therefore belong to $O$. Denote these integral ratios by $s(a,i)$. The chosen ratio is exactly one. Put $T'(a,i)=\xi(s(a,i))$. Each block has a nonzero entry, specifically the entry one at $j_a$.

If a weighted-homogeneous polynomial lies in the kernel of $\psi$, evaluating it on the original images gives zero. The block-scaling identity with scaling factors equal to the inverses of the chosen images gives zero again after normalization. Compatibility with the constant map shows that this normalized evaluation, computed over $O$ via $\phi$, maps to zero in $K$ and hence is zero in $O$. Mapping it through $\xi$ gives the evaluation at $T'$ over $k$, since $\xi\circ\phi$ is the identity. Thus every weighted-homogeneous relation in the kernel of $\psi$ is preserved by the specialization, while no block becomes identically zero.

#### A prime ideal of eventually small values

Source: [P.M69629 62–98](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69629.lean#L62-L98); reading edition: [68–104](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/1a80799d84cc3bb660feca36c9b46b6cb211960d/Edition/P/AdditionalResults/W/WeightedHomogeneousSpecializations.lean#L68-L104).

Let $V_p$ be valuation subrings of $k$, $U$ an ultrafilter, and $T_p$ tuples of elements of $k$. Assume that each constant and each coordinate belongs to $V_p$ eventually. `w047497` proves eventual integrality of every polynomial evaluation by polynomial induction: constants use the first hypothesis, addition uses the intersection of the two eventual sets and closure under addition, and multiplication by a variable uses the second hypothesis and closure under multiplication.

The ideal constructed in `v113605` is

$$
I=\{P:\text{eventually in }U,\ v_p(P(T_p))<1\}.
$$

Closure under addition follows from the valuation inequality for a sum of two elements of valuation below one. Zero belongs to the ideal. To multiply an element of the ideal by an arbitrary polynomial, use eventual integrality of the latter, so its valuation is at most one; multiplication preserves the strict bound. The ideal is proper because the constant polynomial one evaluates to one for every $p$, and an ultrafilter is nontrivial. For primality, if the valuation of a product is less than one, at least one factor has valuation less than one (otherwise the product would have valuation at least one). The ultrafilter disjunction rule then implies that one fixed factor has eventually small valuation. The construction supplies both primality and the exact membership equivalence.

#### Splitting coefficients over the smaller field

Source: [P.M69629 100–128](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69629.lean#L100-L128); reading edition: [106–134](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/1a80799d84cc3bb660feca36c9b46b6cb211960d/Edition/P/AdditionalResults/W/WeightedHomogeneousSpecializations.lean#L106-L134).

The theorem `split` takes a weighted-homogeneous polynomial $P$ over an extension $\Omega/k$. The span over $k$ of its finitely many nonzero coefficients is finite-dimensional. Select its finite basis $g_i$, embedded into $\Omega$. Expand each supported coefficient in that basis; coefficients outside the support need not be considered and their coordinate choices can be zero. For each basis index collect the coordinate of every supported coefficient in a polynomial $Q_i$ over $k$. Every term has the original weighted degree, hence each $Q_i$ has that degree (including when it is zero).

Expansion of the evaluation, interchange of the finite sums, and the coefficient identities give

$$
P(\operatorname{algebraMap}\circ x)=\sum_i Q_i(x)\mathbin{\cdot}g_i.
$$

The family $g_i$ is linearly independent over $k$ because it is the image of the basis under the injective submodule inclusion. This independence, rather than merely a decomposition into some coefficients, is the property needed in the next module.

### One characteristic-zero tuple for all weighted relations

Source: [P.M48630 14–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M48630.lean#L14-L55); reading edition: [UltrafilterWeightedZeroLimits 19–60](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/1a80799d84cc3bb660feca36c9b46b6cb211960d/Edition/P/AdditionalResults/U/UltrafilterWeightedZeroLimits.lean#L19-L60).

The preliminary theorem `hom` assumes $k$ is algebraically closed and $f:k\to K$ is a field homomorphism. Identify $k$ with the range of $f$ by the induced ring equivalence. The previously published extension-of-place theorem `w593874` applied to the inverse map on that range gives a valuation subring $O$ of $K$ and a map back to $k$. Restrict the codomain of $f$ to $O$. The extension property and the inverse-equivalence identity give maps $\phi:k\to O$ and $\xi:O\to k$ with inclusion after $\phi$ equal to $f$ and $\xi\circ\phi=\operatorname{id}_k$. This invokes, rather than repeats, the valuation extension argument.

`w593294` assumes $k$ is algebraically closed of characteristic zero, $W$ is the given valuation family, and its reduction-compatibility input is `v035323`. The ultrafilter lies below the prime-at-top filter. In every block the maximum coefficient valuation is eventually one. This implies eventual integrality of each entry; eventual integrality of constants comes from the compatibility input. Apply `v113605` to obtain the prime ideal $I$ of eventually small evaluations over $k$.

Consider the map from the polynomial ring to the residue field of $I$. In each block some variable has nonzero image. Otherwise all variables in the finite block would belong to $I$ and would have valuation strictly below one eventually. Intersecting these finitely many conditions with the eventual maximum-one condition contradicts the strict bound on the maximum. Applying `hom` to the constant map into the residue field, and then `v485645` to the polynomial map itself, produces $T'$ with a nonzero entry in every block. Every weighted-homogeneous polynomial over $k$ in $I$ vanishes at $T'$.

It remains to transfer the assertion to polynomials over any extension $\Omega/k$ with the stated `w682062` structure. Let $P$ be weighted homogeneous and have evaluation of valuation below one eventually in $\Omega$. Split $P$ as above into independent coefficients $g_i$ and polynomials $Q_i$ over $k$. Intersect the eventual set of small evaluations with the eventual compatibility of the two valuation subrings, independence of the reduced $g_i$, and integrality of every $Q_i(T_p)$. The source obtains the required `w878349` instance from the compatibility map. The small evaluation has zero reduction by `w603985`. The reduction of its split expression is the sum of the reductions of $Q_i(T_p)$ multiplied by the reduced $g_i$, by `w602517`. Independence forces each reduced $Q_i(T_p)$ to vanish. Applying the converse implication of `w603985` to the integral $Q_i(T_p)$ makes its valuation strictly less than one. Thus each $Q_i$ belongs to $I$, and each vanishes at $T'$. The split evaluation formula now gives $P(T')=0$ in $\Omega$.

The tuple $T'$ is chosen before $\Omega$, $P$ and its degree are introduced. The final theorem `w632206` packages this result as the original `w868753` input. This quantifier order permits a simultaneous use of the two polynomial defects, not a separate specialization for each relation.

### Supporting reduction maps and the characteristic-zero input

The next supporting results justify the residue operations used in the preceding construction. They also supply the valuation family used by the final witness assembly. Write $v_W$ for the multiplicative valuation of a valuation subring $W$ of a field $K$; write $\overline K_W$ for its residue field. These results do not assert that reduction on the whole field is a ring homomorphism.

#### Reduction on the valuation subring

Original [P.M83412 12–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M83412.lean#L12-L38); reading [ResidueReductionModPrimes 18–44](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/5857e9196bca7b8b7668559ab10cebe06ed54999/Edition/P/AdditionalResults/R/ResidueReductionModPrimes.lean#L18-L44).

The homomorphism `w156232` (`limitForm`) is the ordinary residue map from $W$ to $\overline K_W$. The separate function `w398963` (`residueImage2`) has domain $K$ and is defined by cases:

$$
q_W(a)=\begin{cases}\operatorname{res}_W(a),&a\in W,\\0,&a\notin W.\end{cases}
$$

The first case is `w579117`, and `w155066` is its subtype version; the second is `w942665`. A value of zero does not by itself distinguish an element outside the valuation ring from one inside its maximal ideal.

For $a,b\in W$, the sum, difference and product lie in $W$. The proofs `w571952`, `w332196`, `w485818` apply the corresponding ring-homomorphism identities to their lifts to the subtype $W$, then use `w579117` for each term. The natural power formula `w606341` uses the same argument with `map_pow`. The constants zero and one reduce to zero and one (`w360410`, `w499298`).

For a finite index set $s$, `w463196` inducts on $s$. The empty sum reduces to zero. In the insertion step the tail sum belongs to $W$ by `sum_mem`, so the two-term addition formula applies. `w364730` uses the empty product and `prod_mem` in the same way. Consequently, a finite sum or product of integral elements may be reduced termwise; no conclusion of that kind is used for an arbitrary nonintegral tuple.

The residue homomorphism is surjective. In `w806458`, choose a representative in the subtype $W$, then forget its subtype while retaining the membership proof and the equality of residues. For $a\in W$ the ordinary residue-zero criterion identifies the kernel with the maximal ideal. The source composes that criterion with the strict valuation criterion for membership in this ideal (`w397593`):

$$
q_W(a)=0\quad\Longleftrightarrow\quad v_W(a)<1\qquad(a\in W).
$$

The unit criterion gives the equivalent condition $a=0$ or $a^{-1}\notin W$ in `w625997`.

The next result `w772333` (original [39–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M83412.lean#L39-L46), reading [45–52](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/5857e9196bca7b8b7668559ab10cebe06ed54999/Edition/P/AdditionalResults/R/ResidueReductionModPrimes.lean#L45-L52)) proves the inverse identity even for the total reduction function. If $a=0$, both sides vanish. Otherwise, if both $a$ and $a^{-1}$ belong to $W$, reduce $a^{-1}a=1$ and solve for the inverse in the residue field. If exactly one of the two belongs to $W$, its residue is zero by the nonunit criterion, and the other reduces to zero by definition. The case in which neither belongs to $W$ contradicts the valuation-subring axiom. Thus

$$
q_W(a^{-1})=q_W(a)^{-1}
$$

holds for all $a$, with the field convention for the inverse of zero. This is a special identity, not a general multiplicativity assertion on the ambient field.

#### Compatible reduction and induced scalar multiplication

Original [P.M74454 11–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M74454.lean#L11-L59); reading [ResidueReductionMapProperties 17–65](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/5857e9196bca7b8b7668559ab10cebe06ed54999/Edition/P/AdditionalResults/R/ResidueReductionMapProperties.lean#L17-L65).

This module uses the same total reduction function, now with `ρ` for the residue ring homomorphism. Its addition, subtraction and multiplication formulas require the two inputs to be integral. The natural-power and natural-cast statements (`w606341`, `w771547`) are proved by induction, and the finite-sum and finite-product statements (`w463196`, `w364730`) require membership in $W$ only for the indices actually in the finite set. These are the local formulas used below, rather than an additional homomorphism on $K$.

In `w603985`, a zero reduction of an integral element is again equivalent to strictly subunit valuation. If $q_W(a)\ne0$, the outside-ring branch is impossible (`w527494`), and the valuation is at most one but not strictly less than one (`w271877`). The element is nonzero (`w267163`) and its inverse belongs to the ring (`w243251`). Conversely `v791575` starts with $a\ne0$, $a\in W$, $a^{-1}\in W$, and reduces $aa^{-1}=1$ to show $q_W(a)\ne0$. For the inverse formula `w772333`, start again from $q_W(a)\ne0$. The forward implications put both factors in the ring and give $a\ne0$, so reducing $aa^{-1}=1$ yields $q_W(a^{-1})=q_W(a)^{-1}$.

For an integral matrix $M$, the proof `w964449` first forms the matrix $M'$ over the subtype $W$. Applying the subtype ring homomorphism to its determinant gives $\det M$. Applying `ρ` to the same determinant gives the determinant of the matrix of residues. The equality of the entries of that matrix with the total reductions follows from integrality. Thus

$$
q_W(\det M)=\det(q_W(M_{ij}))
$$

under the hypothesis that every matrix entry belongs to $W$. In particular this proof does not exchange a determinant and total reduction on a matrix with nonintegral entries.

For the descent to residue fields, read the additive-map lemma [P.M74454 60–68](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M74454.lean#L60-L68) ([reading 66–74](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/5857e9196bca7b8b7668559ab10cebe06ed54999/Edition/P/AdditionalResults/R/ResidueReductionMapProperties.lean#L66-L74)), called by `w589670`. Let $T:K\to K'$ be an additive homomorphism, and suppose that $T$ maps $W$ into $W'$ and carries integral elements of zero residue into elements of zero residue.

For each residue $x$, choose an integral lift $s(x)$ using residue surjectivity. Given any $a\in W$ with $q_W(a)=x$, the integral difference $s(x)-a$ has zero residue. Apply the kernel-preservation hypothesis and the subtraction formula in $W'$ to obtain

$$
q_{W'}(T(s(x)))=q_{W'}(T(a)).
$$

Define $\overline T(x)=q_{W'}(T(s(x)))$. In the additivity proof, $s(x)+s(y)$ is an integral representative of $x+y$. Applying the preceding equality to it, then using additivity of $T$ and of reduction on integral inputs, proves that $\overline T$ is additive. The chosen lift need not itself be additive.

Original [P.M74454 69–82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M74454.lean#L69-L82); reading [75–88](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/5857e9196bca7b8b7668559ab10cebe06ed54999/Edition/P/AdditionalResults/R/ResidueReductionMapProperties.lean#L75-L88). Now let $\alpha:K\to K'$ be a ring homomorphism with $W=\alpha^{-1}(W')$, meaning precisely `W'.comap α = W`. Membership in $W$ is equivalent to membership of the image in $W'$.

To apply the additive-map lemma, take an integral $a$ with $q_W(a)=0$ and suppose $q_{W'}(\alpha(a))\ne0$. The nonzero residue forces $\alpha(a)\ne0$ and $\alpha(a)^{-1}\in W'$. As $\alpha$ maps inverses to inverses and the comap equality reflects membership, $a\ne0$ and $a^{-1}\in W$. The converse unit criterion `v791575` contradicts $q_W(a)=0$.

The resulting additive map $\beta$ on residue fields sends one to one, by taking the representative one. For residues $x,y$, choose integral representatives $a,b$; reduce their product and use the compatibility equality at $a,b,ab$ to prove multiplicativity. This packages $\beta$ as a ring homomorphism. The compatibility equality on the entire field follows by cases: for integral inputs it is the additive-map identity; for nonintegral inputs both reductions vanish by the comap equality. The conclusion is the record `w139207` (`CompatibleReduction`) with the comap equality and the reduction identity.

Original [P.M74454 84–99](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M74454.lean#L84-L99); reading [90–105](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/5857e9196bca7b8b7668559ab10cebe06ed54999/Edition/P/AdditionalResults/R/ResidueReductionMapProperties.lean#L90-L105).

When the fields form an algebra extension and the record `w878349` is available, `w315637` identifies reduction of the algebra map with the induced scalar map on residue fields. By `w885977`, the image of $a$ under the algebra map belongs to $W'$ exactly when $a\in W$. Thus, for $a\in W$ and $g\in W'$, scalar multiplication gives an element of $W'$ and

$$
q_{W'}(a\cdot g)=q_W(a)\cdot q_{W'}(g).
$$

This is `w894245`, obtained by unfolding the two scalar actions as multiplication using their algebra maps. The residue-image submodule `w199037` is the span of the reductions of elements of the original submodule. Its membership and monotonicity lemmas follow from inclusion into a span and monotonicity of set images (`w018642`, `w191726`); surjectivity gives the equality with the top residue submodule when the original submodule is top (`w557385`).

If the reduced family $q_{W'}(g_i)$ is linearly independent over the residue field of $W$, each reduced family member is nonzero. By `w527494` this forces $g_i\in W'$ (`w484500`). With $c_i\in W$ for the indices in $s$, apply finite-sum reduction and then the scalar identity termwise to obtain `w602517`:

$$
q_{W'}\left(\sum_{i\in s}c_i g_i\right)=\sum_{i\in s}q_W(c_i)q_{W'}(g_i).
$$

This is the coefficient splitting step used in the weighted-limit argument `w593294`: independence is needed both to ensure the individual $g_i$ are integral and to extract the zero residues of the coefficients from a zero reduced sum.

#### Integral coefficients detected by an independent residue family

Original [P.M83412 90–121](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M83412.lean#L90-L121); reading [ResidueReductionModPrimes 96–127](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/5857e9196bca7b8b7668559ab10cebe06ed54999/Edition/P/AdditionalResults/R/ResidueReductionModPrimes.lean#L96-L127).

The lemma `w427647` (`reduce_linear_combination`) applies to a finite sum with $f_i\in W'$ and $c_i\in W$. It asserts both that the sum belongs to $W'$ and that its residue is the scalar combination of the residues. The first part is closure of the valuation subring under addition and compatible scalar multiplication; the second is finite-sum reduction followed by `w894245`.

Suppose the family $q_{W'}(f_i)$ is independent over the residue field of $W$. In `w086941`, start with a nonzero coefficient tuple $c$ on a finite index type. A nonzero coordinate makes the type nonempty. Choose $j$ with $v_W(c_j)$ maximal. Since at least one coordinate is nonzero, $c_j\ne0$. For every $i$,

$$
v_W(c_j^{-1}c_i)\le1.
$$

Thus the coefficients $d_i=c_j^{-1}c_i$ are integral. If their combination of the $f_i$ reduced to zero, the preceding linear-combination formula and residue independence would give $q_W(d_j)=0$. But $d_j=1$. The proof obtains both the integral normalized coefficients and the nonzero reduction of their combination.

The lemma `co` starts with a possibly nonintegral tuple $c$ and the single hypothesis that $g=\sum_i c_i f_i\in W'$. The all-zero tuple is immediate. Otherwise choose the pivot $j$ just constructed. Suppose $c_j\notin W$. Then $c_j^{-1}\in W$ and its reduction is zero by the total inverse formula. Therefore compatible scalar reduction gives

$$
q_{W'}(c_j^{-1}g)=q_W(c_j^{-1})q_{W'}(g)=0.
$$

But $c_j^{-1}g=\sum_i d_i f_i$, whose reduction was proved nonzero. This contradiction makes $c_j$ integral. Multiplying it by the integral normalized coefficients $d_i$ proves $c_i\in W$ for every $i$. If the original combination reduces to zero, apply `w427647` with these membership proofs and use residue independence once more to conclude that each $q_W(c_i)=0$.

Notice the order of this argument: integrality of the coefficients is derived from integrality of the sum, not assumed from the start. In the later application `w629876` of P.M58826 the sum has nonzero residue, which implies integrality by the definition of total reduction. This is how the hypothesis of `co` is supplied there.

The last lemma in this range, `w950068` (`reduceSpan_le_span`), applies the characterization of the residue-image span by integral representatives. For an element of the reduction of the span of $f$, take an integral representative in that span and express it as a finite linear combination of the $f_i$. Apply `co` to the representative, then the residue linear-combination formula. Each reduced summand belongs to the span of the reduced family, giving the asserted containment. The proof uses the integral representative characterization from the same module rather than treating total reduction as linear everywhere.

#### Finite generators and eventual compatibility

Original [P.M83412 156–176](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M83412.lean#L156-L176); reading [162–182](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/5857e9196bca7b8b7668559ab10cebe06ed54999/Edition/P/AdditionalResults/R/ResidueReductionModPrimes.lean#L162-L182).

For a finitely generated submodule $U$ of an extension field, `w002935` chooses a finite basis of the subtype $U$. The inclusion into the ambient field has zero kernel, so the included family remains independent. Its span is $U$ by the span equality for the basis and `map_subtype_top`. This is the source of the ambient finite independent family chosen in P.M58826; it is not an arbitrary spanning tuple.

The structure `w682062` used here requires finite generation as a field extension and that algebraic elements over the base belong to the bottom intermediate field. Its self-instance uses the empty generating set and the fact that every element lies in the bottom intermediate field of a field over itself. For a finitely generated intermediate field $E$, `w120210` first transfers characteristic zero along the injective algebra map. It uses `essFiniteType_iff.2` and then `fg_top_iff.2` to turn `E.FG` into finite generation of the top intermediate field of $E$ over the base. If an element of $E$ is algebraic over the base, its image in the ambient extension is algebraic and so is in the bottom field by the ambient structure. Equality in the ambient field then gives equality in the subtype, yielding the regularity field of the structure for $E$.

In `v469795`, choose a finite field-generating set of $K$ and a transcendence basis contained in that set. Its index type is finite as a subset of a finite set. The extension over the field generated by the basis is algebraic by the transcendence-basis property. Essential finite type over that intermediate field follows from essential finite type over the original base by the cited composition lemma. The algebraic and essential-finite-type conditions give the finite-dimensional extension asserted in the conclusion.

Original [P.M83412 177–184](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M83412.lean#L177-L184); reading [183–190](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/5857e9196bca7b8b7668559ab10cebe06ed54999/Edition/P/AdditionalResults/R/ResidueReductionModPrimes.lean#L183-L190). The filter `w727035` is the intersection of the at-top filter and the principal filter of primes. It eventually consists of primes (`v113605`). The record `v035323` supplies eventual compatibility of the chosen valuation family under algebra homomorphisms. Apply this field to the tower algebra map $K\to K'$ and use the cited residue-map construction to obtain an eventual inhabitant of the compatible-reduction structure (`w628036`). For a finite family $f_i$ in $K'$, apply the eventual membership field to each $f_i$ and use `eventually_all` for the finite index type (`w086263`). Both conclusions are eventual statements, not uniform statements for every prime.

#### Prime valuations before the primitive-element construction

The proof of `v144078` in P.M75435 uses the existence, change-of-basis and coefficient tests proved in P.M28617 through the more general construction in P.M30439. These foundational arguments work with integer polynomials, even when the later coefficient field is an algebraic extension of the rationals. We follow only the declarations used in that construction; the subsequent rational-field variant of the primitive-element model in P.M28617 is not needed for this passage.

##### The residue independence condition

Source: [P.M28617 10–34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M28617.lean#L10-L34); reading edition: [ValuationSubringsFromTranscendenceBases 16–40](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/c681d157777f477f0334bd431a1999e0b39ea1c4/Edition/P/AdditionalResults/V/ValuationSubringsFromTranscendenceBases.lean#L16-L40).

For a tuple $z:\sigma\to K$, `ev` is the integer-polynomial evaluation homomorphism. The same definition is made for any commutative ring as codomain. In `w695311` (`ev_X`) the variable $X_i$ evaluates to $z_i$. The uniqueness assertion `w652441` (`eq_ev`) follows from the ring-homomorphism extensionality principle: on the integers both homomorphisms are the unique integer ring map, and on the variables their values agree by the hypothesis.

Apply this uniqueness in `w201548` (`ev_map_algHom`) to the composite with a ring homomorphism $\phi:A\to B$. Its values on variables are $\phi(z_i)$, so

$$
\phi\circ\operatorname{ev}_z=\operatorname{ev}_{\phi\circ z}.
$$

If $z$ is algebraically independent over $\mathbb Z$, evaluation is injective. Thus `w584159` (`ev_ne_zero`) shows that a nonzero integer polynomial $d$ cannot evaluate to zero: compare its evaluation with the evaluation of the zero polynomial.

The finite-exception result `v253188` (`auxNode`) concerns divisibility in the multivariate polynomial ring, not the value of the polynomial at a chosen point. Pick an exponent $\mu$ such that $d_\mu=\operatorname{coeff}_\mu(d)\ne0$. For every natural number $p>|d_\mu|$, divisibility of $d$ by the constant polynomial $p$ would imply divisibility of $d_\mu$ by the integer $p$. The coefficient would have to be zero, a contradiction. This gives eventual nondivisibility in the filter `atTop`, without assuming that $p$ is prime.

For a prime $p$, `v780494` (`prob`) proves that its constant polynomial in $\mathbb Z[X_\sigma]$ is prime. The proof rewrites the cast as the constant-polynomial map and uses primality of the integer cast of $p$ and the constant-polynomial primality criterion.

The bridge `w390991` (`algebraicIndependent_iff2`) is used over a commutative ring $B$ with a $\mathbb Z/p\mathbb Z$-algebra structure. The map from integer polynomials to $(\mathbb Z/p\mathbb Z)[X_\sigma]$ is surjective, by surjectivity of the integer cast. The kernel criterion `C_dvd_iff_zmod` identifies its zero image with divisibility by the constant polynomial $p$. The composite of this map and evaluation at $y$ is integer-polynomial evaluation at $y$, by `w652441`. Therefore algebraic independence of $y$ over $\mathbb Z/p\mathbb Z$ is precisely the implication

$$
\operatorname{ev}_y(P)=0\quad\Longrightarrow\quad p\mid P
\qquad(P\in\mathbb Z[X_\sigma]).
$$

In `w413139` (`ResidueIndependenceConditions`) the input is a valuation subring $O$ of the field $K$, with multiplicative valuation denoted $v$, and a tuple $z$ in $K$. The four fields of the structure are:

- `pr`: $p$ is prime;
- `lt`: $v(p)<1$;
- `mem`: every $z_i$ lies in $O$;
- `dvd`: if $v(\operatorname{ev}_z P)<1$ for an integer polynomial $P$, then the constant polynomial $p$ divides $P$.

The last condition is stronger than knowing the residue characteristic. It excludes all additional polynomial relations over the prime field among the reduced coordinates.

##### Computing residues of integer polynomials

Source: [P.M28617 35–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M28617.lean#L35-L60); reading edition: [41–66](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/c681d157777f477f0334bd431a1999e0b39ea1c4/Edition/P/AdditionalResults/V/ValuationSubringsFromTranscendenceBases.lean#L41-L66).

Let $y$ now take values in the subring $O$. Write $\bar y$ for its image under the residue homomorphism $O\to\kappa(O)$ and $z$ for its image in $K$. By `w245792` (`coe_ev`), the value in $O$ of an integer polynomial, followed by the inclusion into $K$, is exactly the evaluation at $z$. This is `w201548` applied to the inclusion. Applying the same evaluation identity to the residue homomorphism, `w768150` (`residue_eval_eq_zero_iff`) gives

$$
\operatorname{ev}_{\bar y}(P)=0\quad\Longleftrightarrow\quad v(\operatorname{ev}_z(P))<1.
$$

The argument uses the maximal-ideal criterion in the valuation subring, after expressing the value as an element of that ring. In particular, the criterion is not applied to a nonintegral element of the ambient field.

The next statement `w119132` (`residue_eval2_eq_zero_iff`) treats a polynomial $f$ in one additional variable, with coefficients in $\mathbb Z[X_\sigma]$. Given $b\in O$, the two evaluations first evaluate the coefficients at the integral tuple and then substitute $b$. The lemma `Polynomial.hom_eval₂` commutes this operation with the residue map and also with the inclusion into $K$. It follows that

$$
f(\bar y;\bar b)=0\quad\Longleftrightarrow\quad v(f(z;b))<1.
$$

The statement includes the assumption $b\in O$ through its subtype, independently of the integrality of the coordinates.

In `w413139.w532367` the image of $p$ in $O$ has residue zero by `lt`. Since $p$ is prime, the residue field has characteristic $p$. In `w413139.le`, evaluation of any integer polynomial lies in $O$, because the tuple has entries there. Its valuation is at most one. Combining this with the contrapositive of `dvd`, `w413139.v122109` proves that $v(\operatorname{ev}_z d)=1$ whenever $p\nmid d$.

In `w413139.int`, suppose $a\in K$ is integral for the map $\operatorname{ev}_z$. Take its monic annihilator with coefficients in the integer polynomial ring. The tuple gives a map to $O$, and mapping the annihilator by this map preserves monicity. Its evaluation in $K$ still vanishes by `w201548`. Hence $a$ is integral over $O$ itself. A valuation subring is integrally closed in its fraction field, so $a\in O$.

The condition restricts to a subtuple along any injective index map $j:\tau\to\sigma$ in `w413139.v121055`. For the divisibility field, rename the variables of $P$ along $j$. The renamed polynomial has the same evaluation at $z$ as $P$ has at $z\circ j$. The original divisibility condition applies. Mapping the divisibility back by `killCompl j` recovers the original polynomial and preserves the constant $p$. Primality, strict inequality for $p$, and integrality are unchanged.

The restriction under a field homomorphism $\alpha:K\to K'$ is different. In `w075560` (`valuation_comap_lt_one_iff3`) the statement

$$
v_{O'.\mathrm{comap}(\alpha)}(a)<1\quad\Longleftrightarrow\quad v_{O'}(\alpha(a))<1
$$

is proved by writing strict inequality as membership in the nonunits of the valuation subring. Such membership is equivalent to being zero or having inverse outside the ring (with the corresponding nonunit criterion); comap membership, preservation of inverse, and injectivity of a field homomorphism identify these tests. `w413139.v663963` (`comap2`) then pulls the four residue-independence conditions back along $\alpha$. The divisibility test uses the displayed strict-inequality equivalence and the evaluation identity for $\alpha$.

##### Existence by localization at the prime polynomial

Source: [P.M28617 61–77](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M28617.lean#L61-L77); reading edition: [67–83](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/c681d157777f477f0334bd431a1999e0b39ea1c4/Edition/P/AdditionalResults/V/ValuationSubringsFromTranscendenceBases.lean#L67-L83).

In `w673033` (`exists_adapted_valuation_subring`), assume $z$ algebraically independent over $\mathbb Z$ and $p$ prime. The source forms the ideal $I=(p)$ in $\mathbb Z[X_\sigma]$. It is prime by `v780494` and nonzeroness of the prime element. Any polynomial in the complement of $I$ is nonzero, so its evaluation at $z$ is nonzero by injectivity. The evaluation therefore maps the whole prime complement to units of $K$.

The localization universal property extends evaluation to $\mathbb Z[X_\sigma]_I\to K$. Apply the original Mathlib `exists_factor_valuationRing` to this map. It produces a valuation subring $O$ of $K$, containment of the image of the localization, and the local-homomorphism property for the factor map. The latter property, not just containment, is used to detect the maximal ideal. For each integer polynomial $P$ the following tests are equivalent:

- $v_O(\operatorname{ev}_z(P))<1$;
- the image of $P$ in the valuation subring is a nonunit;
- the image of $P$ in the localization at $I$ is a nonunit;
- $P\in I$, equivalently $p\mid P$.

The two nonunit tests agree because the local homomorphism reflects units. In the localization, the maximal-ideal test says that the image of $P$ is a nonunit exactly when $P\in I$. The equality between the value under the factor map and the original evaluation uses `IsLocalization.lift_eq`.

Taking $P=p$ in this equivalence gives the strict valuation of $p$. Taking $P=X_i$ in the containment of the image of the localization gives integrality of every coordinate. The implication from strict inequality to divisibility supplies `dvd`. This proves existence of the record `w413139`, without asserting uniqueness for a fixed prime. In P.M30439 111–118 this result is used with the empty tuple in the algebraic closure of $\mathbb Q$, where algebraic independence of the empty family follows from injectivity of the integer cast.

The auxiliary algebraicity test `w320139` (`isAlgebraic_of_eval_eq_zero2`) concerns fields $F\subset k$, a tuple $y$ in $k$, and an element $b\in k$. Suppose an integer-polynomial expression $f(y;b)$ vanishes and at least one of its coefficients after evaluation at $y$ is nonzero. Let $A=F[y_i]$, the subalgebra generated by the tuple. Each $y_i$ has a canonical lift to $A$. Evaluating the coefficient polynomials at these lifts gives a polynomial over $A$. Its specified coefficient is nonzero because its image under inclusion into $k$ is nonzero. The polynomial annihilates $b$ by commutation of evaluation with inclusion. Consequently $b$ is algebraic over $A$. Monicity is not needed in this test; the next change-of-basis proof uses it for nonmonic equations.

##### Eventual integrality of fixed elements and their inverses

Source: [P.M28617 79–97](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M28617.lean#L79-L97); reading edition: [85–103](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/c681d157777f477f0334bd431a1999e0b39ea1c4/Edition/P/AdditionalResults/V/ValuationSubringsFromTranscendenceBases.lean#L85-L103).

Fix an integer transcendence basis $z$ of $K$. In `v784864` (`curve_valuation_ratio_cases`), the algebraicity part of the transcendence-basis property supplies, for any $a\in K$, a nonzero polynomial over the subalgebra generated by $z$ annihilating $a$. The algebraic-independence part gives the evaluation equivalence from the polynomial ring to that subalgebra. Lift the annihilator through this equivalence on coefficients. The resulting polynomial $f\in\mathbb Z[X_\sigma][T]$ is nonzero (otherwise its mapped polynomial is zero) and satisfies $f(z;a)=0$. Commutation of evaluation with the coefficient map supplies the equality in the ambient field.

For `v509008` (`mem_hom_iff_intertwines`), select this $f$ once for the fixed element $a$. Its leading coefficient $d$ is a nonzero integer polynomial. Apply `v253188` to obtain eventual nondivisibility $p\nmid d$. Thus for every sufficiently large $p$, and for every $O$ satisfying `w413139` for the basis $z$, $v_O(d(z))=1$ by the unit criterion above.

The original polynomial-root lemma `isIntegralElem_leadingCoeff_mul` shows that $d(z)a$ is integral for $\operatorname{ev}_z$. The previously established `w413139.int` puts this product in $O$. Therefore

$$
v_O(d(z)a)=v_O(d(z))v_O(a)=v_O(a)\le1,
$$

so $a\in O$. The exceptional threshold is chosen from the fixed polynomial before $O$ is quantified. The conclusion is thus uniform in all valuation subrings satisfying the residue-independence conditions for the chosen basis, not merely a property of one selected valuation.

For a fixed nonzero $a$, `v122109` (`one2`) intersects the eventual integrality assertions for $a$ and $a^{-1}$. These are inverse elements in $O$, so the element of $O$ represented by $a$ is a unit. The valuation-unit criterion gives $v_O(a)=1$. This supplies both the integrality and nonvanishing residue tests needed for the finite collections of coefficients in P.M30439. Neither result claims a single threshold for every element of an infinite field.

When the index type of the original basis is finite, `fin` shows that any other transcendence basis $u$ has finite index type as well. It uses equality of cardinalities of transcendence bases, followed by the characterization of a finite type by cardinality strictly below $\aleph_0$.

##### Changing the transcendence basis in the residue-independence condition

Source: [P.M28617 98–122](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M28617.lean#L98-L122); reading edition: [104–128](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/c681d157777f477f0334bd431a1999e0b39ea1c4/Edition/P/AdditionalResults/V/ValuationSubringsFromTranscendenceBases.lean#L104-L128).

The result `w683317` (`segre_closed_of_polynomial_maps`) compares two integer transcendence bases $z$ and $u$, assuming the original index type finite. For every coordinate $z_i$, choose by `v784864` an equation $f_i(u;z_i)=0$ with $f_i\ne0$. The leading coefficient of each $f_i$, evaluated at $u$, is nonzero by algebraic independence of $u$. All these choices are made in characteristic zero before selecting the prime.

Intersect the finitely many eventual conditions that $u_j\in O$ and that the evaluated leading coefficients of the $f_i$ have valuation one. The integrality statements use `v509008` for the original basis $z$, and the unit statements use `v122109` for the same basis. At a prime satisfying these conditions and for a ring $O$ adapted to $z$, both tuples can be lifted to $O$. The residue field has characteristic $p$, so it has its prime-field algebra structure over $\mathbb Z/p\mathbb Z$.

For each $i$, the equation $f_i(\bar u;\bar z_i)=0$ follows from `w119132` because the original equation vanishes. Its leading coefficient after reduction is nonzero by the residue test `w768150` and the unit condition. The auxiliary `w320139` therefore shows that $\bar z_i$ is algebraic over the subalgebra generated by $\bar u$ over the prime field.

It remains to show that every residue-field element is algebraic over the subalgebra generated by $\bar z$. Let $b\in\kappa(O)$ be arbitrary, and choose an integral representative $b_0\in O$ by surjectivity of the residue homomorphism. Use `v784864` with the original basis to get a nonzero equation $g(z;b_0)=0$.

The source divides out the maximal power of the constant polynomial $p$ from $g$, using `WfDvdMonoid.max_power_factor'` in the one-variable polynomial ring over $\mathbb Z[X_\sigma]$. In this ring the constant polynomial given by the prime element of the coefficient ring is a nonunit. Write the resulting factorization as

$$
g=C(p)^k g_0,
$$

where $C(p)\nmid g_0$. The coefficient divisibility criterion implies that some coefficient $d$ of $g_0$ is not divisible by $p$ in $\mathbb Z[X_\sigma]$.

The removed factor does not vanish on evaluation at $z$ in $K$: the constant $p$ is nonzero in the polynomial ring and evaluation is injective. Consequently $g_0(z;b_0)=0$. This cancellation is performed before reduction, not in the residue field where $p$ is zero.

Reduce the new equation using `w119132`. Its chosen coefficient $d$ has valuation one under evaluation, by `w413139.v122109`. Hence the reduced coefficient is nonzero by `w768150`. Applying `w320139` proves algebraicity of $b$ over the subalgebra generated by $\bar z$. Combining this with algebraicity of all the $\bar z_i$ over the subalgebra generated by $\bar u$, the source uses `IsAlgebraic.adjoin_of_forall_isAlgebraic`. It obtains that the residue field is algebraic over the subalgebra generated by $\bar u$.

The original adaptedness condition for $z$, together with `w390991` and `w768150`, already implies that $\bar z$ is algebraically independent over the prime field. Its cardinality is therefore at most the transcendence degree of the residue field. Since $u$ and $z$ are transcendence bases of the same original field, their cardinalities are equal. The reduced tuple $\bar u$ is finite, generates a subalgebra over which the residue field is algebraic, and has cardinality at most that transcendence degree. The source applies `Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite` to conclude that $\bar u$ is a transcendence basis. In particular it is algebraically independent over the prime field.

Use the reverse implication of `w390991` to recover the divisibility condition from independence of $\bar u$, after using `w768150` to identify strict valuation with zero reduction. The other three fields of `w413139` are the original prime condition, original valuation of $p$, and the integrality of the new coordinates. This finishes the change-of-basis statement, uniformly in $O$ for the sufficiently large primes just chosen.

The corollary `w500014` (`gauss_norm_mul`) starts instead with an algebraically independent tuple $u$. Extend its range to a transcendence basis of $K$. The preceding theorem makes that larger basis adapted for all sufficiently large primes. Map each index of $u$ to its corresponding element of the enlarged basis. This index map is injective because the original tuple is algebraically independent. Apply the subtuple lemma `w413139.v121055`. The resulting condition for $u$ is the one used in P.M30439 393–398 when restricting the chosen valuation along an algebra homomorphism. It is not an assertion that the original choice of $O$ has changed; only the tuple appearing in its adaptedness condition changes.

##### Two algebraic tests for the later coefficient estimates

Source: [P.M28617 178–193](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M28617.lean#L178-L193); reading edition: [184–199](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/c681d157777f477f0334bd431a1999e0b39ea1c4/Edition/P/AdditionalResults/V/ValuationSubringsFromTranscendenceBases.lean#L184-L199).

In `w623221` (`residue_coeff_eq_zero_of_sum_eq_zero`), let $K'$ be a coefficient field inside $K$, with valuation subrings $V$ and $O$ and the equality $O.\mathrm{comap}(K'\to K)=V$. A function $\beta:\kappa(V)\to\kappa(O)$ is given with the precise compatibility that the residue of an integral scalar equals the residue of its image under the algebra map after applying $\beta$. A finite family $g_i\in O$ is given. The hypothesis is the implication, for arbitrary coefficients in $K'$ whose images are integral in $O$,

$$
v_O\left(\sum_i c_i g_i\right)<1\quad\Longrightarrow\quad \forall i,\ v_O(c_i)<1,
$$

where the coefficient valuations on the right are of their images in $K$. The conclusion is that a relation $\sum_i\beta(\bar c_i)\bar g_i=0$ with coefficients in $\kappa(V)$ has every $\bar c_i=0$.

The source substitutes the comap equality and chooses an integral representative in $V$ for each residue coefficient by surjectivity. The compatibility of $\beta$ rewrites each term as a product of residues of elements of $O$. The residue homomorphism takes the integral sum of products to the given sum. Hence the relation is equivalent to strict valuation inequality for the original integral combination. Apply the assumed coefficient test to the chosen representatives, then use `w075560` to pull the strict inequality back to $V$. This is precisely the zero-residue criterion for each original coefficient. In P.M75435 27–32, the inequality needed by this test is obtained from P.M30439 331–391, not assumed for arbitrary independent families at every prime.

The lemma `low` is an independence test for powers of an algebraic element. Its coefficient ring $B$ is a commutative integrally closed domain, the codomain is a field $K$, and the given ring homomorphism $\phi:B\to K$ is injective. Let $\chi\in B[T]$ be monic and irreducible, of degree $n$, satisfying $\chi(\phi;a)=0$. Given $r:\operatorname{Fin}(n)\to B$ with

$$
\sum_{j<n}\phi(r_j)a^j=0,
$$

the conclusion is $r_j=0$ for each $j$.

The injection $\phi$ gives the $B$-algebra structure and faithful scalar action used by the minimal-polynomial lemmas. The monic equation shows that $a$ is integral over $B$. Its minimal polynomial is irreducible and divides $\chi$ by the integrally closed coefficient-ring divisibility theorem. Irreducibility of both polynomials gives the reverse divisibility. Now form $q=\sum_{j<n}r_jT^j$. Its evaluation is zero by the hypothesized relation, so the minimal polynomial divides $q$, and hence $\chi$ divides $q$. The degree of $q$ is strictly less than $n$ by `Polynomial.degree_sum_fin_lt`; the degree of $\chi$ is $n$ by hypothesis. `Polynomial.eq_zero_of_dvd_of_degree_lt` gives $q=0$. Extracting coefficient $j$ yields $r_j=0$ using injectivity of the finite-index-to-natural-number map in the sum.

This is the `low` invoked by P.M30439 183–186 to test reductions of coefficient polynomials at a primitive element. It is also used at P.M30439 309–311 for independence of the characteristic-zero basis of powers. In each call the irreducibility and monicity of the relevant polynomial, and injectivity of the appropriate coefficient evaluation, are supplied before invoking the test. The argument cannot be replaced by the assertion that a root of an arbitrary degree-$n$ polynomial has $n$ independent powers.

#### The finite-prime exclusion for irreducible polynomials

The hypothesis `w759576` of the later primitive-element construction is proved in P.M75435 by invoking `w446126` from P.M50659. The latter is an absolute-irreducibility reduction result, over the algebraic closure $Q=\overline{\mathbb Q}$. It does not assert that every irreducible polynomial over a non-algebraically-closed field remains irreducible at almost all primes. We trace the coefficient-integrality and bounded-factorization arguments used for this particular hypothesis.

Source: [P.M50659 13–77](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50659.lean#L13-L77); reading edition: [GoodReductionOfPolarizedSystems 19–83](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/c681d157777f477f0334bd431a1999e0b39ea1c4/Edition/P/AdditionalResults/G/GoodReductionOfPolarizedSystems.lean#L19-L83).

The definition `v372819` (`ForAlmostAllResiduePrimes`) packages a precise form of uniformity. For a property $q$ of valuation subrings of $Q$, it means that there is a positive integer $m$ such that for every prime $p\nmid m$ and every valuation subring $V\subset Q$ with $v_V(p)<1$, the property $q(V)$ holds. The integer may depend on the property. The valuation subring is quantified after the excluded primes have been fixed. This is not just an eventual statement about one chosen sequence of valuations.

The predicate `w600930` (`HasIntegralCoeffs4`) says that every coefficient of a multivariate polynomial belongs to $V$. There is no restriction to monic polynomials in this predicate.

In `w656615` (`prime_dvd_of_valuation_lt_one`), suppose $p$ is prime, $v_V(p)<1$, and $p\nmid n$. Primality implies that $p,n$ are coprime. The integer Bézout identity with the two coefficients `Nat.gcdA` and `Nat.gcdB` yields integers $a,b$ with $pa+nb=1$. Every integer lies in a valuation subring, hence $v_V(a),v_V(b),v_V(n)\le1$. If $v_V(n)\ne1$, it must be strictly less than one. In that case

$$
v_V(pa+nb)\le\max\{v_V(p)v_V(a),v_V(n)v_V(b)\}<1.
$$

Since the sum equals one, the inequality contradicts $v_V(1)=1$. Thus $v_V(n)=1$. The argument uses the valuation inequality for sums and works for every $V$ in the definition above.

The corollary `w949789` (`eq_of_primes_valuation_lt_one`) considers two primes $p,l$ with both valuations strictly below one. If they were distinct, $p\nmid l$ by the prime-divisibility criterion. The preceding result with $n=l$ would give $v_V(l)=1$, contradicting its strict bound. Hence the prime with strict bound is unique among natural primes.

For a fixed algebraic number $c\in Q$, `w504385` (`exists_integrality_denominator`) chooses a nonzero integer $y$ such that $y c$ is integral over $\mathbb Z$. This uses algebraicity over $\mathbb Q$ and the integral-multiple result over the fraction field of $\mathbb Z$. Choose $d=|y|>0$. Because the integers map into $V$, $yc$ is integral over $V$ by the tower property for integral elements. Integral closedness of $V$ in $Q$ gives $yc\in V$.

For a prime $p\nmid d$ with $v_V(p)<1$, the preceding Bézout calculation gives $v_V(d)=1$. Since $y$ is either $d$ or $-d$, multiplicative valuations give $v_V(y)=1$ in either case. Then $v_V(yc)=v_V(c)\le1$, showing $c\in V$. The same integer $d$ works for all valuations above all primes outside its divisor set.

The conjunction rule `v372819.v873474` multiplies the two positive exclusion integers $m,m'$. If $p\nmid mm'$, it divides neither factor, so both valuation properties hold. The finite-family rule `v372819.all` similarly chooses one exclusion integer per index and multiplies them over the finite type. The product is positive, including for an empty family, and nondivisibility of the product implies nondivisibility of each factor. These two rules will be used to combine integrality with factorization certificates.

To prove `v372819.w554971` for a polynomial $P$, choose an integrality denominator $d_c$ for each algebraic number $c$ as in `w504385`, then take the product of $d_{P_\mu}$ over the support of $P$. If a prime does not divide this product, each coefficient indexed by the support is integral for every applicable $V$. Outside the support a coefficient is zero, which belongs to $V$ without any further exception. This proves the uniform coefficient-integrality predicate, even if the variable type itself is not finite.

##### Integral polynomial lifts and reduction

Source: [P.M50659 125–158](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50659.lean#L125-L158), [674–709](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50659.lean#L674-L709), [804–818](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50659.lean#L804-L818); reading edition: [131–164](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/c681d157777f477f0334bd431a1999e0b39ea1c4/Edition/P/AdditionalResults/G/GoodReductionOfPolarizedSystems.lean#L131-L164), [680–715](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/c681d157777f477f0334bd431a1999e0b39ea1c4/Edition/P/AdditionalResults/G/GoodReductionOfPolarizedSystems.lean#L680-L715), [810–824](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/c681d157777f477f0334bd431a1999e0b39ea1c4/Edition/P/AdditionalResults/G/GoodReductionOfPolarizedSystems.lean#L810-L824).

Write $\rho_V$ for the total scalar reduction `w657514` (`residueOf`), defined by the residue homomorphism on integral elements and zero otherwise. The polynomial reduction `w296764` (`reducePoly`) is the finite sum of monomials with reduced coefficients, indexed by the support of the original polynomial. The lemma `w382379`, and later `w673769` (`reduce_coeff_formula`), extract the coefficient at an arbitrary exponent $\mu$. If $\mu$ is in the support, the coefficient sum has a single contributing monomial, namely the one at $\mu$. If $\mu$ is not in the support, both the original coefficient and its reduction are zero. Thus the coefficient formula holds at all exponents:

$$
\operatorname{coeff}_\mu(\operatorname{reducePoly}_V(P))=\rho_V(\operatorname{coeff}_\mu P).
$$

This formula does not make $\rho_V$ a ring homomorphism on $Q$. To use multiplicativity, the proof lifts the polynomial to $V[X]$ and uses the actual residue homomorphism on $V$.

In `w724993` the existence of the lift is proved by the coefficient characterization of the range of the polynomial map induced by $V\hookrightarrow Q$. Each coefficient has a preimage because of the integrality hypothesis. In `w908776` (`integral_polynomial_lift`) the source constructs the lift explicitly as the sum over the original support, with each coefficient represented by its integral subtype. Mapping this sum into $Q[X]$ gives the original polynomial by its monomial expansion. Conversely `w551804` gives the coefficient-integrality predicate for the image of every polynomial over $V$, since its coefficients are the images of coefficients in the subtype $V$.

For a polynomial already over $V$, `w992057` and later `w904859` (`reduce_coe_polynomial`) compare two operations: inclusion of its coefficients into $Q$ followed by `reducePoly`, and direct coefficientwise mapping by the residue homomorphism. They are equal by coefficient extensionality, using that the membership branch of total reduction applies to each integral coefficient. The scalar statement `w162409` is this membership equality for a single coefficient. Finally `w104935` (`reduce_integral_polynomial_eq`) constructs a single lift $P^\circ\in V[X]$ satisfying both

$$
\operatorname{map}(V\hookrightarrow Q)(P^\circ)=P,
\qquad
\operatorname{map}(\operatorname{res}_V)(P^\circ)=\operatorname{reducePoly}_V(P).
$$

The proof uses the explicit monomial sum above, mapping it by the inclusion for the first equality and by residue for the second equality. In particular, it is the same lift in both equalities. This is the lift used to transport the factorization obstruction, and later the one used by P.M75435 to identify any integral lift with the prescribed reduction.

##### Encoding a bounded factorization by polynomial equations

Source: [P.M50659 820–885](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50659.lean#L820-L885); reading edition: [826–891](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/c681d157777f477f0334bd431a1999e0b39ea1c4/Edition/P/AdditionalResults/G/GoodReductionOfPolarizedSystems.lean#L826-L891).

Fix finite sets $S,T$ of exponent vectors in a variable type $\tau$. For a polynomial $f$ over a commutative ring $A$, introduce coefficient variables $Z_{\mathrm{inl}(\mu)}$ for $\mu\in S$ and $Z_{\mathrm{inr}(\nu)}$ for $\nu\in T$. The polynomial encoding the factorization in the original variables has coefficients in the ring of polynomials in these new variables:

$$
E_f=\left(\sum_{\mu\in S} Z_{\mathrm{inl}(\mu)}X^\mu\right)\left(\sum_{\nu\in T} Z_{\mathrm{inr}(\nu)}X^\nu\right)-\operatorname{map}(C)(f).
$$

Here $C$ inserts a scalar as a constant polynomial in the coefficient variables. The two sets are kept separate by the sum type $S\oplus T$, even if they contain some identical exponent vectors.

The identity `w358928` (`map_factor_equations`) concerns a ring homomorphism $\alpha:A\to A'$. Mapping the coefficients of $E_f$ by the induced homomorphism on the coefficient-variable polynomial ring yields the same expression with $A'$ as the coefficient ring and with $f$ mapped by $\alpha$. The calculation distributes the map across subtraction, multiplication, sums, and monomials; each coefficient variable is preserved by the induced polynomial map. The last term uses compatibility of the coefficient inclusion $C$ with the map.

In `w768710` (`map_eval_factor_equations`) assign values $z:S\oplus T\to A$ to the coefficient variables. The map on the original-variable polynomial ring induced by evaluation of the coefficient variables now sends $E_f$ to the difference of the candidate product and $f$. This uses evaluation of $Z_i$ at $z_i$ and the identity $\operatorname{eval}_z\circ C=\mathrm{id}_A$. Thus the common zeros of the coefficient polynomials of $E_f$ are precisely assignments producing the prescribed factorization.

The degree test `w623025` (`factor_total_degree_le`) works over a field. Suppose $g h=f\ne0$, $d=\deg f$, $1\le a<d$, $\deg g\le a$, and $\deg h\le d-a$, using total degrees. Both factors are nonzero because their product is nonzero. Total degree is additive for products of nonzero polynomials over a domain. If $g$ were a unit it would have degree zero, so the product would have degree at most $d-a<d$. If $h$ were a unit, the product would have degree at most $a<d$. Both possibilities contradict $\deg f=d$. Consequently both factors are nonunits.

The converse direction used later is `w629136`: a nonzero nonunit polynomial over a field has positive total degree. A polynomial of degree zero is constant; since it is nonzero, its constant coefficient is a unit of the field, and its constant polynomial is a unit. This contradicts the nonunit assumption.

To handle a factor whose support is only contained in the chosen finite exponent set, `w829053` (`sum_monomials_eq_of_support_subset`) expands it as a sum over that larger set. Extra monomials have zero coefficients and contribute zero, while the terms of its support give the original expansion. In `w346966` the total degree of an arbitrary sum of monomials indexed by exponents of degree at most $a$ is at most $a$: the total degree of the sum is bounded by the supremum of the monomial degrees. The helper `w398297` is the support-degree criterion that every exponent in the support of a polynomial has degree at most its total degree.

The final input of this group is `w900459` (`almost_all_no_common_zero`), a Nullstellensatz implication over $Q$, for a finite variable type. Suppose an ideal $J\subset Q[Z]$ has the property that every assignment $z$ has some $P\in J$ with $P(z)\ne0$. Then no assignment is in its zero locus. In particular the constant polynomial one vanishes on that zero locus vacuously. The algebraically closed field Nullstellensatz identifies the vanishing ideal of the zero locus with the radical of $J$. Membership of one in that radical gives some power of one in $J$, hence $1\in J$. The hypothesis is over $Q$ itself, and no Nullstellensatz over the residue field is invoked in the reduction step below.

##### Reducing the finite certificate that prevents a factorization

Source: [P.M50659 887–949](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50659.lean#L887-L949); reading edition: [893–955](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/c681d157777f477f0334bd431a1999e0b39ea1c4/Edition/P/AdditionalResults/G/GoodReductionOfPolarizedSystems.lean#L893-L955).

In `w207693` (`almost_all_no_bounded_factorization`), fix an irreducible polynomial $\chi$ in $Q[X_\sigma]$ with $\sigma$ finite, and a natural number $a$. The claimed property, uniform outside finitely many primes, rules out a factorization of the reduced polynomial into factors with total degrees at most $a$ and $d-a$, respectively, where $d=\deg\chi$, under the assumptions $1\le a<d$.

First split on these two inequalities. If they do not both hold, the statement follows vacuously, using exclusion integer one. In the remaining case, define $S$ and $T$ to be all exponent vectors of degrees at most $a$ and $d-a$, respectively. These sets are finite because the original variable type is finite. Use their finite-set subtypes as the coefficient-variable index types in $E_\chi$ above.

Let $J$ be the ideal of $Q[Z]$ generated by the coefficient polynomials $E_\mu$ for $\mu\in\operatorname{supp}(E_\chi)$. For a fixed assignment $z$ of the coefficient variables, assume all elements of $J$ evaluate to zero. Each coefficient of $E_\chi$ on its support is among the ideal generators, and each coefficient outside its support is zero. Coefficient extensionality then shows that $\operatorname{map}(\operatorname{eval}_z)(E_\chi)=0$. The evaluation identity for the factor equations turns this into an equality $gh=\chi$ of the two candidate factors defined by $z$.

The monomial degree estimates ensure $\deg g\le a$ and $\deg h\le d-a$. By `w623025`, both are nonunits because $\chi$ is nonzero and $1\le a<d$. But irreducibility of $\chi$ says at least one factor must be a unit. This contradiction proves the no-common-zero hypothesis of `w900459`. The ideal $J$ therefore contains one. Use the finite-indexed span characterization for ideal membership to choose coefficient polynomials $c_\mu$ such that

$$
\sum_{\mu\in\operatorname{supp}(E_\chi)}c_\mu E_\mu=1.
$$

This is a fixed identity in characteristic zero, with only finitely many multiplier polynomials. The source does not derive it by considering one factorization at a time in the residue fields.

Apply `v372819.w554971` to $\chi$ and to every $c_\mu$. Combine these properties by the finite-family and conjunction rules to choose a positive exclusion integer $M$. For any prime $p\nmid M$ and valuation subring $V$ with $v_V(p)<1$, all these polynomials have integral coefficients. The fixed family of multipliers is lifted by `w104935` to polynomials $c_\mu^\circ$ over $V$; the polynomial $\chi$ is lifted to $\chi^\circ$ with reduction $\bar\chi=\operatorname{reducePoly}_V(\chi)$.

Form the factor equations $E^\circ=E_{\chi^\circ}$ in the two families of coefficient variables over $V$. By `w358928`, mapping the coefficients of $E^\circ$ into $Q$ gives $E_\chi$. Coefficientwise this equality identifies the image of each $E_\mu^\circ$ with the corresponding $E_\mu$. Since the polynomial map induced by $V\hookrightarrow Q$ is injective, the characteristic-zero identity gives an identity in $V[Z]$ itself:

$$
\sum_{\mu\in\operatorname{supp}(E_\chi)}c_\mu^\circ E_\mu^\circ=1.
$$

The index set remains the support of the characteristic-zero equation; the lifted coefficients are taken at those same exponents. The proof uses equality after the injective coefficient map, not a separate assertion about the support after reduction.

Suppose now that there were polynomials $g,h\in\kappa(V)[X_\sigma]$ of the required bounded degrees with $gh=\bar\chi$. Their coefficients define an assignment $z$ on $S\oplus T$. The support-degree criterion puts the support of $g$ in $S$ and the support of $h$ in $T$. The sum-over-larger-support lemma consequently recovers the original factors from this assignment. Mapping $E^\circ$ by the residue homomorphism gives the factor equation for $\bar\chi$ by `w358928` and the lift identity. Evaluating its coefficient variables at $z$ gives $gh-\bar\chi=0$ by `w768710`. Therefore every reduced $E_\mu^\circ$ evaluates to zero at $z$.

Finally map the identity in $V[Z]$ by coefficientwise residue and then by evaluation at $z$. The image of each product in the sum is zero, but the image of the right-hand side is one. This gives $0=1$ in the residue field, a contradiction. The result is uniform in both the choice of $V$ and the candidate factorization. In particular this passage does not require the residue field to be algebraically closed: the certificate was obtained using algebraic closedness in characteristic zero and then transported by ring maps.

##### Preserving the total degree and excluding every nontrivial factorization

Source: [P.M50659 951–996](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50659.lean#L951-L996); reading edition: [957–1002](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/c681d157777f477f0334bd431a1999e0b39ea1c4/Edition/P/AdditionalResults/G/GoodReductionOfPolarizedSystems.lean#L957-L1002).

The result `w446126` (`almost_all_irreducible_reduction`) starts from an irreducible $\chi$ over $Q$. Its nonzeroness and nonunit property yield $d=\deg\chi\ge1$ by `w629136`. There exists an exponent $\mu_0$ in the support with $\deg\mu_0=d$. The proof argues that otherwise each support exponent has degree at most $d-1$, and the supremum defining the total degree would be at most $d-1$, impossible. The coefficient $c=\chi_{\mu_0}$ is nonzero by the support condition.

Choose one positive exclusion integer for the conjunction of the following properties: integrality of $\chi$; integrality of the constant polynomial with coefficient $c^{-1}$; and the bounded-factorization exclusion `w207693` for each $a\in\operatorname{Fin}(d)$. This is an application of the finite-family and conjunction rules. In particular the set of degree splits tested is finite, fixed before $p$ and $V$ are introduced.

For a nonexcluded prime and valuation subring, lift $\chi$ via `w104935`. The coefficient at $\mu_0$ of the lift maps to $c$. Its inverse $c^{-1}$ is integral by the property of the constant polynomial at exponent zero. Their product is one, so the lifted coefficient is a unit in $V$. It maps to a unit, and hence a nonzero element, in the residue field. By the equality of the lifted residue polynomial with `reducePoly`, $\bar\chi$ has nonzero coefficient at $\mu_0$.

Thus $\bar\chi\ne0$ and $\deg\bar\chi\ge d$. The reverse degree inequality follows directly from the definition of `reducePoly`: it is a finite sum of monomials on the original support, each of degree at most $d$, regardless of whether its reduced coefficient is zero. Consequently $\deg\bar\chi=d$. This degree-preservation argument is necessary because otherwise a positive-degree original polynomial could specialize to a constant or to zero.

A unit in the polynomial ring over the residue field has total degree zero. Since $d\ge1$, the reduced polynomial is not a unit. To verify the other field of `Irreducible`, consider any equality $\bar\chi=g h$ and suppose neither factor is a unit. Both are nonzero by the nonzero product, and `w629136` gives $\deg g,\deg h\ge1$. Additivity of total degree gives

$$
d=\deg g+\deg h.
$$

Set $a=\deg g$. Then $1\le a<d$, so it defines an index of the finite family of exclusions chosen above. The degree inequalities $\deg g\le a$ and $\deg h\le d-a$ are satisfied by definition and the equality of degrees. Applying that family's instance of `w207693` contradicts the factorization. Hence at least one factor is a unit, proving irreducibility of $\bar\chi$.

For $d=1$ there are no positive splits with both factors of positive degree; the same proof excludes them by degree additivity. There is no need to exclude any further primes for that case. All prime exclusions have come from coefficients, their inverses, and the finitely many Nullstellensatz certificates. The result asserts existence of a positive exclusion integer, not an explicit numerical bound for it.

In P.M75435 11–17 the source applies this result to an irreducible polynomial over $Q$, with the given family of valuation subrings of $Q$ satisfying $v_{V_p}(p)<1$ for prime $p$. If $m>0$ is the exclusion integer just obtained, every prime $p>m$ does not divide $m$. For such a prime, an integral lift supplied in the statement `IrreducibleModPrime` has integral coefficients after inclusion. The explicit lift of `w104935` exists, and equals the supplied lift by injectivity of the coefficient inclusion. Their residue polynomials are therefore equal. This passes `w446126` to exactly the irreducibility hypothesis needed in P.M30439; it does not assume that irreducibility is preserved under reduction without an exclusion condition.

#### Good reduction for the coefficient fields

The construction of the valuation family in `P.M75435` uses a stronger input than the existence of a valuation above each prime. The chosen valuation rings have to agree under field embeddings, and independent finite families must remain independent after reduction. The following argument is the original construction of that input in `P.M30439` (`GoodReductionValuationRings`). The valuation convention is multiplicative. Write $v_O$ for the valuation of $O$ and $e_z$ for polynomial evaluation in a tuple $z$ over a field $k$.

##### The coefficient estimates before choosing a model

Source: [P.M30439 13–56](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30439.lean#L13-L56); reading edition: [GoodReductionValuationRings 19–62](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/75217f54a7b7c021a013ff7806525948e3c30feb/Edition/P/AdditionalResults/G/GoodReductionValuationRings.lean#L19-L62).

The evaluation homomorphism `w568829` sends a constant to its image under the field algebra map and a variable to the specified coordinate (`w798877`, `w721031`). For an algebraically independent tuple, `w678771` says that evaluation of a nonzero polynomial is nonzero: otherwise its evaluation agrees with that of zero, contrary to the defining injectivity of algebraic independence.

For a ring homomorphism $\alpha:K\to K'$ and a valuation subring $O$ of $K'$, `w156232` is the homomorphism from $O\cap_\alpha K$ to $O$ obtained by restricting the map both at its source and target. It is local because the strict inequality for the valuation of an element of the comap agrees with the strict inequality for its image. Here and below the notation $O\cap_\alpha K$ denotes the comap, not a set-theoretic intersection of unrelated types.

If every coefficient of a polynomial over $k$ belongs to a valuation ring $V$, the polynomial lifts to a polynomial over $V$ (`w384715`). The source applies the criterion for the range of polynomial coefficient mapping. Every coefficient in the finite coefficient set has a monomial index witnessing it; that coefficient has a lift by its membership in $V$.

The sum estimate `w285731` bounds a sum of products when one factor in each product is integral and the other is bounded by a common valuation value $\gamma$. Indeed, for each summand $x_jm_j$,

$$
v_O(x_jm_j)=v_O(x_j)v_O(m_j)\le v_O(x_j)\le\gamma.
$$

The nonarchimedean finite-sum bound then applies. In `up`, the integral factors are the monomials in the integral tuple $z$. The other factors are the images of the coefficients of $P$. Expanding polynomial evaluation proves

$$
\bigl(\forall\beta,\ v_O(\overline{P_\beta})\le\gamma\bigr)\quad\Longrightarrow\quad v_O(e_z(P))\le\gamma,
$$

where the overline in this display denotes the algebra map into $K$, not residue reduction.

For a finite nonempty family of polynomials $s_i$, `w382937` chooses one coefficient of maximal valuation among the coefficients of the entire family. Although monomial indices need not form a finite type, the coefficient values lie in the finite union of the finite coefficient sets together with zero. A given family index provides a witness of nonemptiness even if every polynomial vanishes.

For $c'\ne0$, `v171196` identifies the coefficient comparison

$$
v_O(\bar c)\le v_O(\bar c')\quad\Longleftrightarrow\quad (c')^{-1}c\in O\cap k.
$$

This is the multiplicative valuation inequality after multiplying by the inverse of the positive value of $\bar c'$. Here $O\cap k$ is the comap along the algebra map.

The condition `v692636` (`CoefficientDominated`) on a finite family $m_j\in K$ is the following bound for every tuple of polynomials $s_j$ and every coefficient index:

$$
v_O(\overline{(s_i)_\beta})\le v_O\left(\sum_j e_z(s_j)m_j\right).
$$

In particular the condition does not mean just that the individual $m_j$ are integral. It controls cancellation in every linear combination with polynomial coefficients.

The criterion `w225675` proves coefficient domination from a residue test. Its hypothesis says that for polynomials with coefficients in $V=O\cap k$, a sum of the indicated form with valuation strictly below one forces every coefficient polynomial to reduce to zero in the residue field of $V$.

Choose a maximal coefficient $c=(s_j)_\gamma$ as above. If it is zero, its value bounds all the other coefficients by zero and the desired inequality follows. Otherwise divide each coefficient polynomial by $c$. By `v171196` the normalized coefficients are integral, so `w384715` lifts every normalized polynomial to a polynomial $t_l$ over $V$ with image $C(c^{-1})s_l$.

The chosen coefficient of $t_j$ is exactly one, as follows from equality of the lifted coefficients after the injective subtype map. If the normalized sum had value strictly below one, the residue test would make $t_j$ reduce to the zero polynomial. Its chosen coefficient would then give $1=0$ in the residue field. Hence the normalized sum has value at least one:

$$
1\le v_O\left(\bar c^{-1}\sum_l e_z(s_l)m_l\right).
$$

Pulling the scalar out of evaluation and the finite sum and multiplying by the nonzero value of $\bar c$ proves domination for the maximal coefficient. The other coefficients are bounded by it. This is the argument in lines 45–56; no division by a zero coefficient is used.

##### Extending a prime valuation with independent residues

Source: [P.M30439 57–97](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30439.lean#L57-L97); reading edition: [GoodReductionValuationRings 63–103](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/75217f54a7b7c021a013ff7806525948e3c30feb/Edition/P/AdditionalResults/G/GoodReductionValuationRings.lean#L63-L103).

The polynomial conversion `w504582` commutes with coefficient mapping. It converts a multivariable polynomial in an option index type into a polynomial in one extra variable with multivariable coefficients. The proof compares the two ring homomorphisms on constants and on the two kinds of variables, the distinguished variable and the other variables.

In `v040221` the coefficient valuation ring is the comap of $O$ to $k$. A multivariable polynomial $t$ over this ring, interpreted as a polynomial in the extra variable, is monic. The hypothesis says that every polynomial over $O$ lifting its image in $K$ has irreducible reduction. Apply this hypothesis to the lift induced by the restricted local homomorphism of valuation rings. The resulting irreducibility is carried through the option-variable equivalence. The commutation formula from `w504582` and the compatibility of the induced residue-field map identify that polynomial with the image of the reduction over $V$.

Monicity is retained by coefficient mapping. Thus irreducibility of the mapped polynomial implies irreducibility of the reduced polynomial in the coefficient residue field, by the monic irreducibility descent lemma. The source does not assume that arbitrary irreducible polynomials remain irreducible under arbitrary coefficient extensions.

Next `w973388` constructs $O$ over a given valuation subring $V\subset k$, when $p$ is prime, $v_V(p)<1$, and $z$ is algebraically independent over $k$. Its output is `w413139 p O z` together with equality of the comap of $O$ and $V$. The four fields of the former record are primality, $v_O(p)<1$, integrality of the coordinates, and the implication that an integer polynomial in $z$ of valuation less than one is divisible by $p$ as a polynomial. This is the original record in [P.M28617 30–34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M28617.lean#L30-L34) ([reading edition 36–40](../../Edition/P/AdditionalResults/V/ValuationSubringsFromTranscendenceBases.lean#L36-L40)).

The condition on $p$ gives characteristic $p$ in the residue field of $V$: the residue of the natural-number cast of $p$ is zero, which is equivalent to characteristic $p$ for a prime $p$. Define

$$
I=\ker\bigl(V[X_\sigma]\longrightarrow\kappa(V)[X_\sigma]\bigr),\qquad \phi=e_z\circ\operatorname{map}(V\hookrightarrow k).
$$

The ideal $I$ is prime since the target is an integral domain. An element outside $I$ has nonzero image under $\phi$: if its image were zero, algebraic independence over $k$ and injectivity of coefficient mapping would force the polynomial to be zero, contrary to its exclusion from $I$. Thus the field-valued map extends to the localization at $I$.

Apply the valuation-ring factorization theorem to this map from the local ring. The resulting map from the localization into $O$ is local. Consequently an element of $V[X_\sigma]$ has image of valuation strictly below one exactly when its reduction as a polynomial is zero:

$$
v_O(\phi(P))<1\quad\Longleftrightarrow\quad\operatorname{map}(\operatorname{res}_V)(P)=0.
$$

All these images belong to $O$. In particular the images of constants and variables are the corresponding field elements and $z_i$, giving the coordinate membership required in the record. The constant $p$ satisfies the strict inequality by reduction in characteristic $p$.

For the divisibility field, compare the integer-coefficient evaluation map with the composite through $V[X_\sigma]$. They agree on every variable, so agree on the entire integer polynomial ring. A strict valuation inequality therefore forces every coefficient of the integer polynomial to vanish in characteristic $p$. Each integer coefficient is divisible by $p$; the criterion for divisibility by a constant polynomial gives the required divisibility.

It remains to verify equality of the comap, not merely one containment. Every element of $V$ maps into $O$ because it is the image of a constant polynomial. Conversely suppose $a\notin V$. Then $a^{-1}\in V$ and is a nonunit there. Its residue is zero. Applying the strict inequality equivalence to the corresponding constant shows that the image of $a^{-1}$ is a nonunit in $O$. The nonunit criterion for a valuation ring implies that $a^{-1}=0$ or its inverse does not map into $O$. The first possibility would imply $a=0\in V$. The second is the required contradiction if the image of $a$ was assumed integral. Thus the valuation ring constructed over $k$ has precisely the specified restriction.

##### Span certificates and a primitive-element model

Source: [P.M30439 98–146](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30439.lean#L98-L146); reading edition: [GoodReductionValuationRings 104–152](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/75217f54a7b7c021a013ff7806525948e3c30feb/Edition/P/AdditionalResults/G/GoodReductionValuationRings.lean#L104-L152).

The lemma `w395834` transfers a uniform bound for a family of dot products to one element of the span of the rows. Assume $z$ is a transcendence basis over the integers and $x$ belongs to the span over a commutative ring $R$ of rows $A_b$. The map $\psi:R\to K$ is a ring homomorphism. Eventually in $p$, for every valuation satisfying `w413139 p O z`, every test row $y$, and every bound $\gamma$, one has

$$
\bigl(\forall b,\ v_O(\psi(y\cdot A_b))\le\gamma\bigr)\quad\Longrightarrow\quad v_O(\psi(y\cdot x))\le\gamma.
$$

The proof uses span induction on the fixed $x$. A generating row uses the hypothesis directly, and zero uses the valuation of zero. For a sum, intersect the two eventual conditions and apply the nonarchimedean sum inequality. For a scalar multiple $cx$, the additional eventual condition is integrality of the fixed $\psi(c)$, by `v509008` in P.M28617. Multiplying by an integral element cannot increase valuation. Thus the prime threshold depends on the fixed span expression, not on the later row $y$ or bound $\gamma$.

In `w370779`, the algebraic characteristic-zero field $k$ embeds over $\mathbb Q$ into its algebraic closure $Q=\overline{\mathbb Q}$. This gives the algebra structure $k\to Q$ and scalar tower. For each prime choose the valuation of `w673033` applied to the empty algebraically independent tuple in $Q$. The tuple is independent over the integers by injectivity of the integer map. The theorem packages these choices as a family $V_p$, together with normality of $Q/k$, algebraicity of $k$ over the integers, and $v_{V_p}(p)<1$ at every prime. Conditions on nonprimes are not asserted.

The row-separation lemma `w399324` works over an integral domain $R$. Suppose the only row $r$ satisfying $r\cdot A_b=0$ for every $b$ is zero. For every coordinate $j$, the conclusion is

$$
\exists\delta\in R\setminus\{0\},\qquad \delta e_j\in\operatorname{span}_R\{A_b\}.
$$

Here $e_j$ is the row with a single entry one. The proof first passes to the fraction field and shows that $e_j$ belongs to the span of the mapped rows. If not, a linear functional separates it from that span, annihilating all mapped rows and taking a nonzero value on $e_j$. Clear the denominators of its values on the finite coordinate basis simultaneously; this gives a row $r$ over $R$. Expanding the mapped rows as sums of coordinate vectors shows $r\cdot A_b=0$ for every $b$. The hypothesis forces $r=0$, contradicting the nonzero value at $j$ because the common denominator is nonzero.

The localization-span lemma now gives a nonzero multiple of $e_j$ in the span over $R$. Unpacking the image span and using injectivity of the fraction-field map identifies the original row with the single-coordinate row of value $\delta$. This argument supplies the fixed coordinate certificates used later; it does not assume that a matrix over $R$ is invertible over $R$.

The auxiliary `w947314` obtains a nonzero polynomial in one extra variable with multivariable polynomial coefficients annihilating any $a\in K$, when $z$ is a transcendence basis over $k$. Algebraicity over the polynomial algebra generated by $z$ supplies a relation over that algebra. The algebraic-independence evaluation equivalence lifts its coefficients back to $k[X_\sigma]$, preserving the nonzero polynomial and its evaluation at $a$.

##### Independent residue coordinates and coefficient domination

Source: [P.M30439 149–198](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30439.lean#L149-L198); reading edition: [GoodReductionValuationRings 155–204](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/75217f54a7b7c021a013ff7806525948e3c30feb/Edition/P/AdditionalResults/G/GoodReductionValuationRings.lean#L155-L204).

The theorem `w993765` upgrades the integer-polynomial condition of `w413139` to algebraic independence over the residue field of any valuation subring $V$ of the algebraic ground field $k$, with the stated residue-field algebra structure into $\kappa(O)$. The residue characteristic of $O$ is $p$, and hence that of $V$ is $p$ as well. The source equips both residue fields with their $\mathbb Z/p\mathbb Z$ algebra structures and uses uniqueness of the map from this prime field to establish the scalar tower.

Every element of $\kappa(V)$ is algebraic over $\mathbb Z/p\mathbb Z$. Lift it to $c\in V$. The assumption that $k$ is algebraic over the integers gives a nonzero integer polynomial annihilating $c$. Replace it by its primitive part, which still annihilates $c$ and has primitive coefficients. Its image in the prime field polynomial ring is nonzero: otherwise every coefficient would be divisible by the prime $p$, contradicting primitivity. Evaluation of the mapped primitive part at the residue of $c$ is zero by the evaluation-map identity. Thus the residue field extension of the prime field is algebraic.

For the residue tuple of $z$, any integer polynomial vanishing after reduction has valuation below one by `w768150` in P.M28617. The divisibility field of `w413139` shows it is divisible by $p$. The criterion `w390991` in that module converts this to algebraic independence over the prime field. Algebraic independence extends over the algebraic coefficient-field extension just established. This is precisely the conclusion of `w993765`; no claim about arbitrary residue-field extensions is needed.

In `v233583`, assume $a$ is integral in $O$ and a monic polynomial $\chi$ over the polynomial ring on $z$ with coefficients in $V=O\cap k$ has $a$ as a root. Its coefficient reduction is irreducible and its degree is $n$. The claim is coefficient domination for the powers

$$
m_j=a^j,\qquad j\in\operatorname{Fin}(n).
$$

Lift the coordinates and $a$ into $O$. Define the evaluation map into $O$ using the restricted coefficient homomorphism. Its composite with the subtype agrees with the original evaluation into $K$, and its composite with the residue map agrees with evaluation at the reduced coordinates after reducing coefficients. The two identities are proved on constants and variables.

It follows that any such polynomial in the extra variable whose evaluation has value less than one gives a polynomial vanishing at the residue of $a$ after coefficient reduction. In particular this holds for $\chi$ itself, since its original evaluation is zero. Its reduced polynomial remains monic with the same degree. The coefficient evaluation into the residue field is injective by `w993765`.

Apply the lower-degree vanishing lemma `low` of P.M28617 to the polynomial with coefficients given by the reductions of the $s_j$ and with degree below $n$. That lemma uses the minimal polynomial over an integrally closed domain: the monic irreducible polynomial of degree $n$ divides the vanishing polynomial, so the latter is zero by the degree inequality. Taking coefficients shows each reduced $s_j$ is zero. The residue test required by `w225675` is therefore proved, yielding the domination bound for the power family. This uses irreducibility after reduction rather than assuming that independent powers automatically remain independent.

The special case `w290733` takes $n=1$, $a=0$ and $\chi=X$. The only power is $a^0=1$, and $X$ is monic and irreducible in the reduced polynomial ring. Thus for each polynomial $P$,

$$
v_O(\overline{P_\beta})\le v_O(e_z(P))\quad\text{for every }\beta.
$$

Together with the upper bound `up` this identifies the valuation of a polynomial evaluation with the maximal coefficient valuation whenever the maximum is chosen as above. The source uses the lower bound in the transport argument next.

The lemma `w755921` compares two valuation rings $O,O'$ on $K$ satisfying the coordinate condition for the same $z$ and having the same comap to $k$. Suppose the family $m_j$ is coefficient dominated for $O$ and integral for $O'$, and

$$
a\,e_z(d)=\sum_j e_z(s_j)m_j,\qquad e_z(d)\ne0,
$$

with $a\in O$. Choose a coefficient $d_\beta$ of maximal $O$-valuation. It is nonzero by the upper bound for $e_z(d)$ and the hypothesis of nonvanishing. Domination and integrality of $a$ give

$$
v_O(\overline{(s_j)_\gamma})\le v_O(e_z(d))\le v_O(\overline{d_\beta}).
$$

The comparison is equivalent to membership of $d_\beta^{-1}(s_j)_\gamma$ in the comap to $k$. The equality of the two comaps transfers it to $O'$. The lower bound `w290733` there shows that each coefficient is bounded by the value of $e_z(d)$ in $O'$ as well.

Apply the polynomial upper bound in $O'$ and the finite-sum bound with the integral family $m_j$. The displayed identity implies

$$
v_{O'}(a)v_{O'}(e_z(d))\le v_{O'}(e_z(d)).
$$

The nonzero evaluation of $d$ has positive value. Cancel it to conclude $a\in O'$. This is one direction of ring containment; the eventual uniqueness theorem supplies the symmetric hypotheses in the reverse direction.

##### The chosen valuations and the irreducible primitive model

Source: [P.M30439 200–304](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30439.lean#L200-L304); reading edition: [GoodReductionValuationRings 206–310](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/75217f54a7b7c021a013ff7806525948e3c30feb/Edition/P/AdditionalResults/G/GoodReductionValuationRings.lean#L206-L310).

The structure `w879198` has two fields: finite generation of $K/k$ and the assertion that every element of $K$ algebraic over $k$ belongs to the bottom intermediate field. The source uses this regularity condition in the proof of absolute irreducibility below. The self-extension has both fields immediately (`w762808`).

The hypothesis `w759576` for a family $V_p$ on $Q$ is eventual irreducibility of reductions of an irreducible multivariable polynomial over $Q$: for sufficiently large primes, every lift over $V_p$ mapping to that polynomial has irreducible residue polynomial. This is the result supplied by `P.M75435`; it is not asserted here for all primes or for all polynomials simultaneously.

`w239167` combines the residue-independence condition for $z$ with the equality of the comap to $k$ and the comap of $V_p$ to $k$. The chosen valuation `w371044` is defined by classical choice for the chosen finite transcendence basis of $K$. Algebraicity of $k$ over the integers identifies the two transcendence-basis conditions in `v042171`. Finite generation gives a finite basis, and `w973388` gives a valuation over the comap of $V_p$ for every prime satisfying the inequality on $p$. Hence classical choice satisfies the required conditions (`w124146`, `w320304`).

The irreducibility lemma `w698778` assumes $z$ is algebraically independent and $\chi\in k[X_\sigma][T]$ is monic, vanishes at $a$ under coefficient evaluation, and has degree at most that of every monic annihilating polynomial over $K$ whose coefficients belong to the subfield generated by $e_z(k[X_\sigma])$. The conclusion is irreducibility of the coefficient extension of $\chi$ to $Q[X_\sigma][T]$, where $Q/k$ is the normal algebraic extension in scope and $K/k$ satisfies `w879198`.

Embed $Q$ into $\Omega=\overline K$ over $k$ and let $\phi:Q[X_\sigma]\to\Omega$ evaluate at the image of $z$. Algebraic independence survives the inclusion of $K$ in $\Omega$ and extension of the algebraic coefficient field to $Q$. Hence $\phi$ is injective, and it supplies the algebra structure used for the minimal polynomial. The coefficient-extended $\chi$ still annihilates the image of $a$ by commutation of the evaluation maps. Monicity makes that image integral over $Q[X_\sigma]$.

Let $f$ be its minimal polynomial over $Q[X_\sigma]$. This polynomial is monic and irreducible and divides every annihilating polynomial over that ring (the ring is integrally closed). For an automorphism $s$ of $\Omega/K$, its restriction to $k$-scalars restricts normally to $Q$. Evaluation intertwines this coefficient action with $s$, since the images of the coordinates $z$ are fixed. The coefficient transform of $f$ therefore also annihilates $a$ and is monic of no greater degree. Divisibility and monicity force the transform to equal $f$.

Taking a coefficient of a coefficient of $f$ gives an element of $Q$ whose image in $\Omega$ is fixed by every automorphism over $K$. The infinite-Galois fixed-field criterion gives a preimage $b\in K$. Since the original coefficient is algebraic over $k$, injectivity shows that $b$ is algebraic over $k$. The regularity field of `w879198` then gives $b\in k$ (in the precise sense of membership in the bottom intermediate field). This argument explains why normality and the regularity hypothesis are both used.

Consequently each evaluated coefficient of $f$ lies in the image of the subfield of $K$ generated by the original polynomial evaluations: its scalar coefficients have just been descended to $k$, and its monomials are in the fixed coordinates. Lift the evaluated polynomial $\phi(f)$ to a monic polynomial $g$ over $K$ of the same natural degree. The polynomial-lifting lemma gives both the equality after mapping and preservation of monicity and degree. The original value $a$ is a root of $g$ by injectivity of the inclusion into $\Omega$, and its coefficients are in the required subfield by the coefficient argument.

The minimal-degree hypothesis on $\chi$ now gives $\deg\chi\le\deg g\le\deg f$. The coefficient extension of $\chi$ is divisible by $f$, is monic, and has degree at most $\deg f$. Thus it equals $f$ and is irreducible. No irreducibility assumption on $\chi$ over $Q$ was used in proving this conclusion.

For `w348426` now take a transcendence basis $z$ over $k$. Put $R=k[X_\sigma]$ and $F=\operatorname{Frac}(R)$. Evaluation is injective on $R$ and extends to $F$. The algebra structures and scalar tower are defined using this extension. Every element of $K$ is algebraic over $R$ by `w947314`, hence algebraic over $F$. Finite generation of $K/k$ supplies a finite generating set of $K$ over $F$ as well: the intermediate field generated by that set over $F$ contains the image of $k$ via constant polynomials and the original generators. The extension $K/F$ is therefore finite-dimensional.

Characteristic zero gives a primitive element $\alpha$ for $K/F$. An algebraic element over $R$ has a nonzero scalar multiple $\theta=y\alpha$ integral over $R$. The multiplier is nonzero and belongs to $R$, so $\alpha$ lies in the field generated by $\theta$ over $F$ and the primitive-element property is preserved. Let $\chi$ be the minimal polynomial of $\theta$ over $R$. It is monic and annihilates $\theta$.

To apply `w698778`, lift any competing monic polynomial with coefficients in the subfield generated by polynomial evaluations to a polynomial over $F$. This is possible because that subfield is contained in the image of $F$. The lift preserves degree and monicity and annihilates $\theta$. The minimal polynomial over the integrally closed ring $R$ maps to the minimal polynomial over its fraction field, so the degree of $\chi$ is at most the degree of this lift. Thus the required irreducibility after extension to $Q$ follows from the preceding lemma.

Finally every $a\in K=F(\theta)$ is the value of a polynomial over $F$ at $\theta$. Integer normalization over the localization supplies a nonzero denominator $d\in R$ and a polynomial with coefficients in $R$ representing $e_z(d)a$. Divide that polynomial by the monic $\chi$ and keep the remainder. Evaluation at a root of $\chi$ is unchanged; the remainder has degree less than $\chi$ by the monic remainder bound. Its coefficients give

$$
e_z(d)a=\sum_{j<\deg\chi}e_z(s_j)\theta^j,\qquad d\ne0.
$$

The same $\theta$ and $\chi$ work for every $a$, although the denominator and coefficient polynomials can depend on $a$. This uniformity in the power family is needed when the prime is chosen before the elements being compared.

##### Eventual domination and uniqueness of the valuation ring

Source: [P.M30439 307–330](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30439.lean#L307-L330); reading edition: [GoodReductionValuationRings 313–336](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/75217f54a7b7c021a013ff7806525948e3c30feb/Edition/P/AdditionalResults/G/GoodReductionValuationRings.lean#L313-L336).

Use the primitive model with the integer transcendence basis, converted to a basis over $k$. Define $n=\deg\chi$ and $m_j=\theta^j$ for $j<n$. The theorem `w258593` records three facts about this family.

First, every element of $K$ has the denominator representation just obtained. Second, a sum of these powers with polynomial coefficients which evaluates to zero has all its coefficient polynomials zero. This follows from `low` before reduction: the absolute irreducibility of the model implies irreducibility over $k$ by monicity, and polynomial evaluation is injective by algebraic independence.

Third, eventually for all $O$ satisfying `w239167` with respect to the fixed basis, the power family is coefficient dominated. To see this, write the monic model as a multivariable polynomial $P$ on the option variable type. The hypothesis of eventual irreducibility applies to its coefficient extension to $Q$. Intersect that eventual condition with integrality of the fixed $\theta$ and all finitely many nonzero coefficient images of $P$. The latter conditions are instances of `v509008` in P.M28617. Coefficients outside the support are zero and require no further prime restriction.

Lift $P$ to a polynomial over the comap of $O$ to $k$. The equality after coefficient mapping and injectivity of that map imply that the converted polynomial is monic and has the original degree. Evaluation at $\theta$ still vanishes. The equality of the comap with the specified restriction of $V_p$ allows `v040221` to use the eventual irreducibility supplied over $Q$. The reduced polynomial is therefore irreducible over the coefficient residue field. Apply `v233583` with the lifted monic relation to get coefficient domination for the fixed powers $m_j$. This proves the third clause for every eligible valuation, not just the chosen valuation.

For `w402393` intersect that eventual domination statement with eventual integrality of the finite family $m_j$. Let $O,O'$ satisfy the good-reduction condition for the same basis at such a prime. They have the same comap to $k$. For arbitrary $x\in K$, choose its denominator representation; the nonzero polynomial denominator has nonzero evaluation. The hypotheses of `w755921` hold with the family $m_j$, and also with the roles of $O$ and $O'$ reversed. Thus $x\in O$ if and only if $x\in O'$. Extensionality of valuation subrings gives equality.

##### Independence estimates uniformly in the coefficient row

Source: [P.M30439 331–365](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30439.lean#L331-L365); reading edition: [GoodReductionValuationRings 337–371](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/75217f54a7b7c021a013ff7806525948e3c30feb/Edition/P/AdditionalResults/G/GoodReductionValuationRings.lean#L337-L371).

Let $K'/k$ and $K/k$ satisfy the finite-generation and regularity hypotheses, with the indicated scalar tower $k\to K'\to K$. For a finite family $g_i$ linearly independent over $K'$, `w017912` proves the eventual inequality

$$
v_O(\overline{c_i})\le v_O\left(\sum_j c_jg_j\right)
$$

for every coefficient row $c$ over $K'$ and every $i$, for every good-reduction valuation $O$ of $K$. The bar denotes the embedding $K'\to K$. The row $c$ is introduced after the prime is chosen.

Choose a finite integer transcendence basis $u$ of $K'$ and a transcendence basis of $K/K'$. Their disjoint union $w$ (the coordinates of the latter basis followed by the embedded coordinates of $u$) is a transcendence basis over the integers for $K$. It is finite because the fixed basis of $K$ is finite. Evaluation of a polynomial over the $u$-variables in the embedded tuple commutes with the embedding $K'\to K$. Renaming into the second summand of the variable type gives the same evaluation at $w$.

Apply `w258593` to $K'$ with basis $u$ and to $K$ with basis $w$. Call the two fixed families $m_l$ and $m'_b$. For each pair $(i,l)$ choose a nonzero denominator $d_{i,l}$ and coefficient polynomials $s_{i,l,b}$ for the element $m_l g_i$ in the second model:

$$
e_w(d_{i,l})m_lg_i=\sum_b e_w(s_{i,l,b})m'_b.
$$

Take the common denominator $D=\prod_{i,l}d_{i,l}$ and choose factors $e_{i,l}$ with $D=d_{i,l}e_{i,l}$. Algebraic independence gives $e_w(D)\ne0$ since each factor is nonzero. This common denominator depends on the independent family and the models, not on the later row.

For a polynomial array $x_{i,l}$ over the $u$-variables the identities combine to

$$
\sum_b e_w\left(\sum_{i,l}\operatorname{rename}(x_{i,l})e_{i,l}s_{i,l,b}\right)m'_b
=e_w(D)\sum_i\left(\sum_l e_u(x_{i,l})m_l\right)g_i.
$$

All coefficients on the right in the inner sum are interpreted in $K'$. The source expands the sums, uses the rename evaluation identity and substitutes the original representations to prove the equality.

View each polynomial $e_{i,l}s_{i,l,b}$ as a polynomial in the new variables over the polynomial ring in the $u$-variables, using the sum-variable algebra equivalence. For each output index $b$ and monomial index $\beta$ of those new variables, take the row of coefficients of these polynomials, indexed by $(i,l)$. The dot product of this row with $x$ is precisely the $\beta$-coefficient of the polynomial on the left after the same variable conversion. This follows from the fact that a renamed $u$-polynomial becomes a constant polynomial in the new variables.

These coefficient rows have zero common annihilator. Indeed if every dot product with $x$ is zero, every converted polynomial on the left is zero, hence every original polynomial there is zero by injectivity of the conversion. The displayed relation then gives zero on the right. Cancel $e_w(D)\ne0$ and use independence of $g_i$ over $K'$; each inner sum vanishes. The independence clause of the first `w258593` model forces all $x_{i,l}=0$ as polynomials.

The row-separation lemma `w399324`, applied over $k[X_u]$, thus supplies for every $(i,l)$ a nonzero polynomial $\delta_{i,l}$ such that the single-coordinate row of value $\delta_{i,l}$ belongs to the span of the coefficient rows. These are the fixed certificates used in the next valuation estimates.

Source: [P.M30439 366–391](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30439.lean#L366-L391); reading edition: [GoodReductionValuationRings 372–397](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/75217f54a7b7c021a013ff7806525948e3c30feb/Edition/P/AdditionalResults/G/GoodReductionValuationRings.lean#L372-L397).

The evaluation of every $\delta_{i,l}$ is nonzero by algebraic independence and injectivity of the embedding. Choose the eventual prime condition by intersecting seven finite or fixed requirements in the source: the change of transcendence basis from the original basis to $w$; coefficient domination of $m'_b$ for $w$; unit valuation of every evaluated $\delta_{i,l}$; the span-bound certificate `w395834` for every single-coordinate row; integrality of $e_w(D)$; integrality of the embedded $u$-coordinates; and integrality of the embedded $m_l$.

The change-of-basis condition retains the comap requirement, since it is independent of the tuple. This makes the good-reduction condition for $w$ available when applying the second model. All seven conditions involve fixed data before choosing $c$.

Now let $c_i\in K'$ be arbitrary. The first model gives a denominator $a_i\ne0$ and polynomials $x_{i,l}$ with

$$
e_u(a_i)c_i=\sum_l e_u(x_{i,l})m_l.
$$

Put $A=\prod_i a_i$ and choose $b_i$ with $A=a_ib_i$. The embedded $e_u(A)$ is nonzero. Replacing $x_{i,l}$ by $b_ix_{i,l}$ gives a common-denominator relation for each $i$,

$$
\sum_l e_u(b_ix_{i,l})m_l=e_u(A)c_i.
$$

Apply the earlier combined identity to this new polynomial array. The value of its left-hand sum is at most the value of $e_u(A)\sum_i c_ig_i$, since the extra factor $e_w(D)$ is integral. By domination of the second model, every individual scalar coefficient of every polynomial on the left has this same upper bound.

The coefficient in the new-variable expansion corresponding to $(b,\beta)$ is a polynomial in the $u$-variables. Its scalar coefficients are exactly the corresponding coefficients of the multivariable polynomial before conversion. This is the coefficient identity for the sum-variable equivalence used at line 386. The upper evaluation bound `up`, using integrality of the embedded $u$-coordinates, bounds its evaluated value by $v_O(e_u(A)\sum_i c_ig_i)$.

Hence every dot product of the array $(b_ix_{i,l})$ with one of the fixed coefficient rows, evaluated in the embedded $u$-tuple, has that bound. Apply the span certificate to the single-coordinate row of value $\delta_{i,l}$. Since its evaluated value is a unit, the resulting bound is

$$
v_O\bigl(\overline{e_u(b_ix_{i,l})}\bigr)\le v_O\left(e_u(A)\sum_j c_jg_j\right).
$$

The finite-sum estimate `w285731`, with the integral family $m_l$, shows that the value of the image of the sum $\sum_l e_u(b_ix_{i,l})m_l$ is bounded by the same right-hand side. Substitute the common-denominator relation. Both sides contain the positive factor $v_O(\overline{e_u(A)})$, so cancel it and obtain the required inequality for $c_i$. This concludes the uniform coefficient bound; no exceptional prime depending on the coefficients $c_i$ was added.

##### Compatibility of the chosen valuations

Source: [P.M30439 393–398](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30439.lean#L393-L398); reading edition: [GoodReductionValuationRings 399–404](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/75217f54a7b7c021a013ff7806525948e3c30feb/Edition/P/AdditionalResults/G/GoodReductionValuationRings.lean#L399-L404).

The last theorem `w978106` takes a $k$-algebra homomorphism $\alpha:K\to K'$ between fields with the given finite-generation and regularity structures. It asserts that eventually in $p$, provided $p$ is prime and $v_{V_p}(p)<1$, the chosen valuations satisfy

$$
W(K',p)\cap_\alpha K=W(K,p).
$$

Choose the finite integer transcendence bases of the two fields. The image of the basis of $K$ is algebraically independent in $K'$ because $\alpha$ is injective. The eventual independence-condition transfer `w500014` of P.M28617, applied in $K'$ to its chosen basis, gives the good coordinate condition for this image tuple at the chosen valuation of $K'$. Pull the coordinate condition back along $\alpha$ (`w413139.v663963`). The comap of that pulled-back valuation to $k$ agrees with the specified restriction of $V_p$ by composition of comaps and commutation of the algebra maps.

The chosen valuation on $K$ also satisfies the good-reduction condition for its own basis. Intersect the eventual conditions with the uniqueness theorem `w402393` in $K$. Both valuations now satisfy the same conditions for the same basis and base valuation; uniqueness gives their equality.

These are the two precise inputs to the characteristic-zero valuation-family assembly in the next subsection. The coefficient estimate implies independence of residue families through the integral-coefficient and residue-zero argument, while the comap equality supplies the compatible residue-field algebra structure. The original proof uses them only eventually at primes; no uniform good reduction at every prime is claimed.


#### Constructing the valuation family in characteristic zero

Original [P.M75435 11–39](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75435.lean#L11-L39); reading [ZeroCharacteristicInputInstances 17–45](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/5857e9196bca7b8b7668559ab10cebe06ed54999/Edition/P/AdditionalResults/Z/ZeroCharacteristicInputInstances.lean#L17-L45). The target record and its existential packaging are [P.M25323 15–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M25323.lean#L15-L24).

The lemma `M.v713283` starts with valuations on the fixed algebraic closure of the rationals for which each prime has valuation strictly below one at its own index. It supplies the earlier `w759576` irreducibility condition. For the specified polynomial and irreducibility input, the call `w446126` returns a positive integer $n$ with the required irreducibility property away from primes dividing $n$. The finite variable type is supplied with a `Fintype` instance. Restrict to $p>n$. For an integral lift of the polynomial, `w104935` identifies a lift and the corresponding reduction from its coefficient membership; injectivity of the subtype polynomial map identifies the two lifts. Apply the earlier irreducibility property using primality, $p\nmid n$ from $0<n<p$, and the strict valuation assumption. This does not assert irreducibility for an arbitrary reduction at every prime.

The conversion `M.w510753` merely repackages the two fields of `w682062` as the earlier finitely-generated-regular structure `w879198`. This is the input required by the preceding good-reduction lemmas.

For an algebraic characteristic-zero field $k$ over $\mathbb Q$, the theorem `v144078` constructs the family of valuation subrings for the existential target `v824674`. The call `w370779` supplies valuations $V_p$ with the strict inequality at prime indices. The chosen valuation at extension $K$ and index $p$ is the earlier construction `w371044 k V K p`. The proof fills the five fields of the record `v035323` in their original order:

1. The value of the prime is strictly below one eventually. Use the prime valuation input and the chosen Gauss valuation identity `w320304`.
2. Every fixed element of a finitely generated regular extension is integral eventually. Take the earlier presentation from `w124146` and the integrality result `v509008`, then apply the Gauss valuation property at the chosen extension.
3. For a fixed algebra homomorphism between such extensions, the comap of the chosen target valuation is eventually the chosen source valuation. Use `w978106`, with the earlier irreducibility lemma and the finite generation/regularity inputs of both fields.
4. For a finite linearly independent family in the larger field, the residue family is eventually linearly independent for every compatible-reduction instance. Take its presentation and the estimate `w017912`; intersect this event with the integrality events for each family member. At a prime in the intersection, lift the family to the subtype of the chosen target valuation ring. In `Fintype.linearIndependent_iff`, take a tuple of residue coefficients with zero linear combination. Apply `w623221` using the comap and residue-compatibility equalities of the supplied instance, and the inequalities from `w017912`. This forces the coefficient tuple to vanish.
5. An algebraically independent family over $k$ remains algebraically independent in the residue field eventually. Restrict its algebraic independence along the injective integer cast; use `w500014` and the chosen Gauss valuation identity. This supplies integrality of the family and the specialized independence condition. Lift to the valuation subring and identify the total reductions with ordinary residues. Equip the residue fields with the algebra structure from the supplied compatible-reduction map, then apply `w993765`.

Each eventual assertion initially expressed at prime indices is transferred to `w727035` by `v662648`. The independence fields quantify over the compatible-reduction instance at the prime; the construction does not fix a single arbitrary residue-field map independently of the comap condition. The earlier lemmas used in these five fields remain published calls. In P.M58826 the base is the algebraic closure of the rationals, which meets the algebraicity and characteristic-zero requirements.

#### Transporting the growth condition between independent embedding families

Original [P.M50803 8–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50803.lean#L8-L59); reading [JacobianGrowthTransfer 14–65](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/5857e9196bca7b8b7668559ab10cebe06ed54999/Edition/P/AdditionalResults/J/JacobianGrowthTransfer.lean#L14-L65). The relevant growth predicate and determinant product are [P.M69038 29–36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69038.lean#L29-L36).

The determinant of the matrix of ordinary derivatives of a dual coordinate tuple is one (`w091098`). Indeed every matrix entry is the Kronecker delta by the duality hypothesis, so the matrix is the identity and its determinant is one. No valuation assumption is needed for this identity.

In `w923894`, let $k$ have characteristic zero and let $\Omega$, $R$, $L$, $L'$ be fields with the displayed algebra and tower structures. There are independent-family coordinate tuples built from $t:\tau\to\Omega$, $y:\kappa\to R$, and embeddings $\iota_i:R\to L$, $\iota'_{i'}:R\to L'$. The transfer assumes a bijection $e:I\simeq I'$ and an $\Omega$-algebra homomorphism $\alpha:L\to L'$ satisfying

$$
\alpha(\iota_i(a))=\iota'_{e(i)}(a).
$$

The source requires finite generation of $L/k$ and that $Z(t,y,\iota)$ is a transcendence basis over $k$. The parameters $m,c,b$ of the growth condition are unchanged by the transfer. For the arbitrary target dual derivations $D'$ and target discrete valuation subring $O$ over $k$, use the supplied analytic-frame result `w676138` to choose a dual derivation family $D$ in $L$. Its characteristic-zero separability field is made available by `hD.v709014`.

The index bijection on combined coordinates is the identity on $\tau$ and $e\times\operatorname{id}_\kappa$ on the remaining indices. Call it $\varepsilon$. It intertwines the coordinate tuples under $\alpha$: on the base coordinates this is the algebra-map compatibility of $\alpha$, and on the other coordinates it is the assumed embedding compatibility.

For a tuple $u$ in $L$, the determinant comparison (original lines 28–37) is

$$
J_{D'}(\alpha\circ u\circ\varepsilon^{-1})=\alpha(J_D(u)).
$$

To see the first change of index, compare the matrix of $D'\circ\varepsilon$ on $\alpha\circ u$ with the target matrix after reindexing both rows and columns by $\varepsilon$. The matrices are equal entrywise after that reindexing, and simultaneous reindexing preserves the determinant. For the second change, the determinant of $D'\circ\varepsilon$ evaluated on the embedded source basis is one, by the intertwining equality and the duality of $D'$. The chain-rule determinant identity `w375084` with the source duality and the scalar restriction of $\alpha$ now identifies the reindexed determinant with $\alpha(J_D(u))$. The determinant factor for the embedded basis is one, so no additional factor remains.

The source then constructs a witness in $L$ whose image meets the target valuation condition. It uses the earlier dichotomy `w271831` for restriction of a discrete valuation: either every image $\alpha(a)$ belongs to $O$, or the comap of $O$ is a discrete valuation ring. In the first case choose the source basis tuple for $u$, the coefficient $a=g$, and $\beta=1$; the determinant-one identity gives the required equality and all image integrality conditions hold.

In the second case the comap is discrete, and the target hypothesis that $O$ contains the base field gives the same base-field condition for the comap, because $\alpha$ is a base-algebra map. Apply the given growth predicate in $L$ with $D$ and this comap. It gives a tuple $u$ integral there and the valuation inequality with the height factor of $b$.

By `w549013` choose $\beta$ in $\{1\}\cup\operatorname{range}(b)$ (viewed in $L$) realizing this height factor. This is a finite maximum, with one included; the source does not need to choose a coefficient of maximal valuation from an empty family. Replacing the height by the valuation of $\beta$ and collecting the powers, apply `ValuationSubring.valuation_le_iff` to obtain an integral coefficient $a$ such that

$$
g=a\,\beta^c J_D(u)^m.
$$

In either case $\alpha(a)$ and all $\alpha(u_i)$ belong to $O$, and $\beta$ belongs to the indicated finite set. The tuple used in the target is $\alpha\circ u\circ\varepsilon^{-1}$, which is integral by construction.

For the target height comparison, if $\beta=1$, its image has valuation one, at most the target height by `w017923`. Otherwise $\beta$ is an image of some $b_i$, and $\alpha$ commutes with the coefficient algebra map. The valuation of that image is bounded by the target height by `w647261`. Consequently

$$
v_O(\alpha(\beta))\le h_O(b).
$$

Apply $\alpha$ to the witness equality and use the determinant comparison. Since $v_O(\alpha(a))\le1$, the valuation of the target element is at most $h_O(b)^c$ times the $m$-th power of the determinant valuation for the target integral tuple. This is exactly the target growth predicate. The proof works for the arbitrary target $D'$ and $O$ introduced at the beginning.

This result is applied in P.M58826 100–112 to maps given by the independent-compositum input, one for each family of permutations within the blocks. Each of the $N$ blocks independently permutes its $r$ coordinates. It allows the growth restriction proved for an evaluated element in a chosen compositum to be carried to the permuted evaluation in any other admissible compositum. The antisymmetrized array then satisfies the same growth restriction by submodule closure. The original proof does not require every independent compositum to be literally the same field.

### The determinant-product assembly

Source: [P.M58826 15–63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M58826.lean#L15-L63); reading edition: [ReductionOfIntegralCombinations 21–69](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/1a80799d84cc3bb660feca36c9b46b6cb211960d/Edition/P/AdditionalResults/R/ReductionOfIntegralCombinations.lean#L21-L69).

The coefficient field in this module is the algebraic closure of $\mathbb Q$. The result `w711833` packages a finitely generated extension of this field into `w682062`. The existing `w684624` structure is used with the given finite-generation property, and the regularity field follows because an integral element has an irreducible minimal polynomial, which over the algebraically closed base has degree one. It thus belongs to the bottom intermediate field.

The local coefficient results use valuation subrings $O$ of $K$ and $O'$ of an extension $K'$ together with their compatibility instance. For the first formula it suffices that each $f_i$ belongs to $O'$. For integral coefficients $a_i\in O$, `w428410` uses the reduction-of-sums result `w427647` and the equality `w155066` for coefficients to express the reduction of $\sum_i a_if_i$ as the combination of the reduced family by the reduced coefficients.

Now assume the reductions of the $f_i$ are linearly independent over the residue field of $O$. If an arbitrary coefficient array over $K$ has a combination with nonzero reduction, `w629876` first establishes integrality of that combination: failure of membership would force the reduction to be zero. The result `co`, applied with the reduced independence, then gives integrality of all its coefficients. In `w219121`, the maximum of their valuations is therefore at most one. Were it strictly below one, every integral coefficient would have zero reduction by `w397593`, and `w427647` would give zero for the combination. Hence the maximum is exactly one. This is a statement about the maximum valuation, not a claim that every coefficient is a unit.

`v791119` combines these results with the alternating extraction. The hypotheses include the valuation family and its compatibility, a nontrivial filter $U$ below the prime-at-top filter (not necessarily an ultrafilter at this lemma), linear independence of the product family over $\Omega$, the eventual existence of integral expressions of $F_p$, and the eventual independent spanning residue rows $B_p$. The finitely generated submodule $M$ is over the algebraic closure of $\mathbb Q$; every element has an evaluation representation. The last eventual condition supplies the precise span inclusion for the span of reductions of products from $F_p$ and the reductions of elements of $M$.

In the source the prime-at-top filter is $\operatorname{atTop}\sqcap\operatorname{principal}\{p:p\text{ prime}\}$. Thus $U\leq$ that filter permits every eventual property on large primes to be used on $U$.
The valuation-family record `v035323` is [P.M25323 10–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M25323.lean#L10-L23) ([reading 16–29](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/9780e3dae32be75ae2d8cb1ce3e3bfa6e087500b/Edition/P/AdditionalResults/M/ModPReductionHypothesisStatements.lean#L16-L29)). Its field class `w682062` includes characteristic zero, finite generation over the base, and the assertion that elements algebraic over the base are in the bottom intermediate field.
For a fixed pair of such extensions with a scalar tower, `hW.ind` preserves a finite linearly independent family after reduction eventually and for every compatible residue-algebra instance. The record's `map` field gives the comap equality eventually for any given base-algebra map.
These quantifiers allow `v791119` to use two residue-field extensions at the same prime without requiring all fields and maps to be simultaneously compatible at every prime.

Use `w969694` once to choose a finite family $w_i$ of antisymmetrized coefficient arrays with $k$-linearly independent evaluations. It is fixed before passing to the eventual primes. Denote the finite product family by $X_J=\prod_{a\in\Lambda\times\rho}\iota_a(\psi_{J(a)})$ and the finite evaluated alternating family by $Y_i=\operatorname{ev}_X(w_i)$.
The eventual intersection in P.M58826 51–52 contains the three hypotheses `hF`, `hB`, `h` and six additional conditions obtained from the valuation-family record and its consequences:

- `w628036` for $(\Omega,L)$ gives a compatible residue-algebra instance for the product family.
- `w628036` for $(k,L)$ gives a compatible residue-algebra instance for the evaluated alternating family.
- `w086263` for $(X_J)_J$ makes every product-family element integral in $W_{L,p}$.
- `w086263` for $(Y_i)_i$ makes every alternating-family evaluation integral in $W_{L,p}$.
- `hW.ind Ω L` preserves the independence of $(X_J)_J$ over $\overline\Omega_p$.
- `hW.ind k L` preserves the independence of $(Y_i)_i$ over $\overline k_p$.

All six conditions are available on $U$ by its filter bound. The local instances in the first two conditions are extracted from `Nonempty`; they are used with the corresponding independence statements.
At a prime in this intersection, apply `w348959` with $q=q_{L,p}$, $r$ the residue homomorphism on $W_{\Omega,p}$, and the original $F_p,B_p,M$. Its integral evaluation formula `lc` comes from `w428410` for the product family, and its nonzero-image integrality condition `co` comes from `w629876` for the same family.
The result is an array $a$ and an integral array $a'$ with $\operatorname{ev}_X(a)\in M$, $q_{L,p}(\operatorname{ev}_X(\mathcal A a))\ne0$, and the equations

$$
\mathcal A a=\operatorname{incl}_{\Omega,p}\circ a',\qquad r_{\Omega,p}\circ a'=cW_{B_p}.
$$

Here $c$ is a residue-field scalar; it is not part of the fixed coefficient family. The normalization step must be applied to the coefficients over $k$, not to the entries of $a'$ over the valuation subring of $\Omega$.

Expand $\mathcal A a$ in the fixed family $w_i$ using the spanning property from `w969694`, obtaining coefficients $T_i$ in the ground field. Linearity of evaluation rewrites its nonzero reduction as the nonzero reduction of the combination of the evaluations of $w_i$. Apply `w219121` to this combination to get maximum coefficient valuation one. The expansion identifies the combination of $w_i$ with the image of $a'$; their residue identity is unchanged. Eventual choice supplies $T_p$ for all indices with the required properties eventually. Independence of the evaluated $w_i$ implies independence of the $w_i$ themselves. This proves the result with a fixed finite family and varying normalized coefficient tuples.

#### The final witness for all independent embedding families

Source: [P.M58826 65–147](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M58826.lean#L65-L147); reading edition: [71–153](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/1a80799d84cc3bb660feca36c9b46b6cb211960d/Edition/P/AdditionalResults/R/ReductionOfIntegralCombinations.lean#L71-L153).

`w451891` proves the type `w175945`. After introducing the original inputs, choose the compatible family of valuations on the algebraic closure of $\mathbb Q$. The supplied result `w395834` gives the parameters $m,c,l,b$ and the submodule $E$, an ambient finite-dimensional coefficient span, and the sets $F_p$ with the stated generation and specialization properties. The proof retains $m>1$, the nonzero submodule $E$, the containment in the ambient span, and the hypothesis that ratios from $E$ generate the whole extension. It chooses an independent family $\psi_j$ spanning the ambient submodule via `w002935`.

Choose the ultrafilter from `w304660` for the modulus $m$, and apply `w200465` to the residue coefficient sets associated to $F_p$. This fixes the number $r$ of independent spanning rows $B_p$ eventually. Every element of $F_p$ belongs to the ambient span; for eventual primes the family $\psi_j$ is integral and independent after reduction. Applying `co` to the coefficient representation and the membership property of $F_p$ gives integral coefficients. This establishes the eventual input needed by `v791119`.

For every $N$, the supplied independent-compositum construction `pow` gives a common extension $L$ with embeddings indexed by $\operatorname{Fin}(N)\times\operatorname{Fin}(r)$. The second part of that construction gives the finite-generation information, independence of product families, and compatible maps to other independent families. The ground-field algebra structure of $L$ is the composition through $\Omega$; the scalar tower is established from that definition. The field is given the required `w682062` structure using finite generation and `w711833`. The submodule from `hM` comes with finite generation and the product-span condition. Its elements have evaluation representations by `v492965`.

Apply `v791119`. Its final eventual span input is obtained by intersecting the eventual condition supplied by `hM` with the congruence condition on primes. It gives a family $w_{N,i}$ and normalized coefficients $T_{N,p}$ whose combination is eventually integral with residue a scalar multiple of the block minor product. The source additionally proves that arbitrary ground-field combinations of the $w_{N,i}$ give the required `w767388` condition in *every* independent embedding family of the specified size, including reindexings to any finite index type $I$.

For this last assertion, use linearity and reduce to one $w_{N,i}$, which is the antisymmetrization of an evaluation representative in the distinguished submodule. The evaluation of its antisymmetrization is the signed sum from `w891728`. For each family of within-block permutations `π : Fin N → Equiv.Perm (Fin r)`, the supplied compatible-map property gives a map from the chosen compositum to the arbitrary target. Apply the growth transfer result `w923894` to the original representative and this map. Commutation of algebra homomorphisms with evaluation (`w465004`) identifies its image with the corresponding permuted evaluation. The submodule closure under signed sums and scalar multiplication proves the desired condition for every coefficient choice.

After choosing the families simultaneously for all $N$, apply the supplied `w632206` to the tuple with components indexed by $(N,i)$. Each block is eventually normalized by the result just proved. Thus obtain one tuple $T'$ with a nonzero coefficient in every block, together with the simultaneous transfer of weighted-homogeneous relations. For each $N$ the resulting array $s_N=\sum_i T'(N,i)w_{N,i}$ is nonzero by independence of the family $w_{N,i}$. From $s_1\ne0$, choose a nonzero sample and identify it with a one-block sample $J_0$ using the fact that $\operatorname{Fin}(1)$ is subsingleton.

Apply `pass` using the residue-zero implication from `w397593` and `w155066`, the weighted-homogeneous transfer hypothesis supplied by $T'$, and the eventual product-lift identities. Write $u$ for the restriction of $s_1$ to one-block samples; its pivot $u(J_0)$ is nonzero. The first conclusion and `v870094` give, for every $N$, a nonzero scalar $g_N$ such that $s_N=g_NW_{C_u}$. At $N=1$ a zero sampled minor of $C_u$ would force the chosen nonzero value of $s_1$ to be zero. Thus this minor is nonzero, and `v255836` makes the family of row combinations of $\psi$ with coefficients $C_u$ independent.

Write $u(J)=s_1(J\circ\operatorname{snd})$. The new row matrix in lines 127–136 is $A=\operatorname{ad}(u,J_0)$, and the new generators (in terms of the *ambient* family $\psi$) are

$$
\widetilde\psi_b=\sum_{j\in\operatorname{Fin}(\nu)}A_{bj}\mathbin{\cdot}\psi_j.
$$

The equality `pr 1` at the nonzero sample is $u(J_0)=g_1D_A(J_0)$: the block product has just one factor. If the sampled minor vanished, the right side would be zero, contradicting the choice of the sample. Thus `v255836` applies to the ambient independent family and the sampled minor of $A$.
For $g\in E$, its coefficient row $e:\operatorname{Fin}(\nu)\to\Omega$ is chosen from the representation in the span of the ambient family, using $E\le V$.
The eventual intersection at lines 135–136 is exactly `hB`, `w086263 hW e`, and `hW.mem R g` pulled back to $U$.
Let $e'_p(j)=\langle e(j),e(j)\in W_{\Omega,p}\rangle$ on this eventual intersection. The containment $E\cap W_{R,p}\subseteq F_p$ implies $\sum_j e'_p(j)\psi_j=g\in F_p$, so that $r_p\circ e'_p$ belongs to the set `v040221` by this very representative.
The spanning component of `hB` then gives $r_p\circ e'_p\in\operatorname{span}(\operatorname{range}B_p)$, which is exactly the eventual condition on $e$ in the second component of `pass`. Notice that no change of the representative $e$ with $p$ is needed.
The second defect identity states, after returning to characteristic zero, that

$$
e(j)u(J_0)=\sum_{b\in\operatorname{Fin}(r)} e(J_0(b))A_{bj}\quad\text{for every }j.
$$

Since the fixed pivot is nonzero, `w635653` gives the combination with coefficients $e(J_0(b))/u(J_0)$, proving $g\in\operatorname{span}_\Omega\{\widetilde\psi_b\}$.
The inclusion for $E$ holds for every $g\in E$ even though the eventual set used in its proof may depend on $g$. A single prime working for all elements of $E$ is not required.
Applying `w546738` to this inclusion, $E\ne0$ and the original ratio-generation assumption proves both positivity of $r$ and generation by the ratios of the fixed new generators. Thus all three fields of `w450223` hold for $\widetilde\psi$.

For a finite block type $\Lambda$, let $N=|\Lambda|$ and $\epsilon:\operatorname{Fin}(N)\simeq\Lambda$ be the inverse of the finite-type equivalence with $\operatorname{Fin}(N)$. The equality `pr N` first gives $g_N\in\Omega\setminus\{0\}$ such that $s_N=g_NW_A$. Only after this choice does the proof introduce the arbitrary independent family $\iota$ on $\Lambda\times\operatorname{Fin}(r)$.
Apply the earlier universal growth property with $e=\epsilon\times\operatorname{id}_{\operatorname{Fin}(r)}$ and the coefficients $T'(N,i)$. Its evaluated array is $s_N$ and its evaluation matrix is $X_{(l,a),j}=\iota_{(\epsilon(l),a)}(\psi_j)$.
By linearity and `w752149`, that element is

$$
\operatorname{ev}_X(s_N)=g_N\mathbin{\cdot}\prod_{l\in\operatorname{Fin}(N)}\det\left(\sum_j A_{bj}\mathbin{\cdot}\iota_{(\epsilon(l),a)}(\psi_j)\right)_{a,b}.
$$

Each matrix entry is $\iota_{(\epsilon(l),a)}(\widetilde\psi_b)$ by preservation of scalar multiplication and finite sums. Reindexing the product via $\epsilon$ gives precisely $g_N\mathbin{\cdot}\texttt{w059037}(\widetilde\psi,\iota)$. This is the equality used in P.M58826 143–147, not a new growth estimate.
The $m,c,l,b$ parameters remain those of `w350496`; $m>1$ implies the required $m>0$ at line 137. The eventual spanning basis from `w200465` fixes the rank $r$ before the choice of $T'$. The tuple $T'$ and pivot $J_0$ then determine the new generators from the ambient family. All witness choices therefore occur in the order specified by `w459012`, and the same scalar $g_N$ works for every admissible family with that finite block type.

## From determinant-ratio fields to the general-type descent

The determinant-ratio argument uses independent copies of a finitely generated field, together with the nonzero minor and block embedding results w896348 and w224932.
The next step is not another independence argument.
It constructs a nonzero regular section for a ratio field by combining the bounds on many copies, and then descends the general-type assertion to the original ground field.
The proof is w926698 in P.M27906.
We first trace the auxiliary denominator, valuation and algebraicity lemmas in P.M32617.
They are used with the ratio-field inclusions and compatible slice embeddings proved in the earlier portions of P.M27906.

### A simultaneous denominator in one power of a span

In den, let $F\subseteq L$ be fields, $\rho:P\to L$ a family whose range contains one, and $(w_i)_{i\in I}$ a finite tuple in the intermediate field generated by $\rho$ over $F$.
Put

$$
V=\operatorname{span}_F(\operatorname{range}\rho).
$$

The required data are a natural number $`C`$ and a nonzero $f\in L$ satisfying

$$
f\in V^C,\qquad fw_i\in V^C\quad(i\in I).
$$

See [P.M32617 9–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L9-L14) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L15-L20).
There is no assumption that $P$ is finite in this lemma.
The finiteness required for the common exponent and denominator is that of $I$.
The presence of one among the generators implies that the unit submodule is contained in $V$.
Hence the powers $V^C$ increase with $`C`$.
This monotonicity is used twice, first for sums and later to choose a single degree for all elements.

The intermediate field generated by $\rho$ is distinguished from the subalgebra generated by $\rho$.
Write $`A`$ for the latter.
First prove that every element of $`A`$ belongs to some power of $V$.
See [P.M32617 15–27](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L15-L27) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L21-L33).
For a generator $\rho(p)$ take exponent one by the definition of the span.
For a scalar in $F$ take exponent zero since the zeroth power is the unit submodule.
For a sum of elements with witnessing exponents $C_1,C_2$, take $\max(C_1,C_2)$.
Both summands belong to this larger power by monotonicity, so their sum does also by additive closure.
For a product use $C_1+C_2$.
The two original memberships multiply to a membership in $V^{C_1}V^{C_2}=V^{C_1+C_2}$.
These are exactly the cases of subalgebra adjoin induction.
In particular this argument concerns algebra expressions, not arbitrary field expressions involving inverses.
The treatment of inverses is the next step.

For every $w_i$ use the description of a generated intermediate field by quotients of elements of $`A`$.
See [P.M32617 28–33](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L28-L33) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L34-L39).
Choose $r_i,s_i\in A$ with $w_i=r_i/s_i$.
The field's division is totalized.
If $s_i=0$, then $w_i=0$, and one may instead use the denominator one.
If $s_i\ne0$, multiply the quotient identity by $s_i$ to obtain $s_iw_i=r_i\in A$.
Thus in all cases choose $s_i\ne0$ in $`A`$ with $s_iw_i\in A$.
Define

$$
f=\prod_{i\in I}s_i.
$$

Its factors are nonzero, so $f\ne0$.
The product belongs to $`A`$ since each factor does.
Apply the preceding induction result to $f$, obtaining $C_0$ with $f\in V^{C_0}$.

For every $i$, split the finite product into the factor $s_i$ and the product over all other indices.
See [P.M32617 34–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L34-L40) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L40-L46).
This gives the field identity

$$
fw_i=\left(\prod_{j\ne i}s_j\right)(s_iw_i).
$$

The factor on the left inside the parentheses is in $`A`$, by closure under finite products.
The second factor is in $`A`$ by the choice of $s_i$.
Hence $fw_i$ belongs to $`A`$.
The induction result supplies an exponent $C_i$ with $fw_i\in V^{C_i}$.
Take $C=\max(C_0,\sup_{i\in I}C_i)$, using the finite supremum in the source.
Then $C\ge C_0$ and $C\ge C_i$ for every $i$.
Monotonicity puts the denominator and all numerator products in $V^C$.
If the tuple is empty the denominator is the empty product one and the finite supremum is zero.
No positive lower bound on $`C`$ is required by den.
This flexibility is used in the later choice $Cm+m$, which is positive even when $C=0$.

### Products of power-span elements under different embeddings

The next lemma w683382 is about fields $B,L$ over $F$, a finite index type $I$, and $F$-algebra maps $\alpha_i:B\to L$.
Let $\rho:P\to B$, let $G\in L$, and let $U$ be an $F$-submodule of $L$.
Suppose

$$
G\prod_{i\in I}\alpha_i(\rho(\pi(i)))\in U
\qquad\text{for every }\pi:I\to P.
$$

The conclusion for any family $f_i\in\operatorname{span}_F(\operatorname{range}\rho)^C$ is

$$
G^C\prod_i\alpha_i(f_i)\in U^C.
$$

See [P.M32617 42–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L42-L44) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L48-L50).
The quantifier over $\pi$ allows the generators in distinct factors to be chosen independently.
It is not limited to a single common generator.

To prove this, put $V_i=\operatorname{span}_F(\operatorname{range}(\alpha_i\circ\rho))$.
See [P.M32617 45–52](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L45-L52) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L51-L58).
The first step is the inclusion

$$
(FG)\prod_i V_i\subseteq U.
$$

Here $FG$ is the singleton span of $G$.
The product of the spans is the span of the products of elements in their respective generating sets.
Multiplication by the singleton span gives the span of elements $G\prod_i v_i$, with $v_i$ in the range of $\alpha_i\circ\rho$.
For each such finite product, choose a preimage $\pi(i)$ of $v_i$ in $P$.
The given hypothesis puts the resulting generating element in $U$.
Taking the span proves the inclusion, not just membership for a particular choice of factors.
Raise both submodules in this inclusion to the $`C`$th power.
Order preservation gives

$$
(FG)^C\prod_i V_i^C\subseteq U^C.
$$

See [P.M32617 53–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L53-L60) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L59-L66).
The equality used here distributes powers over products, including the finite indexed product.
The element $G^C$ belongs to $(FG)^C$ by the power membership lemma.
Each $\alpha_i(f_i)$ belongs to $V_i^C$ because the algebra map sends the span of $\rho$ to the span of its image and commutes with powers of submodules.
In the source these facts are applied to the linear map underlying $\alpha_i$.
Thus the product of the images belongs to $\prod_i V_i^C$.
Multiplying this membership by that of $G^C$ gives the claim.
The degree is $`C`$ in each copy, while the common factor is raised to $`C`$ only once.
This is the precise exponent needed in the local valuation calculation.

### A root bound for a monic polynomial

The valuation lemma v485831 works with a multiplicative valuation $v:L\to\Gamma_0$ and a monic polynomial $p\in K[X]$ for a coefficient field $K\subseteq L$.
Let $x\in L$ be a root of $p$.
Suppose $\gamma\ge1$ and every coefficient of $p$ has value at most $\gamma$ after mapping into $L$.
The conclusion is $v(x)\le\gamma$.
See [P.M32617 62–67](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L62-L67) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L68-L73).
Assume for contradiction that $v(x)>\gamma$.
Then $v(x)>1$ and in particular $v(x)>0$.
Let $d=\deg p$.
Monicity makes the leading coefficient equal to one.
Separate the leading term in the root equation to get

$$
\sum_{i<d}p_i x^i=-x^d,
$$

with the coefficient maps into $L$ understood.
For each $i<d$, multiplicativity and the coefficient bound give

$$
v(p_i x^i)\le\gamma v(x)^i.
$$

The strict inequality $\gamma<v(x)$ and positivity of $v(x)^i$ imply

$$
\gamma v(x)^i<v(x)^{i+1}\le v(x)^d.
$$

See [P.M32617 68–75](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L68-L75) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L74-L81).
The last inequality uses $i+1\le d$ and $v(x)\ge1$.
The ultrametric finite-sum bound therefore makes the value of the entire sum strictly less than $v(x)^d$.
It applies because this upper bound is positive and every summand satisfies the strict comparison.
But the root equation identifies the sum with $-x^d$.
The valuation of minus one is one, so its value is exactly $v(x)^d$.
This contradicts the strict inequality.
The argument is valid in the ordered value group of the valuation; it does not require a real absolute value.
A monic constant polynomial has no root, and the same root equation already excludes that case.
The proof gives the bound with $\gamma$ itself, rather than a factor depending on $d$.

### A primitive element with uniformly controlled coefficients

The theorem w228561 is for a finite-dimensional extension $B/K$ with $\operatorname{char}K=0$, and a finite tuple $b_i\in B$.
It chooses an element $\theta\in B$, a monic polynomial $\chi\in K[X]$, and a finite subset $T\subset K$.
These data are chosen before the target fields or maps.
See [P.M32617 77–81](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L77-L81) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L83-L87).
For any fields $K',L$ with a $K'$-algebra structure on $L$, consider ring maps $\beta:K\to K'$ and $\alpha:B\to L$ satisfying

$$
\alpha(a)=\beta(a)\quad(a\in K)
$$

after the respective maps into $L$.
Then every image $\alpha(x)$ for $x\in B$ is in $K'(\alpha(\theta))$.
The mapped polynomial $\chi^\beta$ is monic and has $\alpha(\theta)$ as a root.
For every valuation ring $O$ of $L$ and every $\gamma\ge1$, a bound by $\gamma$ on the values of all images of $T$ implies the same bound on all $\alpha(b_i)$.
There is also a separate integrality conclusion: if all images of $T$ lie in $O$, then all coefficients of $\chi^\beta$ lie in $O$ and

$$
v_O((\chi^\beta)'(\alpha(\theta)))=1.
$$

The last condition is a unit-value assertion, stronger than integrality of the derivative.
The proof includes the inverse of the derivative value among its auxiliary elements to obtain it.

Since the extension is finite-dimensional and characteristic zero, it is finite separable.
See [P.M32617 82–88](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L82-L88) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L88-L94).
The primitive-element theorem supplies $\theta$ with $B=K(\theta)$.
Take $\chi=\minpoly_K(\theta)$.
Make a finite auxiliary tuple $u$ indexed by two successive option types over the index set of $b$.
The entry at the outer none is $\theta$.
The entry at the inner none is $(\chi'(\theta))^{-1}$.
The remaining entries are the original $b_i$.
The set $T$ is the union of the finite sets of coefficients of the minimal polynomials of these elements.
Every $u_j$ is algebraic over $`K`$ by finite dimensionality.
Its minimal polynomial is monic.
Thus $T$ is a finite subset of the original field $`K`$.

For any polynomial $p\in K[X]$ and any $x\in B$, compatibility of $\alpha$ and $\beta$ gives the evaluation identity

$$
\alpha(p(x))=p^\beta(\alpha(x)).
$$

The source uses the polynomial evaluation/map lemma with equality of the two ring homomorphisms on coefficients.
Applying this identity to the minimal polynomial of $\theta$ proves that $\alpha(\theta)$ is a root of $\chi^\beta$.
Monicity is preserved under mapping coefficients.
To prove generation of the images, use $B=K(\theta)$ and intermediate-field adjoin induction.
See [P.M32617 89–95](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L89-L95) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L95-L101).
The image of the generator $\theta$ lies in $K'(\alpha(\theta))$ by definition.
The image of each coefficient in $`K`$ lies in the image of $K'$ by the compatibility condition.
Images of sums, inverses and products stay in that intermediate field since $\alpha$ is a ring homomorphism between fields and the target is a field.
Consequently every $\alpha(x)$ is in that intermediate field.
This proves containment of the image, not yet equality with all of $L$; the latter will require the slice-generation theorem.

Fix a valuation ring $O$ of $L$.
See [P.M32617 96–104](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L96-L104) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L102-L110).
Suppose the images of $T$ have value at most $\gamma$.
Every coefficient of the mapped minimal polynomial of an auxiliary element has value at most $\gamma$.
For a coefficient that was zero before mapping, this follows from its image being zero.
For a nonzero coefficient, it belongs to the coefficient set of that minimal polynomial, hence belongs to the finite union defining $T$.
The mapped minimal polynomial is monic, and the image of the auxiliary element is a root by the evaluation identity.
For $\gamma\ge1$, apply v485831 to each such polynomial.
It gives the bound

$$
v_O(\alpha(u_j))\le\gamma
$$

for every auxiliary index $`j`$.
In particular this holds for all the original entries $b_i$.
The proof did not choose separate sets $T$ for different valuations, target maps or bounds.

Now assume all images of $T$ lie in $O$.
See [P.M32617 105–110](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L105-L110) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L111-L116).
In the multiplicative valuation convention, the membership means value at most one.
Use the preceding coefficient comparison with $\gamma=1$ for the minimal polynomial of $\theta$.
It puts every coefficient of $\chi^\beta$ in $O$.
Use the root bound with $\gamma=1$ at the outer none to put $\alpha(\theta)$ in $O$.
The inner none gives

$$
v_O(\alpha((\chi'(\theta))^{-1}))\le1.
$$

Separability implies $\chi'(\theta)\ne0$, because $\theta$ is a root of its separable minimal polynomial.
The ring map $\alpha$ is injective as a map of fields, so the image of the derivative value is nonzero.
The use of the inverse auxiliary element is therefore legitimate.

To prove the other half of the derivative assertion, expand the derivative evaluation as a finite sum.
See [P.M32617 111–117](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L111-L117) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L117-L123).
A term has a coefficient of $\chi^\beta$ multiplied by a natural-number factor and a power of $\alpha(\theta)$.
Each coefficient is in $O$.
The natural-number factor lies in $O$ since it is a subring containing one.
Each power of the integral root lies in $O$.
Thus the sum lies in $O$ and its value is at most one.
Mapping polynomials commutes with differentiation.
The evaluation identity therefore identifies $(\chi^\beta)'(\alpha(\theta))$ with $\alpha(\chi'(\theta))$.
Its inverse has value at most one by the auxiliary-element bound.
Since the value itself is positive, inversion reverses the inequality and yields value at least one for the derivative.
The two comparisons give exactly value one.
This completes w228561 with the same finite set $T$ for the root bounds and for the unit derivative condition.
The later application interprets this condition together with monicity, the root equation and coefficient integrality as w862183.

### Transfer of algebraicity through a field map

The lemma w249451 is used when the coefficient field on the target is not the image of the original coefficient field.
Let $B/F$ and $L/K$ be field extensions, and let $\varphi:B\to L$ be a ring homomorphism.
Assume all images $\varphi(c)$ of $c\in F$ are algebraic over $`K`$.
For a set $S\subseteq B$, also assume every image $\varphi(s)$ for $s\in S$ is algebraic over $`K`$.
If $x$ is algebraic over $F(S)$, the claim is that $\varphi(x)$ is algebraic over $`K`$.
See [P.M32617 119–127](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L119-L127) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L125-L133).
First prove by intermediate-field adjoin induction that every element of $F(S)$ maps to an element algebraic over $`K`$.
The generator case is the hypothesis on $S$.
The coefficient case is the hypothesis on $F$.
For the sum case use closure of algebraic elements under addition in $L$ and preservation of addition by the map.
For the inverse case use closure under inverses, including the totalized inverse of zero.
For the product case use closure under multiplication.
Thus the entire coefficient field for the algebraicity of $x$ maps into the relative algebraic closure of $`K`$ in $L$.
Corestrict the restriction of $\varphi$ on $F(S)$ to that relative algebraic closure.
See [P.M32617 128–129](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L128-L129) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L134-L135).
This is an injective field map and its composition with the inclusion into $L$ equals the restriction of $\varphi$.
Transport the algebraicity of $x$ along these two compatible maps.
The result is algebraicity of $\varphi(x)$ over the relative algebraic closure of $`K`$ in $L$.
That closure is algebraic over $`K`$ by definition, so restricting scalars gives algebraicity over $`K`$.
This argument permits coefficients to move into a larger algebraic field, rather than requiring a specified $`K`$-algebra map on all of $B$.

Two related elementary facts are used to apply this lemma.
See [P.M32617 131–144](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L131-L144) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L137-L150).
The lemma w817848 says that an element of an intermediate field is algebraic over that intermediate field, since it is the image of an element of the coefficient field itself.
For w018858, let $E=F(S)$ inside $L$ and let $x:P\to E$ be a family whose image in $L$ contains $S$.
The claim is $F(x(P))=E$, expressed as top in the intermediate-field lattice inside $E$.
Take an element of $E$ and represent it as an element of the original generated field $F(S)$.
Induct over its construction in this intermediate field.
If it belongs to $S$, the image-containment hypothesis gives an index of $x$ representing it.
The corresponding element of $E$ is therefore one of the generators of $F(x(P))$.
For a coefficient in $F$ the membership holds because it is a coefficient-field element.
For a sum, inverse or product, apply the induction hypotheses and the corresponding closure in $F(x(P))$.
This proves top membership for all elements of $E$.
In particular a family with the correct image can be treated as a family valued in its generated intermediate field, not just in the ambient field $L$.

If $P$ is finite and $E=F(\rho(P))$, corestrict $\rho$ to $E$.
See [P.M32617 146–151](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L146-L151) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L152-L157).
The lemma w018858 shows that its range generates top inside $E$.
That range is finite, proving finite generation of $E/F$ by w349861.
The other auxiliary assertion w547571 is that $L$ is algebraic over $F(S)$ when $F(S)=L$.
It follows from w817848 applied to every element of $L$, viewed as belonging to the top field.
Both assertions are about field generation, not finite-dimensionality over $F$.

### Changing the coefficient field in a ratio field

The theorem w673750 compares two extensions inside a common field $`K`$.
Let $F/k$ and $W/k$ be fields with the compatible scalar towers into $`K`$.
Suppose $s:\operatorname{Fin}(n)\to F$ is a transcendence basis of $F/k$.
Assume the image of $s$ in $`K`$ is algebraically independent over $W$.
Assume also that $`K`$ is generated as a field by $F$ and the image of $W$.
The target identity is

$$
\operatorname{trdeg}_F K=\operatorname{trdeg}_k W.
$$

See [P.M32617 153–160](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L153-L160) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L159-L166).
Put $E=W(s)$ inside $`K`$, where the displayed $s$ is mapped into $`K`$.
Every image of $k$ lies in $E$, by the equality of the two scalar-tower maps from $k$ to $`K`$.
Every image of an entry of $s$ also lies in $E$ as a generator.
Hence both groups of elements are algebraic over $E$.
The original transcendence basis says every element of $F$ is algebraic over $k(s)$.
Use w249451 on the map $F\to K$, with coefficient field $E$ on the target, to deduce that the image of every element of $F$ is algebraic over $E$.

Every image of $W$ belongs to $E$ by its construction.
See [P.M32617 161–167](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L161-L167) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L167-L173).
The field-generation assumption says that $`K`$ is generated over $F$ by these images of $W$.
Use w547571 and then w249451 with the identity map on $`K`$.
The images of $F$ and of the generators from $W$ are algebraic over $E$ by the preceding two facts.
Therefore $`K`$ is algebraic over $E=W(s)$.
Together with the assumed independence over $W$, this proves that the image of $s$ is a transcendence basis of $K/W$.
It follows that both $\operatorname{trdeg}_k F$ and $\operatorname{trdeg}_W K$ equal $`n`$.
Apply the tower identity for transcendence degree twice:

$$
n+\operatorname{trdeg}_F K
=\operatorname{trdeg}_k K
=\operatorname{trdeg}_k W+n.
$$

Since $`n`$ is a natural number, cardinal addition by $`n`$ cancels after commuting the left sum.
The result is the claimed identity.
There is no assumption here that the other transcendence degrees are finite; the term canceled is the finite basis cardinality $`n`$.

In v456095 the fields are $k\subseteq F\subseteq L$ with their scalar tower.
See [P.M32617 169–179](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L169-L179) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L175-L185).
For a set $S\subseteq L$, put $W=k(S)$ and $E=F(S)$.
Suppose a finite transcendence basis $s$ of $F/k$ is independent over $W$ after mapping into $L$.
The claim is the existence of a $k$-algebra embedding $j:W\to E$ such that

$$
F(j(W))=E,\qquad \operatorname{trdeg}_F E=\operatorname{trdeg}_k W.
$$

First note that $W\subseteq E$ since $E$ contains both the images of $k$ and the set $S$.
Corestrict the inclusion $W\to L$ to $E$ to obtain $`j`$.
Each element of $S$ is the image of the corresponding element of $W$ under $`j`$ and the inclusion of $E$ into $L$.
Apply w018858 to deduce field generation by the range of $`j`$.
Endow $E$ with its $W$-algebra structure through this map and use the compatible $k$-scalar tower.
Any polynomial relation over $W$ in $E$ would give the same relation in $L$ under the compatible $W$-algebra map. Thus independence over $W$ in $L$ implies independence over $W$ in $E$.
Apply w673750 to $E$, with coefficient fields $F$ and $W$ and the just-proved generation equality.
This gives the degree identity.
The source retains both conclusions for the same map $`j`$, which is what is required by the subsequent base-change descent theorem w969590.

### Splitting a finite transcendence basis

The lemma v036057 starts with a finite transcendence basis $`(t_i)_{i\in I}`$ of $`K/k`$ and any subset $`A\subseteq I`$.
See [P.M32617 181–189](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L181-L189) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L187-L195).
Let $`E=k(t_i:i\in A)`$.
The finite subtype $`A`$ is equivalent to $`\operatorname{Fin}(n)`$ for some natural $`n`$.
Using the equivalence $`e:\operatorname{Fin}(n)\simeq A`$, corestrict the tuple of selected coordinates to a tuple $`s:\operatorname{Fin}(n)\to E`$.
Its image in $`K`$ at index $`j`$ is exactly $`t_{e(j)}`$.
The image covers the given generators of $E$ by surjectivity of $e$.
Hence w018858 proves that $s$ generates $E$ as a field over $k$.
The original tuple is algebraically independent.
Restrict it to the indices of $`A`$ and reindex by $e$, preserving independence by injectivity.
Reflect independence along the inclusion of $E$ into $`K`$.
It follows that $s$ is independent over $k$ in $E$.
The complement tuple $(t_i)_{i\notin A}$ is independent over $E$ by the algebraic-independence theorem for disjoint subsets of an independent family.
Here $E$ is exactly the field generated by the other subset, not its relative algebraic closure.

For the first transcendence basis conclusion, field generation gives algebraicity of $E$ over $k(s)$ by w547571, and the independence just proved yields the basis assertion.
See [P.M32617 190–195](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L190-L195) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L196-L201).
For the second conclusion let $E'=E(t_i:i\notin A)$ inside $`K`$.
Every image of the original coefficient field $k$ belongs to $E'$.
Every original coordinate $t_i$ belongs to $E'$ as well.
If $i\in A$, it is an element of $E$ and so lies in the coefficient field of $E'$.
If $i\notin A$, it is one of the displayed generators.
The original basis hypothesis makes every element of $`K`$ algebraic over the field generated by the full tuple.
Use w249451 with the identity map into $`K`$ and target coefficient field $E'$.
It proves $`K`$ algebraic over $E'$.
Together with independence of the complement over $E$, this is the second basis assertion.
The conclusion includes the exact coordinate equality, field-generation property and both transcendence bases.
It applies also when $`A`$ or its complement is empty.
These data will be used to choose the ground field of the reduction without losing the remaining transcendental coordinates.

### Combining the local inequalities with the extra blocks

We now return to the valuation estimate w113447 of P.M27906.
See [P.M27906 29–33](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L29-L33) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L35-L39).
Let $O$ be a valuation ring of $L$ over $F$, and let $D$ be the indicated finite family of $F$-derivations.
Write $\mathcal A_O(m,\gamma)$ for the $F$-submodule w404386 of elements of $L$ satisfying the local bound w588642 at degree $m$ and weight $\gamma$.
For a finite index type $\Lambda$, put $J=\Lambda\sqcup\operatorname{Fin}(cC+c)$.
For each $l\in J$, let $\alpha_l:B\to L$ be an $F$-algebra homomorphism.
Let $\rho:P\to B$, $x:Q\to L$, and $w_0:T\to B$, with $Q,T$ finite.
Write $w_l(a)=\alpha_l(w_0(a))$.
The hypotheses on a denominator $f$ are

$$
f,\ fw_0(a)\in V^C,\qquad
V=\operatorname{span}_F(\operatorname{range}\rho).
$$

The hypotheses on $G$ are local bounds at degree $m$ and weight $h^c$ for $G$, all $Gx_q$, and every $G\prod_l\alpha_l(\rho(\pi(l)))$.
Here $\pi:J\to P$ ranges over independent choices of generator.
The remaining condition is $h\le ht(w_l,O)$ for every $l\in J$.
The claim is the local bound of degree $Cm+m$ for

$$
G^C\left(\prod_{l\in J}\alpha_l(f)\right)G
$$

with weight

$$
\left(ht(x,O)\prod_{l\in\Lambda}ht(w_{\operatorname{inl}(l)},O)\right)^{-1}.
$$

In particular the extra $cC+c$ blocks disappear from the weight in the conclusion.
Their role is to absorb the powers of $h$ produced by multiplying the initial bounds.

The height of a tuple $x$ at $O$ is the maximum of one and the supremum of its coordinate values.
See [P.M32657 20–20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L20) and [the reading edition](../../Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L26).
The height-attainment lemma w549013 used by the source supplies a nonzero $u$ which is either one or one of the entries of $x$, and whose value is exactly $ht(x,O)$.
Apply the same result to every tuple $w_l$, obtaining nonzero $v_l$ with value $ht(w_l,O)$.
The case of an empty tuple is allowed because one is included in the maximum.
For $G u$ the initial local bound follows from the bound on $G$ when $u=1$, and from the corresponding bound on $Gx_q$ otherwise.
See [P.M27906 34–39](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L34-L39) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L40-L45).
Thus $Gu$ belongs to $\mathcal A_O(m,h^c)$.
For each $l$ choose $f'_l$ with

$$
f'_l\in V^C,\qquad \alpha_l(f'_l)=\alpha_l(f)v_l.
$$

See [P.M27906 40–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L40-L44) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L46-L50).
If $v_l=1$, take $f'_l=f$.
This uses the denominator membership $f\in V^C$.
If $v_l=w_l(a)$ for an index $a\in T$, take $f'_l=fw_0(a)$.
This uses the other denominator membership.
The equality for its image follows by multiplicativity of $\alpha_l$ and the definition of $w_l$.
Thus both branches give the same identity with the attained height element.
There is no division by a coordinate in constructing $f'_l$.

Apply w683382 with $U=\mathcal A_O(m,h^c)$.
See [P.M27906 45–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L45) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L51).
The generator-product hypothesis of w683382 is exactly the local bound for every choice $\pi$ in the input to w113447.
It gives membership of $G^C\prod_l\alpha_l(f'_l)$ in $U^C$.
The published submodule power bound w601208 then gives its local degree and weight:

$$
G^C\prod_l\alpha_l(f'_l)
\in\mathcal A_O(Cm,(h^c)^C).
$$

For the scaling rule and the definition of this submodule, see [P.M19154 69–87](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19154.lean#L69-L87) and [the reading edition](../../Edition/P/AdditionalResults/H/HeightBoundsAndBoundedSubmodules.lean#L75-L93).
Multiplying this membership with the bound on $Gu$ adds the degrees and multiplies the weights.
The result has degree $Cm+m$ and weight $h^{cC+c}$.
The element itself is

$$
G^C\left(\prod_l\alpha_l(f'_l)\right)(Gu).
$$

The source next multiplies by the inverse of $u\prod_l v_l$.
This scalar is defined with nonzero denominator because all chosen height-attaining elements are nonzero.

Let

$$
a=ht(x,O),\qquad
p=\prod_{l\in\Lambda}ht(w_{\operatorname{inl}(l)},O),\qquad
q=\prod_{l\in\operatorname{Fin}(cC+c)}ht(w_{\operatorname{inr}(l)},O).
$$

The value of the inverse scalar is $(apq)^{-1}$ by the attainment identities and the finite product decomposition over the sum index type.
See [P.M27906 46–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L46-L50) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L52-L56).
Since $h\le ht(w_{\operatorname{inr}(l)},O)$ at each extra index, multiplying these inequalities gives $h^{cC+c}\le q$.
All height values are at least one, so $q\ne0$.
The helper v759039 of P.M32617 says that if $H\le q$ and $q\ne0$, then

$$
(a(pq))^{-1}H\le(ap)^{-1}.
$$

See [P.M32617 209–210](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L209-L210) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L215-L216).
Multiply the given inequality by the common inverse and cancel the nonzero $q$.
Apply this comparison with $H=h^{cC+c}$.
This is the inequality needed to scale the local bound by an element of $L$. Multiplication by that scalar changes the weight.
The resulting weight is $(ap)^{-1}$, with no contribution from the extra indices.

To identify the element of this last local bound, substitute $\alpha_l(f'_l)=\alpha_l(f)v_l$ into the product.
The field identity w661896 cancels the attained height elements:

```math
(u\prod_l v_l)^{-1}
\left(X\prod_l(a_l v_l)\,(G u)\right)
=X\left(\prod_l a_l\right)G.
```

See [P.M32617 220–224](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L220-L224) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L226-L230).
The proof distributes the product of the pairs $a_lv_l$, uses nonvanishing of $\prod_l v_l$ and of $u$, and cancels.
It does not require $G$, $X$ or $a_l$ to be nonzero for this identity.
With $X=G^C$ and $a_l=\alpha_l(f)$ it gives the desired element of w113447.
See [P.M27906 51–51](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L51) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L57).
This finishes the local inequality with the main degree $Cm+m$.
The size $cC+c$ of the extra index type is determined by the exponent $cC+c$ in the weight calculation; it is not an arbitrary number of auxiliary copies.

### Choosing the number of blocks before the valuation is given

For the next theorem v044035 of P.M27906, let $F\subseteq\Omega\subseteq R$ be the given scalar tower, with $\operatorname{char}F=0$.
Both $\Omega/F$ and $R/\Omega$ are finitely generated fields, and $\Omega$ is relatively algebraically closed in $R$.
The tuple $\psi:\operatorname{Fin}(r)\to R$ satisfies the ratio-generating basis hypothesis.
In particular $r>0$.
The inputs also include $m>0$, a natural number $c$, a finite coefficient tuple $b$ in $\Omega$, and a number of small blocks $s\ge4$.
Let $`j`$ be an independent compositum in a field $B$ on $\operatorname{Fin}(s)\times\operatorname{Fin}(r)$.
The crucial extra hypothesis in this theorem is that $B$ is algebraic over the determinant-ratio field $\Phi(F,\psi,j)$.
See [P.M27906 88–99](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L88-L99) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L94-L105).
The assertion is that there exist numbers $M>0$ and $M'$ such that the following works for every independent family on

$$
((\operatorname{Fin}(M)\sqcup\operatorname{Fin}(M'))\times\operatorname{Fin}(s))\times\operatorname{Fin}(r).
$$

For a dual derivation frame over $F$ of the ambient field $L$, and a nonzero $g\in\Omega$, assume that all the permutation products multiplied by $g$ have the global regularity bound of degree $m$ and weight $ht(b,O)^c$.
Then $\Phi(F,\psi,\iota)$ is of general type over $F$ and $L$ is algebraic over this ratio field.
The two numerical choices $M,M'$ precede the ambient field, its derivation frame and the element $g$.
The assertion of algebraicity over the smaller field $\Phi(F,\psi,j)$ is a hypothesis here; a later argument establishes it by enlarging $F$.

First, $B/\Omega$ is finitely generated by w896348, and so $B/F$ is finitely generated by the tower property.
See [P.M27906 100–105](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L100-L105) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L106-L111).
It remains finitely generated over the intermediate field $K=\Phi(F,\psi,j)$.
The assumed algebraicity over $`K`$ then makes $B/K$ finite-dimensional.
The characteristic-zero hypothesis passes from $F$ to $`K`$.
Apply w228561 to $B/K$ and the images of the coefficient tuple $b$ in $B$.
Obtain a primitive element $\theta$, a monic polynomial $\chi$, and the finite set $T\subseteq K$ controlling both the images of $b$ and the derivative of the mapped polynomial.
These are independent of the eventual choice of a large compositum $L$.

The field $`K`$ is generated over $F$ by the permutation ratios

$$
\rho(\pi)=\frac{B(j\circ\pi)}{B(j)},
$$

where $B(j)$ here denotes the product of minors w059037, not the ambient field denoted by $B$.
See [P.M27906 106–109](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L106-L109) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L112-L115).
The nonvanishing part of w224932 gives $B(j)\ne0$.
In particular $\rho(1)=1$.
The finite tuple consisting of the images of $T$ in the field $B$ lies in the field generated by $\rho$.
Apply den to this tuple.
It gives a common degree $`C`$ and $f\ne0$ in the $`C`$th power of the span of $\rho$, with every product of $f$ and an image of $T$ in the same power.
The proof chooses

$$
M=Cm+m,\qquad M'=cC+c.
$$

Positivity of $M$ follows from $m>0$, without a positivity requirement on the exponent $`C`$.
The two choices are now fixed.

In the target independent compositum let $J=\operatorname{Fin}(M)\sqcup\operatorname{Fin}(M')$ be the outer slice index type.
See [P.M27906 110–115](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L110-L115) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L116-L121).
For every $l\in J$, the compatible slice embedding theorem v357690 gives maps

$$
\alpha_l:B\longrightarrow L,\qquad
\beta_l:\Phi(F,\psi,j)\longrightarrow\Phi(F,\psi,\iota).
$$

The first is an $F$-algebra map, agrees with the maps on $\Omega$, and intertwines the original embeddings in $`j`$ with the selected slice of $\iota$.
The second is a ring map on the ratio field, and its image in $L$ agrees with the restriction of $\alpha_l$.
These compatibility conditions allow w228561 to be applied with the same original data $\theta,\chi,T$.
For each $l$ the image of every element of $B$ belongs to the field generated by $\alpha_l(\theta)$ over $\Phi(F,\psi,\iota)$.
In particular this holds for every image of an element of $R$ in slice $l$, using compatibility with $`j`$.
The slice-generation lemma gen of P.M27906 shows that any intermediate field over the large ratio field containing that whole slice is top.
Its hypothesis of at least four small blocks is supplied by $s\ge4$.
Consequently

$$
L=\Phi(F,\psi,\iota)(\alpha_l(\theta))
$$

for every $l$.
The polynomial obtained by mapping $\chi$ along $\beta_l$ is monic and has $\alpha_l(\theta)$ as a root by w228561.

The lemma w551484 supplies algebraicity of the full field over the ratio field.
See [P.M27906 88–91](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L88-L91) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L94-L97).
In general, if $L=K'(\vartheta)$ and a monic polynomial over $K'$ vanishes at $\vartheta$, then $\vartheta$ is algebraic over $K'$ because the monic polynomial is nonzero.
The field-generation property makes every element of $L$ algebraic over the field generated by $\vartheta$.
Apply w249451 with the identity map, using algebraicity of the coefficient-field elements and of $\vartheta$, to conclude algebraicity over $K'$.
In the present proof select the first main slice, which exists since $M>0$.
This gives algebraicity of $L/\Phi(F,\psi,\iota)$.
No bound on the degree of that extension is asserted by this use of w551484.

### Applying the general-type criterion in the large ratio field

Put $K'=\Phi(F,\psi,\iota)$.
See [P.M27906 116–124](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L116-L124) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L122-L130).
Corestrict the full family of permutation ratios to $K'$, writing $x(\pi)$ for the resulting element of the intermediate field.
Each quotient belongs to $K'$ by the definition of the ratio field.
The family $x$ generates $K'$ over $F$ by w018858.
Thus $K'$ is algebraic over the intermediate field generated by that tuple, as required by the general-type criterion w164138.
Define $G=gB(\iota)$ and

$$
H=G^C\left(\prod_{l\in J}\alpha_l(f)\right)G.
$$

The scalar $g$ is nonzero by hypothesis, and the product of minors $B(\iota)$ is nonzero by w224932.
Their product $G$ is therefore nonzero.
Each image $\alpha_l(f)$ is nonzero because $f\ne0$ and the map of fields is injective.
It follows that $H\ne0$.
This is the common nonzero section required by the criterion, not an element chosen separately for each valuation.

The coefficient tuple for each main slice in the criterion is the family $\beta_l(a)$ indexed by $a\in T$.
The transported primitive element is $\alpha_l(\theta)$.
The corresponding polynomial is $\chi$ mapped along $\beta_l$.
The generation condition for the primitive element has already been shown for every slice.
For a valuation ring over $F$ containing all the images of $\beta_l(T)$, the conclusion of w228561 gives coefficient integrality and unit derivative value.
Together with monicity and the root equation, these are exactly the four clauses of w862183.
Hence the primitive-element hypothesis of w164138 holds for each main slice.
There are $M$ such slices, matching the degree $M$ in the target global bound.

It remains to check the global weighted bound on $H$.
See [P.M32657 73–76](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L73-L76) and [the reading edition](../../Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L79-L82).
The criterion uses the local bounds at every relative discrete valuation ring $O$ over $F$, with weight

$$
\left(ht(x,O)\prod_{l\in\operatorname{Fin}(M)}ht(\beta_{\operatorname{inl}(l)}(T),O)\right)^{-1},
$$

where the tuples are mapped into $L$.
Fix one such $O$.
Use the nonvanishing of $B(\iota)$ to rewrite the assumed bound for the permuted product as the bound for

```math
G\,\frac{B(\iota\circ\pi)}{B(\iota)}
```

at degree $m$ and weight $ht(b,O)^c$.
See [P.M27906 125–130](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L125-L130) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L131-L136).
At the identity permutation the input is the bound for $G$ itself.
These are the bounds on $G$ and all $G x_q$ needed by w113447.
For every choice of permutations in the individual slices, the block product identity w938532 identifies the product of the images of the small permutation ratios with a single full permutation ratio.
Consequently the same input supplies the generator-product bound in w113447 for all independent choices in the slices.

For the tuple $w_l$ in that lemma take the images in $L$ of $\beta_l(T)$.
See [P.M27906 131–133](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L131-L133) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L137-L139).
The map compatibility identifies this tuple with the images of the original $T$ under $\alpha_l$.
The denominator conditions for $f$ were chosen using the original tuple of $T$ in $B$.
The last input to w113447 is

$$
ht(b,O)\le ht(w_l,O)
$$

for every slice $l$.
Indeed $ht(w_l,O)\ge1$ and it bounds every coordinate of $w_l$.
Apply the root-bound part of w228561 with this value as $\gamma$.
It bounds the image under $\alpha_l$ of each original entry of $b$ by $ht(w_l,O)$.
Compatibility of $\alpha_l$ on $\Omega$ identifies those images with the original tuple $b$ mapped into $L$.
Since the maximum defining $ht(b,O)$ also includes one, the required height inequality follows.
Thus every hypothesis of the local bound w113447 is verified.
Its output has degree $Cm+m=M$, and the desired reciprocal product weight.
This is valid at every relative DVR over $F$, giving the global predicate.
Apply w164138 with the tuple $x$, the $M$ main tuples from $T$, the primitive-element data and $H$.
It gives general type of $K'$ over $F$.
Together with the earlier algebraicity this finishes v044035.
The extra slices were used in the local estimate but are not counted in the degree or in the product of heights in the final criterion.

### Choosing a maximal universally independent subset of the ground coordinates

The final theorem w926698 proves w793860, the reduction whose output is w873850.
See [P.M69038 87–91](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69038.lean#L87-L91) and [the reading edition](../../Edition/P/AdditionalResults/W/WronskianCertificatesAndFiberPowerCriteria.lean#L93-L97).
Here the ground field is the source's $w687479$ (the algebraic numbers), which we denote by $k$ in this passage.
There is a finite transcendence basis $t:\tau\to\Omega$ over $k$ and the specified dual frame for a finite transcendence basis $y:\kappa\to R$ over $\Omega$.
The original assumptions include finite generation of $\Omega/k$, relative algebraic closedness of $\Omega$ in $R$, and general type of $R/\Omega$.
The published input hB (w459012) supplies a positive $m$, a natural $c$, a finite coefficient tuple $b$ in $\Omega$, and a ratio-generating basis $\psi$ of length $r>0$.
It also supplies the simultaneous weighted determinant-product bounds for each finite block index type, with a nonzero common factor in $\Omega$.
See [P.M27906 135–139](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L135-L139) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L141-L145).
The argument is to choose a coefficient field $F$ inside $\Omega$ over which the ratio-field criterion can be applied, and then return to $k$.

Define a property of subsets $A\subseteq\tau$ as follows: for every finite block type $\Lambda$, every ambient field and every independent family $\iota$ on $\Lambda\times\operatorname{Fin}(r)$, the images of $t_i$ for $i\in A$ are algebraically independent over $\Phi(k,\psi,\iota)$.
See [P.M27906 140–142](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L140-L142) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L146-L148).
This property quantifies over every family and block type, not one chosen independent compositum.
The empty set has the property by independence of the empty tuple.
Because $\tau$ is finite, choose an inclusion-maximal subset $`A`$ with this property.
Apply v036057 to the original transcendence basis $t$ and $`A`$.
It gives $F=k(t_i:i\in A)$ inside $\Omega$, a finite tuple $s:\operatorname{Fin}(n)\to F$ corresponding to $`A`$, a field-generation equality for $s$, and a transcendence basis of $\Omega/F$ given by the complementary coordinates of $t$.
The tuple $s$ is a transcendence basis of $F/k$.
In particular this choice of $F$ is purely transcendental over $k$, as required at the later descent step.

For every ambient field $L$ over $\Omega$ and every $i\in A$, the image of $t_i$ in $L$ lies in the range of the coefficient map $F\to L$.
See [P.M27906 143–148](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L143-L148) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L149-L154).
To exhibit a preimage, use the entry of the tuple $s$ corresponding to $i$ by the inverse of the index equivalence from v036057.
Its image in $\Omega$ equals $t_i$ by the coordinate compatibility.
Composing with the map to $L$ proves the required range membership.
Consequently that image is algebraic over every intermediate field over $F$ in $L$, since it already belongs to the base field.
This is used for the selected coordinates when showing algebraicity over an enlarged ratio field.

For each index $i\in\tau$ the source next proves that there is an integer $s_0(i)$ such that for all $s\ge s_0(i)$ and every independent family on $\operatorname{Fin}(s)\times\operatorname{Fin}(r)$, the image of $t_i$ is algebraic over $\Phi(F,\psi,\iota)$.
See [P.M27906 149–153](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L149-L153) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L155-L159).
For $i\in A$ take $s_0(i)=0$, using the coefficient-field membership just proved.
For $i\notin A$, suppose that no such threshold exists.
By maximality of $`A`$ it suffices to prove the universal independence property for $`A\cup\{i\}`$, which would contradict $i\notin A$.
Fix an arbitrary finite block type $\Lambda$ and an independent family $\iota$ in $L$ on $\Lambda\times\operatorname{Fin}(r)$.
Suppose independence fails for the enlarged subset in this family.
Independence already holds on $`A`$ by its defining property.
The independence criterion for adjoining one coordinate therefore implies

$$
t_i\text{ is algebraic over }\Phi(k,\psi,\iota)(t_j:j\in A)
$$

inside $L$, with the coordinate maps into $L$ understood.
This uses failure of independence for one specific family to derive a threshold valid for every larger family.

Let $s\ge|\Lambda|$ and choose any independent family $\iota'$ in $L'$ on $\operatorname{Fin}(s)\times\operatorname{Fin}(r)$.
See [P.M27906 154–160](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L154-L160) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L160-L166).
The cardinal inequality $|\Lambda|r\le sr$ supplies an injection of the smaller row index set into the larger one.
The extension part of w896348 gives an $\Omega$-algebra embedding $\alpha:L\to L'$ mapping the selected copies to their indicated copies in the new family.
The subfamily ratio result w224932 gives inclusion of the smaller selected ratio field into the full ratio field of $\iota'$.
To apply this at ground field $F$, first enlarge the coefficient field of the original ratio field from $k$ to $F$ by w983049.
Use the restriction of $\alpha$ to scalars $F$ and the map-on-ratio-field property w533356.
It follows that the image under $\alpha$ of every member of $\Phi(k,\psi,\iota)$ belongs to $\Phi(F,\psi,\iota')$.
See [P.M27906 161–166](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L161-L166) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L167-L172).
The image under $\alpha$ of each $t_j$ with $j\in A$ also belongs to that target ratio field: it is the same coefficient in the new ambient field, since $\alpha$ is an $\Omega$-algebra map, and it lies in the image of $F$.
In particular both types of coefficient images are algebraic over the new ratio field.
Apply w249451 to the algebraicity relation for $t_i$ from the smaller family.
It shows that $\alpha(t_i)$ is algebraic over $\Phi(F,\psi,\iota')$.
Compatibility on $\Omega$ identifies this image with $t_i$ mapped into $L'$.
Since $s\ge|\Lambda|$ and the larger family were arbitrary, the number $|\Lambda|$ is a threshold of the required kind.
This contradicts the supposed nonexistence of a threshold for $i$.
Hence independence cannot fail in the fixed smaller family.
As this family was arbitrary, the enlarged subset would have the universal independence property.
Maximality rules that out.
Therefore the required threshold exists for every $i$.

### Preparing an initial algebraic extension of the ratio field

Choose the thresholds $s_0(i)$ for the finite coordinate set $\tau$.
See [P.M27906 167–177](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L167-L177) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L173-L183).
The published eventual-algebraicity input hU (w781405) gives a threshold $s_1$ for algebraicity over the field generated by $\Omega$ and the determinant-ratio field.
It applies with coefficient ground field $F$ and uses general type of $R/\Omega$.
The choice in the source is

$$
N=4+s_1+\sup_{i\in\tau}s_0(i).
$$

This is at least four, at least $s_1$, and at least each of the finitely many coordinate thresholds.
By existence in w896348, choose an independent compositum $B$ with family $`j`$ on $\operatorname{Fin}(N)\times\operatorname{Fin}(r)$.
Let $K_0=\Phi(F,\psi,j)$.
All images of $t_i$ in $B$ are algebraic over $K_0$ by the chosen coordinate thresholds.
All images of the original ground coefficients $k$ already belong to $K_0$, since $k\subseteq F$.
Because $t$ is a transcendence basis of $\Omega/k$, every element of $\Omega$ is algebraic over $k(t)$.
The algebraicity-transfer lemma w249451 along the coefficient map $\Omega\to B$ shows that all images of $\Omega$ are algebraic over $K_0$.
The threshold $s_1$ gives that $B$ is algebraic over the intermediate field generated by $K_0$ over $\Omega$.
Every element of $K_0$ is of course algebraic over $K_0$.
Apply w249451 again, now with the identity map of $B$ and these two groups of coefficients and generators.
It proves $B$ algebraic over $K_0$ itself.
The argument is needed because the input w781405 only asserted algebraicity after adjoining $\Omega$.
This supplies the missing algebraicity hypothesis for v044035.

Apply v044035 with $s=N$, with the just-proved algebraicity of $B/K_0$, and with $b,m,c,\psi$ from hB.
See [P.M27906 178–181](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L178-L181) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L184-L187).
Its finite-generation hypothesis for $\Omega/F$ follows from finite generation over $k$ by enlargement of the coefficient field.
It chooses $M>0$ and $M'$ and supplies the reduction for every independent compositum on the full index type

$$
I=((\operatorname{Fin}(M)\sqcup\operatorname{Fin}(M'))\times\operatorname{Fin}(N))\times\operatorname{Fin}(r).
$$

Use hB at the corresponding block type to obtain a nonzero $g\in\Omega$ and its uniform weighted product bounds.
The integer demanded by w873850 is $|I|$.
It is positive because the main index type has an element, $N\ge4$, and $r>0$.
For an arbitrary independent compositum indexed by $\operatorname{Fin}(|I|)$, transport the family to $I$ by a finite equivalence.
The reindexing lemma w407911 preserves its generation and degree conditions.
The subsequent argument works with this reindexed family and therefore proves the universal assertion on the required finite index type.

### Restricting the dual frame to the complementary coordinates

By w896348 the ambient field $L$ of the reindexed independent compositum is finitely generated over $\Omega$.
See [P.M27906 182–184](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L182-L184) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L188-L190).
Consequently it is finitely generated over $k$ and over $F$.
The image of the full basis $y$ in each copy, concatenated over the independent family, is a transcendence basis of $L/\Omega$ by the combined-basis result of w896348.
The tuple consisting of the complementary $t_i$ with $i\notin A$, followed by these copied $y$ coordinates, is then a transcendence basis of $L/F$ by the tower-basis lemma w398686.
The original dual-frame input hF (w846000) supplies a dual derivation frame $D'$ over $F$ for this tuple.
The reduction v044035 is to be used with $D'$.
Its hypothesis concerns the determinant-product bounds in this frame, whereas hB gave the bounds in a frame over $k$.

Fix a permutation $\pi$ of $I$ and a relative DVR $O$ over $F$.
See [P.M27906 185–192](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L185-L192) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L191-L198).
The permuted independent family $\iota\circ\pi$ still satisfies v499093 by w407911.
The tuple of all $t_i$, followed by the copies of $y$ in this permuted order, is a transcendence basis of $L/k$.
Use hF again to obtain a dual frame $D_1$ over $k$ for that tuple.
There is an injection $\varepsilon$ from the index type of the $F$-basis into the index type of this $k$-basis.
On the ground-coordinate indices it is the inclusion of the complement of $`A`$ into $\tau$.
On the copy-coordinate indices it is $(q,a)\mapsto(\pi^{-1}(q),a)$.
The latter choice is the inverse permutation, not the forward permutation, because the larger tuple is evaluated with the permuted family.
Precomposing the larger tuple with this injection gives exactly the $F$-basis.
On a ground coordinate this is immediate by inclusion.
On a copied coordinate it uses $\pi(\pi^{-1}(q))=q$.

For the frame restriction theorem one must also verify that every coordinate of the larger tuple not in the image of $\varepsilon$ belongs to the range of $F\to L$.
See [P.M27906 193–197](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L193-L197) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L199-L203).
For a ground coordinate outside the image, its index must belong to $`A`$.
Its membership in the coefficient field was proved in w563421.
For a copy-coordinate index $(q,a)$, the smaller index $(\pi(q),a)$ maps to it under $\varepsilon$.
Thus no such index can lie outside the image.
These two checks verify the hypotheses of the derivative restriction input hR (w243048).
The valuation ring $O$ over $F$ is also over $k$ because the coefficient field maps factor through $F$.
Apply the assumed weighted bound from hB at the larger frame $D_1$.
The frame restriction result transports it to the local bound at $D'$ and $O$ required by v044035.
The permutation and the valuation ring were arbitrary.
Thus the global bounds hold for the whole family of permutation products in the smaller frame.
Apply the reduction obtained from v044035 to deduce that

$$
\Phi(F,\psi,\iota)\text{ is of general type over }F,\qquad
L/\Phi(F,\psi,\iota)\text{ is algebraic}.
$$

These are the outputs g1 and g2 in the source.
The argument did not require the copied coordinates of $y$ to belong to the coefficient field.

### Descent from the enlarged ground field to the original one

Let $W=\Phi(k,\psi,\iota)$ and $E=\Phi(F,\psi,\iota)$ in the same ambient field $L$.
See [P.M27906 198–201](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L198-L201) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L204-L207).
The maximal subset $`A`$ was chosen with the universal independence property over $W$.
In particular the images of $t_i$ for $i\in A$ are independent over $W$ for the present independent family.
The tuple $s:\operatorname{Fin}(n)\to F$ from the splitting lemma is precisely this subset reindexed.
Use the index equivalence and the exact coordinate equality from that lemma to deduce that the image of $s$ in $L$ is independent over $W$.
The finite tuple $s$ is a transcendence basis of $F/k$ and generates $F$ as a field.
Apply v456095 of P.M32617 with the same set of permutation ratios defining $W$ and $E$.
It gives a $k$-embedding $\varphi:W\to E$ such that $E=F(\varphi(W))$ and

$$
\operatorname{trdeg}_F E=\operatorname{trdeg}_k W.
$$

These are the base-change conditions v810589 in the original source.
The ratio field $W/k$ is finitely generated because the set of permutations of the finite index type $I$ is finite.
This follows from w349861.

Now use hN (w969590), the general-type descent theorem for a purely transcendental coefficient extension.
See [P.M27906 202–202](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L202) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L208).
Its coefficient tuple is $s$.
It is algebraically independent over $k$, and its field of generation is all of $F$.
The remaining inputs are the finite generation of $W/k$, the two base-change properties of $\varphi$ and general type of $E/F$ just obtained.
Consequently $W$ is of general type over $k$.
This is the first part of the field witness demanded by w873850.
It is not a descent from an arbitrary enlargement of the coefficient field; the construction of $F$ and the preserved independence of $s$ are essential to applying hN.

The last part is algebraicity of $L$ over the field generated by $W$ and $\Omega$, not necessarily over $W$ itself.
See [P.M27906 203–206](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L203-L206) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L209-L212).
Put $K_1=\Omega(W)$ inside $L$.
Every image of $F$ in $L$ belongs to $K_1$ because $F$ is an intermediate field of $\Omega/k$.
Every full permutation ratio belongs to $W$ by definition, hence also belongs to $K_1$.
Both kinds of elements are therefore algebraic over $K_1$.
The field $E$ is generated over $F$ by the same ratios.
The previously established algebraicity of $L/E$ can now be transported by w249451 using the identity map of $L$ and target coefficient field $K_1$.
It gives algebraicity of every element of $L$ over $K_1$.
Together with general type of $W/k$, this proves exactly the pair of properties in w873850.
The positive integer $|I|$ was chosen before the arbitrary target family, so the proof gives the uniform statement required by w926698.
The original reduction calls the eventual-algebraicity and simultaneous product-bound inputs rather than assuming their conclusions for unrelated families.
No independent proof of those input theorems is substituted here.

## Compressing the degree of a residue witness by Frobenius extraction

The input w496632 of [P.M61470 97–99](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L97-L99) is used after residue-power lifting in the lower-dimensional scaled-basis argument.
Write $Q_0=\overline{\mathbb Q}$. The field $k$ is finitely generated over $Q_0$.
In the adapted reduction setup w309057, $O$ is a valuation ring of $L$ and $\phi:O\to S$ is a surjective local map compatible with the two maps from $k$.
The distinguished coordinate is $\pi=u_i$, a uniformizer of $O$.
Write $E$ for the frame over $k$ on $L$ and $v$ for the residue transcendence basis over $k$ indexed by $\tau$.
The weights satisfy $\mu(O)=0$ and $\mu(U)>0$ for $U\ne O$.
Let $z:\tau\to S$ be the new transcendence basis over $k$.
It need not coincide with the residue basis $v$.
Let $R_j$ be the set w258468.C.w398963 of residues of $\pi^j$ times elements of the weighted section space of degree $`j`$.
In the source, membership in $R_j$ includes the existence of an integral lift of this product, not integrality of the untwisted section.
Assume $m>0$, $g,c\ne0$, and

```math
c(g^Jp)\in R_{a+mJ}
\quad
\left(J\in\mathbb N,\quad
p\in\operatorname{span}_k(\{1\}\cup\operatorname{range}z)^J\right).
```

Assume also that both $R_w$ and $R_{w+1}$ contain a nonzero element.
The conclusion is a single $h\ne0$ satisfying

```math
hp\in R_{(|\tau|+3)m+1}
\qquad(p\in\{1\}\cup\operatorname{range}z).
```

Neither the original offset $a$ nor the auxiliary degree $`w`$ occurs in the concluding degree.
The proof uses a reduction in positive characteristic to find a simultaneous multiplier, and then verifies the original valuation bounds for lifts of its products.
The original field $S$ has characteristic zero because it contains $k$.
The degree compression is separate from the earlier proof that the power memberships hold.

### A monomial extraction calculation in positive characteristic

First consider the algebraic calculation w133764 in [P.M90188 21–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90188.lean#L21-L41).
The ambient field is denoted $R$ and the scalar field $F$. The calculation w133764 itself assumes the identities below without a characteristic hypothesis.
The tuple $Z$ is indexed by the sum of finite types $\iota$ and $\tau$.
The two submodules $B,V$ both contain $1$.
The coordinates $Z_{\mathrm{inl}(i)}$ lie in $B$, and $Z_{\mathrm{inr}(j)}$ lie in $V$.
Let $C:R\to R$ be additive, with

$$
C(x^p y)=xC(y),\qquad C(b)=1
$$

for all $x,y$ and a specified element $b$.
The hypothesis called gen is that every element of $R$ has an expansion

$$
\sum_{\alpha:\iota\sqcup\tau\to\operatorname{Fin}(p)}
d_\alpha^p Z^\alpha,
\qquad Z^\alpha=\prod_i Z_i^{\alpha_i}.
$$

These are the Frobenius-linear and monomial-generation properties; multiplicativity of $`C`$ is not assumed.
Take nonzero $q,\eta$ with $q\in Q,\eta\in H$, where $Q,G,H$ are the submodules in w133764.
The containment hypothesis is

$$
Q\bigl(B^{|\iota|(2s)}V^{(|\tau|+2)s}\bigr)\le G.
$$

Assume

$$
p=sj+(s+1),\qquad (|\tau|+2)(s+1)\le p.
$$

Let $N$ be a set containing all $C(x)$ with $x\in G^j H$.
We seek $h\ne0$ with $h\in N$ and $Z_{\mathrm{inr}(i)}h\in N$ for every $i$.

There exists $\alpha$ with

$$
h=C(q^j\eta Z^\alpha)\ne0.
$$

Indeed $q^j\eta\ne0$.
If all these values were zero, apply the expansion property to $b/(q^j\eta)$.
Multiplying the expansion by $q^j\eta$ expresses $b$ as a sum of $d_\alpha^p(q^j\eta Z^\alpha)$.
Additivity of $`C`$ and Frobenius-linearity turn the image of each summand into $d_\alpha C(q^j\eta Z^\alpha)$.
Every image would be zero, contradicting $C(b)=1$.
This finds one monomial, used for every coordinate in the rest of the proof.

For arbitrary $x\in V$, Frobenius-linearity gives

$$
xh=C(x^p q^j\eta Z^\alpha).
$$

We must put the argument of $`C`$ in $G^jH$.
The preliminary estimates w857491 and v454453, [P.M90188 14–20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90188.lean#L14-L20), do this with explicit powers.
If $1\in V$, then $V^a\le V^b$ for $a\le b$.
The same property holds for $B$.
Each coordinate with exponent in $\operatorname{Fin}(p)$ gives an element of the corresponding $p$-th power, by monotonicity of the powers.
Induction over the finite index set gives the product bound with exponent equal to its cardinality times $p$.
Split the monomial into its two index sets.
Its first part lies in $B^{|\iota|p}$.
Its second part lies in $V^{|\tau|p}$.
Multiplication by $x^p$ adds another $p$ to the exponent of $V$.
The exponent inequalities needed for the containment are

$$
|\iota|p\le |\iota|(2s)j,
\qquad
(|\tau|+1)p\le (|\tau|+2)sj.
$$

For the first, the lower bound on $p$ implies $sj\ge s+1$, so $p\le2sj$.
For the second, the same lower bound gives $sj\ge(|\tau|+1)(s+1)$.
Substitution of $p=sj+(s+1)$ gives the stated inequality.
These computations also cover an empty index set $\iota$ or $\tau$.
We can therefore put the monomial times $x^p$ in $B^{|\iota|(2s)j} V^{(|\tau|+2)sj}$.
Multiplying by $q^j$, and using the submodule containment raised to power $`j`$, puts the product in $G^j$.
The remaining factor $\eta$ lies in $H$.
Thus $xh\in N$ for every $x\in V$.
Taking $x=1$ and each $Z_{\mathrm{inr}(i)}$ gives exactly the required simultaneous memberships.
In particular there is no need to select a different nonzero image for each coordinate.

### Lifting a simultaneous system of residue memberships

The next ingredient is w749021 in [P.M55583 32–52](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55583.lean#L32-L52).
The extension $S/Q_0$ is finitely generated and regular.
The family $W$ of valuation rings satisfies v035323. Eventually the prime has value less than one in the base, fixed elements are integral, the rings are compatible with embeddings and finite linearly independent families stay independent on reduction. See [P.M25323 10–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M25323.lean#L10-L21)
and retain the integral change-of-basis condition.
For a prime parameter $p$, write $\overline{x}$ for the source's totalized reduction w740347.w196953.w398963 at $W(S,p)$.
An element outside the reduction ring is sent to zero by this convention.
Inside the ring it is the usual residue map.
Let $N$ be a finitely generated $Q_0$-submodule of $S$, and $T$ a finite set of elements of $S$.
Eventually in the source's prime filter, the following implication holds for every nonzero residue $b$:

```math
b\in\overline N,\quad
\overline y\,b\in\overline N\ (y\in T)
\ \Longrightarrow\ \exists h\in N,\ yh\in N\ (y\in T),\quad\overline h=b .
```

Here $\overline N$ denotes the set image of $N$ under totalized reduction.
The nonzero condition on $b$ is used to ensure integrality of its chosen lift.
The eventual condition is uniform in $b$.

Two elementary linear-algebra constructions are used.
For the finite set $T$ define

$$
N_T=N\cap\bigcap_{y\in T}(\operatorname{mul}_y)^{-1}(N).
$$

This is a submodule, and it is finitely generated because it is a subspace of the finite-dimensional space $N$.
Its membership is precisely the simultaneous membership condition on $h$.
This is v121055 in [P.M90188 42–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90188.lean#L42-L43).
Choose a linear map $P:S\to S$ with kernel $N$.
The construction in w314679, P.M90188 44–46, takes the quotient map $S\to S/N$ and a linear right inverse of that surjection.
The right inverse is injective.
Consequently their composition has kernel exactly $N$.

Proceed by induction on the finite set $T$.
For $T=\varnothing$, membership of $b$ in the image of $N$ already provides the desired $h$.
At an insertion step, denote the new element by $y$ and the old set by $T$.
The induction hypothesis gives $h\in N_T$ with $\overline h=b$.
Use the eventual linear-map reduction result v957874 twice:
first for the map $P\circ\operatorname{mul}_y$ on $N_T$,
and then for $P$ on the finite-dimensional submodule $yN+N$.
Both spaces are finitely generated.
Also impose integrality of the fixed element $y$ at the chosen prime.
These eventual conditions can be intersected with the induction condition.
Since $\overline h\ne0$, the totalized reduction convention implies $h\in W(S,p)$.
The residue $`\overline y\,\overline h`$ belongs to the image of $N$.
Take a lift $n\in N$ of that residue.
If $`n`$ is not integral at this reduction ring, its residue is zero, so replace it by $0\in N$.
Now both $yh$ and $`n`$ are integral.
Their difference belongs to $yN+N$ and reduces to zero.
Apply the reduction compatibility for $P$ on this sum.
The resulting relation is that $P(yh)$ reduces to zero, since $P(n)=0$.
The reduction compatibility for $P\circ\operatorname{mul}_y$ on $N_T$ then supplies $h'\in N_T$ with the same residue as $h$ and $P(yh')=0$.
By the kernel property, $yh'\in N$.
Membership in $N_T$ retains all the earlier products.
This proves the induction step without changing the nonzero prescribed residue.
The lemma lifts simultaneous image memberships, rather than independently lifting each of the products.

### Choosing one prime for the Frobenius calculation

The reduction theorem w817088 is [P.M55583 54–80](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55583.lean#L54-L80).
In its hypotheses there is a frame $\Delta$ on the basis $`w`$ of $S/Q_0$ and a second frame $\Delta'$ on the combined basis $(t,z)$.
The spaces $G,H,N$ are over $Q_0$, with $N$ finitely generated.
There is a subset $U\subseteq N$ and the specified reduction-growth condition w767388 for $G,H,U$ with exponents $s,s+1$.
Here $s>0$.
Take nonzero $q,y$ in $S$, with $y\in H$, and the containment

```math
\operatorname{span}_{Q_0}\{q\}
\left(
\operatorname{span}_{Q_0}(\{1\}\cup\operatorname{range}t)^{|\iota|(2s)}
\operatorname{span}_{Q_0}(\{1\}\cup\operatorname{range}z)^{(|\tau|+2)s}
\right)\le G .
```

The goal is $h\ne0$ in $N$ with every $z_jh\in N$.
The proof transfers this containment into a residue field at a suitable prime.

For a reduction ring $W'$ above $W$ and a submodule $`A`$, use the reduced submodule w199037, which is the span of the residues over the reduced coefficient field.
Do not identify this construction with a bare set image without the additional reduction hypotheses.
The product comparison w061882, [P.M55583 17–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55583.lean#L17-L22), gives

$$
\operatorname{red}(A)\operatorname{red}(B)
\le\operatorname{red}(AB).
$$

For each reduced element use the integral representative provided by w538126.
The product of representatives belongs to $AB$ and is integral.
The residue multiplication identity then gives the product comparison.
Induction using this comparison proves

$$
\operatorname{red}(A)^r\le\operatorname{red}(A^r).
$$

The degree-zero case uses that $1$ has residue $1$ and is in the unit submodule.
The successor case multiplies the induction containment by $\operatorname{red}(A)$.
This is w133014, P.M55583 23–31.
These one-way containments, and monotonicity of reduction, suffice for the desired transfer of the given hypothesis.

The source chooses a prime $p$ from a frequent condition in the prime filter,

$$
p\equiv1\pmod{s}.
$$

This uses the published prime-progression result, including the case $s=1$.
Impose the eventual lower bound $(|\tau|+2)(s+1)\le p$.
Also intersect the eventual conditions on the reduced coefficient field and field extension, the reduction of both derivative frames, and the reduction-growth hypothesis.
Impose nonvanishing of the reductions of $q$ and $y$.
Finally impose w749021 for the finite set $\operatorname{range}z$ and the space $N$.
A frequent condition and finitely many eventual conditions give one prime at which all hold.
No single prime is assumed to work for arbitrary input data.
The lower bound implies $p\ge s+1$.
The congruence gives a nonnegative integer $`j`$ such that

$$
p=sj+(s+1).
$$

The source obtains $`j`$ by divisibility of the nonnegative difference $p-(s+1)$.
This is the identity used in the monomial calculation above.

From the two reduced frames obtain the two Frobenius operators by the published theorem w023119.
The operator $`C`$ for the first frame has the additive and Frobenius-linear properties, and takes value one on the monomial of all exponents $p-1$.
The operator for the second frame supplies the monomial expansion property for the combined reduced tuple $(\overline t,\overline z)$.
Thus the gen property and the evaluation operator in w133764 come from different frames.
The residue of $1$ belongs to each of the reduced spaces spanned by $1$ and the coordinate tuples.
Each reduced coordinate belongs to its respective reduced submodule.
The residue of $q$ lies in the reduced singleton span, and the residue of $y$ lies in the reduced $H$.
The product and power comparisons transfer the displayed containment to these reduced spaces.
The reduction-growth property sends $`C`$ of the required products in $\operatorname{red}(G)^j\operatorname{red}(H)$ to the image of $U$.
All hypotheses of w133764 are now available at this same prime.
It gives a nonzero residue $b$ in the image of $U$ whose products with every $\overline z_i$ are also in the image of $U$.
By $U\subseteq N$, these belong to the image of $N$.
Apply w749021 at the chosen prime to the nonzero residue $b$.
The resulting $h$ lies in $N$ and all $z_i h$ lie in $N$.
It is nonzero because its residue is nonzero whereas the residue of zero is zero.
This proves the characteristic-zero assertion from the one simultaneous finite-characteristic calculation.

### The growth submodule before reduction

The next bridge is w254406 in [P.M55583 82–114](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55583.lean#L82-L114).
It proves the criterion w850436 defined in [P.M90188 93–99](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90188.lean#L93-L99).
In this step the reducing map is the original $\phi:O\to S$, not one of the prime reductions used in w817088.
The coefficient field is $Q_0$.
The basis $u$ before this reduction is adapted to $O$, and its distinguished coordinate is the uniformizer $\pi=u_i$.
Let $G$ be the given finitely generated subspace of $L$, all of whose elements are in $O$.
The given element $\eta$ has a lift $\pi\eta\in O$ with nonzero residue $y$.
There is also a nonzero $q$ such that every $q x$ with

```math
x\in
\operatorname{span}_{Q_0}(\{1\}\cup\operatorname{range}t)^{|\iota|(2s)}
\operatorname{span}_{Q_0}(\{1\}\cup\operatorname{range}z)^{(|\tau|+2)s}
```

has a lift in $G$.
Here $(t,z)$ is a transcendence basis of $S/Q_0$.
The criterion asserts a single $h\ne0$ with a lift of every $hp$, $`p\in\{1\}\cup\operatorname{range}z`$, of the form $\pi n$.
The same $`n`$ satisfies the following estimate for each relative DVR $U$ over $Q_0$, natural number $a$ and $\beta\ne0$.

```math
\begin{aligned}
&\bigl(\forall x\in G,\quad
 w588642(E,U,sa,x,v_U(\beta)^s)\bigr),\\ & w588642(E,U,(s+1)a+1,\eta,v_U(\beta)^{s+1})\\ &\hspace{2em}\Longrightarrow\ w588642(E,U,a+1,n,v_U(\beta)).
\end{aligned}
```

The source uses the same $`n`$ for every choice of $U,a,\beta$ for this $p$.

Choose a reduction family with the published integral change-of-basis property.
The adapted valuation theorem supplies relative DVR data and the transcendence basis property for the residue coordinates.
Choose dual frames for the residue basis and for $(t,z)$.
Both $L$ and $S$ meet the finite-generation and regularity conditions over the algebraically closed number field required for these reduction results.
Apply the growth-submodule theorem lim to $G$, the singleton span of $\eta$, and degrees $s,s+1$.
This gives a finitely generated space $M$ of possible lifts with the stated growth estimate and the reduction-growth property before passing to residues.
For every $n\in M$, the product $\pi n$ is integral at $O$.
To prove this, evaluate the growth estimate at $O$ with auxiliary degree zero and $\beta=\pi^{-1}$.
All elements of $G$ have value at most one, whereas $v_O(\pi^{-1})^s>1$.
The strict branch of the growth estimate applies without the second bound on $\eta$.
The adapted-basis valuation inequality then gives the integrality of $\pi n$.
The strictness uses $s>0$.

Take the finite-dimensional residue subspace $N$ obtained from the image of $\pi M$.
The source's lemma w373349 supplies both directions of the lift-membership correspondence for $N$.
This ensures that membership in $N$ has a representative in $M$, and that every integral element of $\pi M$ maps into $N$.
The reduction-growth theorem hres can be applied using the integrality of $G$ and of $`\pi(\operatorname{span}\{\eta\}+M)`$.
For the latter, scalar multiples of $\pi\eta$ by $Q_0$ are integral by compatibility of the coefficient field.
The other summands are integral by the preceding argument for $\pi M$.
Consequently the image space has the required reduction-growth condition relative to the residue bases.
The residue of $\pi\eta$ gives the nonzero element $y$ in the residue of its singleton span.
The assumed lifts of the elements $qx$ give the product containment of w817088 after taking spans: scalar multiples are handled by linearity of the residue map over $Q_0$.
Apply w817088 to these spaces and $N$.
It gives $h\ne0$ with $h,z_i h\in N$.
For each $p$ in the augmented tuple choose $n\in M$ representing $hp$ under $\phi(\pi n)$.
Membership for $p=1$ uses $h\in N$; membership for $p=z_i$ uses $z_i h\in N$ and commutativity.
The growth estimate for this same $`n`$ gives the displayed local implication, using its branch with both conductor bounds.
This completes w850436.
The finite-characteristic argument was used to obtain the common residue, whereas the local inequalities follow from the original growth space.

### Consecutive degrees and coefficient-field enlargement

We now use w588890 in [P.M90188 101–193](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90188.lean#L101-L193).
Write $A_j(b)$ for the predicate w193074 of line 92:
there is a section $f$ satisfying w141995 of degree $`j`$ and an integral product $\pi^j f$ with residue $b$.
The predicate is equivalent to membership of $b$ in the original residue set once the weighted-section membership theorem is applied.
For the present proof use this predicate, since it exhibits the untwisted section explicitly.
If $A_j(b)$ and $A_{j'}(b')$ hold, multiplying the sections gives

$$
A_{j+j'}(bb').
$$

The degree is additive by the weighted conductor product theorem.
The residue identity follows by multiplying the two integral products and using $\pi^{j+j'}=\pi^j\pi^{j'}$.
Induction gives $A_{rj}(b^r)$ for every $r$.
For $r=0$ use the section $1$ at degree zero and its residue $1$.
No positivity assumption on $`j`$ is used in this multiplication statement.

The two initial nonzero residues in degrees $w,w+1$ imply a nonzero residue in every degree $x\ge w^2$.
If $w=0$, use the degree-one residue raised to power $x$.
If $w>0$, divide $x$ by $`w`$.
Write $x=qw+r$ with $0\le r<w$.
The inequality $x\ge w^2$ implies $q\ge w$, hence $q\ge r$.
Therefore

$$
x=(q-r)w+r(w+1).
$$

Multiply the degree-$`w`$ residue to power $q-r$ and the degree-$`(w+1)`$ residue to power $r$.
The product is nonzero and has the required degree.
This is the consecutive-degree construction w641148; its threshold is $w^2$, not a divisibility restriction.

To apply the reduction criterion over $Q_0$, combine a transcendence basis of $k/Q_0$ with $u$.
Choose a finite transcendence basis $t$ of $k/Q_0$ indexed by $\iota$.
The source's finite-generation assumption $v021549(Q_0,k)$ supplies this basis.
The combined tuple $(t,u)$ is a transcendence basis of $L/Q_0$.
Choose its dual frame $D$.
The relative frame comparison rel identifies the conductor bounds over $k$ and $Q_0$ at the relative valuations over $k$ used in the theorem.
This applies because the extra coordinates are in $k$.
The coefficient-field residue compatibility descends from $k$ to $Q_0$.
Deleting the distinguished coordinate of the combined tuple gives the index type equivalent to $\iota\sqcup\tau$.
The equivalence v048702 in P.M90188 61–67 keeps the $\iota$-summand and applies the original residue reindexing to the remaining $\sigma$-coordinates.
The residue of each retained coordinate from $t$ is its image under $k\to S$.
The other retained coordinates have the residues specified by $v$.
Their combined tuple is algebraically independent over $Q_0$, because $t$ is a basis of $k/Q_0$ and $v$ a basis of $S/k$.
By w553883, P.M90188 71–81, this proves the required adapted-basis property of the combined tuple at $O$.
Indeed a nonzero polynomial avoiding the distinguished coordinate can be rewritten as a polynomial on the retained indices.
Its value reduces to the evaluation on the retained residue tuple, by induction on polynomial expressions.
That evaluation is nonzero by algebraic independence, so the original value is a unit at the local ring.
The distinguished coordinate remains the same uniformizer $\pi$.
The new output basis $(t,z)$ of $S/Q_0$ is likewise a combined transcendence basis, but it is not identified with $(t,v)$.

Put

$$
A=(|\tau|+3)m,\qquad s=w^2+a+1 .
$$

Thus $A,s>0$.
Since $m>0$, there exists $x\ge w^2$ with $sm=a+x$.
Use the preceding consecutive-degree argument to obtain a nonzero $q$ at degree $x$.
Choose also a nonzero $y$ at degree $(s+1)A+1$, with an untwisted section $\eta$ witnessing this membership.
That degree is at least $w^2$.
The second lift in the reduction criterion will be $\pi^{(s+1)A}\eta$, since its product with $\pi$ has residue $y$.

Define the finite-dimensional space

```math
X=
\operatorname{span}_{Q_0}(\{1\}\cup\operatorname{range}t)^{|\iota|(2s)}
\operatorname{span}_{Q_0}(\{1\}\cup\operatorname{range}z)^{(|\tau|+2)s},
```

where the $t$-coordinates are mapped into $S$.
Both tuple spans are finitely generated and so are their powers and product.
The first tuple is in the image of $k$.
Its span over $Q_0$ is contained in the unit $k$-submodule of $S$.
The second span over $Q_0$ is contained in the restriction of scalars of its span over $k$.
The comparison w487574 in P.M90188 47–52 preserves this inclusion under every submodule power, by induction using products.
The first factor thus contributes no extra $k$-degree.
It follows that each $b\in X$ belongs to $`\operatorname{span}_k(\{1\}\cup\operatorname{range}z)^{(|\tau|+2)s}`$.
Apply the given power membership with $J=(|\tau|+2)s$ and $p=b$.
Multiply by the residue $q$ of degree $x$.
The degree identity is

$$
x+a+m(|\tau|+2)s=sA
$$

by $a+x=sm$ and the definition of $`A`$.
Hence each $q(cg^{(|\tau|+2)s})b$ has an untwisted section $\gamma_b$ of degree $`sA`$ whose product $\pi^{sA}\gamma_b$ has that residue.
Take a finite tuple spanning $X$, choose a section for each member of this tuple, and take the span of their integral products over $Q_0$.
Denote this space by $G$.
It is finitely generated and its elements are integral at $O$.
The source verifies integrality by the zero-degree submodule of elements satisfying the valuation inequality, since the chosen generators are integral.
At each generator the residue is $q(cg^{(|\tau|+2)s})$ times the chosen element of $X$.
By span induction the same property, with existence of a lift in $G$, holds for every $b\in X$.
The zero case uses the zero lift.
The addition case adds the two representatives in $G$.
The scalar case uses the compatibility of $\phi$ with $Q_0$.
The multiplier $q(cg^{(|\tau|+2)s})$ is nonzero.
We have now verified all the input conditions of w850436, with degrees $s,s+1$, space $G$, and the lift $\pi^{(s+1)A}\eta$ for the second input.
Apply it in the combined frame $D$.
It yields a common nonzero $h$ and, for each $`p\in\{1\}\cup\operatorname{range}z`$, an element $`n`$ with residue $\phi(\pi n)=hp$ and the local implication of that criterion.

### Returning to the original weights

For each of these $`n`$ put $f=n/\pi^A$.
Since $\pi\ne0$,

$$
\pi^{A+1}f=\pi n.
$$

Thus the integral product required for residue degree $`A+1`$ already has the desired residue.
It remains to verify the section condition w141995 for $f$ at degree $`A+1`$.
This is done at every relative valuation $U$ over $k$ and every uniformizer $\varpi$ of $U$.
The exponent of the uniformizer in this condition is

$$
A+1-\left\lceil\frac{A+1}{\mu(U)}\right\rceil
$$

with the source's natural-number ceiling-division convention also at zero weight.
There are two separate cases.

First let $U=O$.
The original adapted tuple $u$ consists of elements integral at $O$: the distinguished coordinate is integral by its uniformizer property, and the other coordinates have the specified residues.
The determinant in its dual frame $E$ is one.
As $\mu(O)=0$, the ceiling-division term is zero by the convention in the original definition.
The required inequality can be checked with the witness tuple $u$.
The uniformizer property gives $v_O(\varpi)\le v_O(\pi)$ because $\varpi$ is a nonzero nonunit.
After raising to degree $`A+1`$, this bounds the valuation of $\varpi^{A+1} f$ by that of $\pi^{A+1}f=\pi n$.
The latter is at most one by the residue lift.
This proves the zero-weight local bound.
No estimate involving division by the positive weight is used at this place.

Now let $U\ne O$, so $\mu=\mu(U)>0$.
The natural-number identities in w141647, w738066 and w794062, [P.M90188 54–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90188.lean#L54-L60), give

$$
A+1-\lceil(A+1)/\mu\rceil=A-\lfloor A/\mu\rfloor=:e,
$$

$$
rA-\lceil rA/\mu\rceil\le r e.
$$

For the first identity use $\lceil(A+1)/\mu\rceil=\lfloor A/\mu\rfloor+1$.
For the inequality, $\lfloor rA/\mu\rfloor\ge r\lfloor A/\mu\rfloor$ and ceiling division is at least floor division.
The subtractions are in $\mathbb N$, as in the source.
In particular the exponents in the degree-$`sA`$ bounds of the generators of $G$ are at most $se$.
The exponent at degree $(s+1)A+1$ of $\eta$ is at most $(s+1)e$, by the first identity applied to $(s+1)A$ and the floor inequality.
The extra degree one is exactly the reason that the same $e$ can be used.

Take the nonzero field element

$$
\beta=\pi^A/\varpi^e .
$$

For each generator $b$ of the space $G$, its original section satisfies the degree-$`sA`$ conductor bound with the prescribed uniformizer twist.
The comparison w905812, [P.M90188 82–91](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90188.lean#L82-L91), converts this into a bound for $\pi^{sA}$ times the section with right-hand side $v_U(\beta)^s$.
Its general calculation is as follows.
If the known uniformizer exponent is $d\le re$, write $re=d+j$ with $j\ge0$.
Then

$$
\pi^{rA}f=(\pi^A/\varpi^e)^r\varpi^j(f\varpi^d).
$$

The value of $\varpi^j$ is at most one.
The scalar-multiplication rule for w588642 proves the required bound with right-hand side $v_U(\beta)^r$.
Use this calculation for $r=s$ on the generators of $G$.
The relative frame comparison transfers the bound to $D$.
The degree-$`sA`$ conductor submodule for $D$ contains all the generators, so it contains all of $G$.
Use the same calculation with $r=s+1$ on $\eta$, then transfer its bound to $D$.
The resulting two inequalities are precisely the hypotheses of w850436 with $a=A$ and the displayed $\beta$.
Its conclusion is the degree-$`A+1`$ bound on $`n`$ with right-hand side $v_U(\beta)$.
Transfer that bound back from $D$ to $E$ using the other direction of the relative frame comparison.
Finally

$$
f\varpi^e
=\beta^{-1}n .
$$

Multiplying the last conductor bound by $\beta^{-1}$ changes its right-hand side to one because $v_U(\beta^{-1})v_U(\beta)=1$.
This is the required condition on $f$.
The calculation holds for every $U\ne O$ and every specified uniformizer there.
Combined with the separate case at $O$, it proves $A_{A+1}(hp)$ for each $p$ in the augmented tuple.
The nonzero $h$ is unchanged throughout the local calculations.
Thus w588890 has removed both the original offset and the auxiliary residue degree from the final bound.

The wrapper w620623, [P.M55583 116–123](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55583.lean#L116-L123), uses the weighted-section membership equivalence of w605964 in both directions.
An element of the residue set w398963 has a lift in the section submodule; membership in that submodule is equivalent to w141995.
Conversely a lift satisfying w141995 gives a member of the submodule and hence a residue in w398963.
This identifies all occurrences of the residue-set hypothesis and conclusion with w193074, including the two consecutive-degree conditions and the full quantified power membership.
Apply w588890 with the proof w254406 of its reduction criterion.
The characteristic-zero instance for $k$ follows from the injective algebra map of $Q_0$.
The result is exactly w496632 with degree $(|\tau|+3)m+1$.
The assembly [P.M22716 63–64](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22716.lean#L63-L64) supplies this theorem to the lower-dimensional scaled-basis proof.
The growth, reduction and frame theorems in the preceding argument are its original published inputs, not new assumptions on w496632.

See [the monomial and common-multiplier calculations](../../Edition/P/UniformPoints/R/ResidueMultiplierConstruction.lean#L19-L57),
[the exponent identities, adapted basis and valuation twist](../../Edition/P/UniformPoints/R/ResidueMultiplierConstruction.lean#L59-L104),
[the degree-compression proof](../../Edition/P/UniformPoints/R/ResidueMultiplierConstruction.lean#L106-L198),
[the product and power reduction and simultaneous lifting](../../Edition/P/UniformPoints/F/FrobeniusReductionAndMultiplierLifting.lean#L22-L57),
[the Frobenius extraction and growth-space criterion](../../Edition/P/UniformPoints/F/FrobeniusReductionAndMultiplierLifting.lean#L59-L119),
and [the final wrapper](../../Edition/P/UniformPoints/F/FrobeniusReductionAndMultiplierLifting.lean#L121-L128).


## The graded span growth input in one additional transcendental variable

The separate graded-growth input w329354, used in the dimension induction for the uniform section bound, is stated in [P.M61470 74–75](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L74-L75).
It is proved by v542752 in [P.M88647 15–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M88647.lean#L15-L24).
This is a dimension lower bound for a truncated span of powers of a new variable, rather than the fixed-degree ratio-generation theorem w026154.
Both arguments use the section multiplication input w353355, but the new variable and the independent family constructed here are specific to w329354.
The fields form a characteristic-zero tower $k\subseteq K\subseteq M$ ([P.M91941 8–9](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M91941.lean#L8-L9), [P.M61470 39–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L39-L41)).
The derivation frame on $M/k$ has the coordinate tuple of the frame on $`K/k`$ extended by one element $y$.
The field $M$ is generated by $y$ over $`K`$.
There is a fixed finite subset of $`K`$ such that $\mu(O)=1$ for each discrete valuation ring $O$ of $`K`$ over $k$ containing this subset (P.M61470 line 36, P.M32657 line 18).
We are given a positive-degree witness $L_l(D,\mu)$.
There is no hypothesis that all weights are positive in this graded-growth input.
Write $`n`$ for the cardinality of the coordinate index type $\sigma$.

### The two kinds of coefficient needed for the new variable

The witness consists of a transcendence basis $u$ of $`K/k`$ and $g\ne0$ with $g,gu_i\in R_l$, where $R_j$ is the weighted section submodule.
The frame $D$ is the one dual to the original coordinates, not necessarily to $u$.
The section-properties theorem converts membership into adapted height control.
The inverse-height lemma low in P.M00395 15–19 then supplies control of $g$ with factor $H_u(O)^{-1}$ at degree $l$.
Here $H_u(O)$ is the maximum of one and the valuations of the coordinates of $u$.
The proof needs a nonzero coefficient in a degree congruent to one modulo $l$ as well as coefficients in degrees divisible by $l$.
These are obtained separately in [P.M00395 32–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M00395.lean#L32-L49).

First use the frame-existence and comparison theorem w846000 at the basis $u$.
It supplies a dual frame $D'$ and the transformation law for determinants of the two frames.
The determinant $\Delta_D(u)$ is nonzero by the same theorem.
The local Jacobian input w931621 applied to $D'$ supplies, at each relevant valuation subring $O$, a tuple of elements of $O$ giving the lower determinant estimate.
In the original frame, the determinant transformation is multiplication by $\Delta_D(u)$.
Consequently the local estimate gives degree-one control for $\Delta_D(u)$ with factor $H_u(O)^{2n}$.
In obtaining the adapted version, the source invokes the clause of the control-assignment theorem passing from the local bound to the twisted bound.
The degree-one assertion does not require the original frame to be dual to $u$.
The determinant identity is what makes it available in the original frame.

The power rule w425095 gives control of $g^{2n}$ at degree $2nl$ with factor $H_u(O)^{-2n}$.
Multiply by the degree-one controlled determinant using w242624.
The new degree is $2nl+1$ and the two height factors cancel because $H_u(O)>0$.
The final scalar multiplication in line 39 is by one and converts the product factor into the constant function one.
Thus v280951 gives a nonzero coefficient $c$ at degree $lN+1$, with $N=2n$.
Its nonvanishing follows from that of $g$ and $\Delta_D(u)$.
The membership equivalence converts the adapted bound into $c\in R_{lN+1}$.
The residue class of this degree, not just the fact that $c$ is a nonzero section, is used twice below.
When $n=0$, the power is the zeroth power and the degree is still one.

Next let $x$ be any finite tuple of elements of $`K`$.
Every $x_i$ is algebraic over $k(u)$ since $u$ is a transcendence basis.
Apply w681056 to obtain $d_0\ne0$ and $L$ with

$$
v_O(d_0)H_x(O)\le H_u(O)^L
$$

for the relevant valuation subrings.
By the power rule, $g^L$ has degree $lL$ and factor $H_u(O)^{-L}$.
For every $`a\in\{1\}\cup\operatorname{range}(x)`$ we have $v_O(a)\le H_x(O)$.
The scalar multiplication rule therefore gives factor-one control of $d_0g^L a$ at degree $lL$:

$$
v_O(d_0a)H_u(O)^{-L}\le1 .
$$

This uses positivity of $H_u$ before dividing by its power.
For $a=1$ the bound uses the inclusion of one in the definition of height.
For a coordinate $a=x_i$ it uses the individual coordinate bound.
The common coefficient $d=d_0g^L$ is nonzero.
The lemma den allows $L=0$; it does not require a positive degree for these particular coefficients.
The assembly chooses $x$ to enumerate a finite generating set $S$ of $`K`$ over $k$.
It obtains $d,da\in R_{lL}$ for all $a\in S$.
These coefficients are needed to recover every element of the embedded field $`K`$, not just the rational subfield $k(u)$.

### Truncated coefficient spans and the transcendental extension

The abstract lemma [P.M50417 11–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50417.lean#L11-L43) is stated for a family of submodules $R_a$ of $`K`$ over $k$ and an element $y$ of an extension field $M$.
In this lemma the coefficient family is not yet assumed to be given by valuation estimates.
Define the truncated submodule

```math
W_b=\operatorname{span}_k
\{\iota(h)y^a:0\le a\le b,\ h\in R_a\},
```

where $\iota:K\to M$ is the field embedding.
This is w916319, and it agrees with v844034 in the weighted-section application.
The cutoff is on the exponent $a$; it does not put all coefficients in a single space $R_b$.
For a fixed $a$, the map $h\mapsto\iota(h)y^a$ is $k$-linear.
The image of $R_a$ under this map is finitely generated whenever $R_a$ is.
The finite supremum of these image submodules for $a\in\operatorname{Fin}(b+1)$ is finitely generated.
The span defining $W_b$ is contained in that supremum, by taking the witness exponent of each generator as the finite index.
Over a field the contained submodule is also finitely generated.
This is the proof of v704198, and no bound for its dimension is asserted at this stage.
The lemma v509008 embeds an individual monomial $\iota(h)y^a$ into $W_b$ whenever $h\in R_a$ and $a\le b$.

Assume now $R_aR_{a'}\subseteq R_{a+a'}$ and $1\in R_0$.
The product of two generators of $W_b$ and $W_{b'}$ is

$$
\iota(hh')y^{a+a'}.
$$

The coefficient belongs to $R_{a+a'}$ by the assumed product containment.
The exponent satisfies $a+a'\le b+b'$.
The span-product identity reduces the containment for the two submodules to these generator products.
Thus w204465 proves $W_bW_{b'}\subseteq W_{b+b'}$.
The lemma w857491 uses the unit and product containment to show

$$
R_a^r\subseteq R_{ar}.
$$

At $r=0$ the submodule power is the multiplicative unit submodule, contained in $R_0$ because it contains one.
For the successor, multiply the inclusion at $r$ by $R_a$ and apply the degree-addition rule.
The same reasoning applies to the family $W_b$, for which $1\in W_0$.
In fact one belongs to every $W_b$ by choosing exponent zero.
These unit inclusions will be needed when grouping products of the independent family.
The proof does not assume that $R_a$ itself is a nested filtration.

The element $y$ in the application is transcendental over $`K`$.
This follows by v159054, [P.M50417 13–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50417.lean#L13-L21), from algebraic independence of the option-indexed tuple consisting of $y$ and the original coordinates $z$.
Indeed $`K`$ is algebraic over the algebra generated by $z$, in the sense used in the source's restriction-of-scalars lemma.
If $y$ were algebraic over $`K`$, it would be algebraic over that coordinate algebra.
The embedding maps the coordinate algebra into the algebra of the image coordinates in $M$.
It is injective on that subalgebra by injectivity of the field embedding.
Transport of the algebraicity statement contradicts the independent option-coordinate condition.
Thus evaluation of one-variable polynomials over $`K`$ at $y$ is injective.
This is used in the lower bound below to establish linear independence over $`K`$ of selected powers of $y$.

### Generating the extension by ratios

The theorem w907786, [P.M50417 45–125](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50417.lean#L45-L125), assumes $l>0$, the independent tuple $u$ over $k$, and the nonzero coefficients $g,c,d$ just described.
It also assumes $K(y)=M$ and transcendence of $y$ over $`K`$.
Every $R_a$ is finitely generated over $k$, $1\in R_0$ and $R_a R_b\subseteq R_{a+b}$.
The degree data are $g,gu_i\in R_l$, $c\in R_{lN+1}$ and $d,da\in R_{lL}$ for $a\in S$, where $k(S)=K$.
Choose $J=\max(lN+1,L)$.
The first entry of the maximum is positive, so $J>0$.
Set $B=2lJ$ and let $F$ denote the intermediate field of $M/k$ generated by ratios of elements of $W_B$.
For any $a,b\le lJ$ and coefficients $h\in R_a,h'\in R_b$, the ratio

$$
\frac{\iota(h)y^a}{\iota(h')y^b}
$$

belongs to $F$ because both monomials belong to $W_B$.
The statement about membership includes the source's convention for zero denominators.
When actually cancelling a denominator, the proof verifies nonvanishing.
In particular $y\ne0$ because it is transcendental.
For $a\in S$, use the coefficients $da$ and $d$ at the same degree $lL\le lJ$.
The quotient of the corresponding monomials equals $\iota(a)$ after cancelling $y^{lL}$ and $\iota(d)$.
Thus the inverse image of $F$ in $`K`$ contains $S$.
The generation hypothesis on $S$ shows that $F$ contains $\iota(K)$.

The positive integer $l$ implies $J\le lJ$.
Hence $lN+1\le lJ$, as does $lN$.
The coefficient $g^N$ belongs to $R_{lN}$ by the power containment.
The ratio of the monomials with coefficients $c$ and $g^N$ is in $F$:

$$
\frac{\iota(c)y^{lN+1}}{\iota(g^N)y^{lN}}.
$$

Multiply it by $\iota(g^N/c)$, which belongs to $F$ because the entire image of $`K`$ does.
The product equals $y$ using nonvanishing of $c$, $g$ and $y$.
The degree difference of one recovers $y$. For $l>1$, the same argument with a difference of $l$ would only recover $y^l$.
Since $K(y)=M$, the field $F$ is top.
This proves the generation part for the single cutoff $2lJ$.

### The independent monomials used in the dimension estimate

For a positive integer $i$ the second conclusion of w907786 is

$$
l(iJ)^{n+1}\le (n+1)!\dim_k W_B^i .
$$

The exponent $i$ denotes a submodule power under multiplication, rather than a direct sum of $i$ copies.
The source chooses the finite antidiagonal $T$ of finitely supported natural exponent families on $\operatorname{Option}(\operatorname{Option}(\sigma))$ with total degree $Ji$.
Write its coordinates as $\alpha_0,\alpha_1,\alpha_j'$ for the outer none, the inner none, and the two successive some cases.
The source obtains the identity

$$
\alpha_0+\alpha_1+\sum_j\alpha_j'=Ji.
$$

The index type has $n+2$ elements, not $n+1$.
The outer none coordinate represents padding by one; the inner none coordinate represents $g y^l$.
The other coordinates represent $gu_j y^l$.
This distinction permits all families of fixed total degree to be used, even though the monomials of actual degree below the cutoff have varying degrees in $y$.

The evaluated multivariable monomials $u^\eta$ are linearly independent over $k$, because algebraic independence makes the evaluation map injective on the polynomial monomial basis.
Independently, the one-variable monomial basis over $`K`$ stays linearly independent after evaluation at the transcendental $y$.
Restrict it to exponents

$$
(lN+1)r+ls,\qquad 0\le r<l,\ s\ge0 .
$$

This indexing map from $\operatorname{Fin}(l)\times\mathbb N$ is injective.
Equality of two exponents modulo $l$ gives equality of the residues $r$, since $lN+1\equiv1\bmod l$.
Subtracting the common first summand then gives $ls=ls'$.
Positivity of $l$ gives equality of $s$ and $s'$.
Multiplying each selected power by the nonzero coefficient $c^r g^s$ preserves linear independence over $`K`$.
The source implements this operation by units constructed from those coefficients.
The resulting family over $`K`$ is

$$
\iota(c^r g^s)y^{(lN+1)r+ls}.
$$

Combining it with the independent family over $k$ gives the products

$$
\iota(u^\eta c^r g^s)y^{(lN+1)r+ls}
$$

as a linearly independent family over $k$.
The scalar-tower independence theorem is the justification for this product construction.

For a pair $(r,\alpha)\in\operatorname{Fin}(l)\times T$, set
$s=\alpha_1+\sum_j\alpha_j'$ and $\eta_j=\alpha_j'$.
The map to $(\eta,r,s)$ is injective.
Indeed $\eta$ determines each of the $\alpha_j'$, and $s$ then determines $\alpha_1$.
The total-degree identity determines the remaining $\alpha_0$.
The coordinate equality therefore determines the entire finitely supported function.
This is the restriction of the independent product family used in lines 84–92.
Equivalently, define the field elements

$$
v_0=1,\quad v_1=\iota(g)y^l,\quad
v_j'=\iota(gu_j)y^l .
$$

The chosen family is

$$
Q_{r,\alpha}=\iota(c^r)y^{(lN+1)r}\prod_o v_o^{\alpha_o}.
$$

Expanding the product over the two option types gives precisely the independent product family at $(\eta,r,s)$.
The source checks this equality with the finite product of powers of $g$, the monomial evaluation formula and the exponent sum.
Thus all the $Q_{r,\alpha}$ are linearly independent over $k$.

### Placing every independent element in the prescribed power

It remains to verify that these elements belong to $W_B^i$; independence alone would not bound its dimension.
Each $v_o$ belongs to $W_l$.
For the two nonconstant types this uses membership of $g$ and $gu_j$ in $R_l$.
For the outer none type it uses $1\in W_l$.
For a finite subset of the option index type, the product of the corresponding powers belongs to $W_l$ raised to the sum of those exponents.
The source proves this by induction on the finite subset, with the empty product in the zeroth submodule power.
Multiplying the next factor adds its exponent by the power-product rule.
For the entire index type, the sum is $Ji$, so the product belongs to $W_l^{Ji}$.

By the coefficient power lemma, $c^r\in R_{(lN+1)r}$.
The bound $r<l$ and the choice $lN+1\le J$ give $(lN+1)r\le lJ$.
Thus the prefactor $\iota(c^r)y^{(lN+1)r}$ belongs to $W_{lJ}$.
We also have $W_l^J\subseteq W_{lJ}$, using the graded product and the unit.
Since $i>0$, write $i=i'+1$.
Split $W_l^{Ji}$ into one factor $W_l^J$ and $i'$ further factors of that same submodule power.
The first factor combines with the prefactor in $W_{lJ}$:

$$
W_{lJ}W_l^J\subseteq W_{lJ}W_{lJ}\subseteq W_{2lJ}.
$$

Each further factor belongs to $W_{2lJ}$ as well, because $W_l^J\subseteq W_{lJ}$ and multiplying by one in $W_{lJ}$ gives the same element.
Taking the product of these inclusions puts $Q_{r,\alpha}$ in $W_{2lJ}^{i'+1}$.
This is the grouping in lines 106–114.
It explains both the factor two in the cutoff and why the hypothesis $i>0$ is used in the containment proof.

The finitely generated submodules $W_B$ have finitely generated powers.
Consequently finite-rank monotonicity applies to the span of the independent family contained in $W_B^i$.
The rank of the independent span equals the cardinality of its finite index set.
That cardinality is

$$
l|T|=l\binom{Ji+n+1}{n+1}.
$$

The antidiagonal formula counts nonnegative integer families of total degree $Ji$ on $n+2$ indices.
The source first obtains the binomial coefficient with the complementary lower argument and then uses symmetry.
Multiplication by $(n+1)!$ converts the binomial expression into $l$ times the ascending factorial starting at $Ji+1$ and of length $n+1$.
Every factor in that ascending factorial is at least $Ji$.
Hence it is at least $(Ji)^{n+1}$.
This gives exactly the required lower bound with no asymptotic limit and no assertion that the independent family exhausts the power submodule.
The estimate holds for every positive $i$ using the same $J$.

### Returning to the weighted-section statement

In [P.M88647 15–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M88647.lean#L15-L24), the original finite-generation assumption on the derivation frame provides the finite set $S$ of generators of $`K/k`$.
The weight condition w049370 gives finite generation of each $R_a$ through w605964.
The same input identifies members of the section spaces with the adapted bounds, so the coefficients obtained by v280951 and den belong to the required degrees.
The first and second projections of the statement are handled separately:
the finite-generation and product properties for all truncated spans follow from v704198 and w204465;
the generating-ratio and dimension-growth conclusions follow from w907786.
For the latter theorem, the transcendence of $y$ over $`K`$ comes from the independence of the extended derivation frame via v159054.
The extension-field generation $K(y)=M$ is supplied by the quantifier interface w189009.
The algebraic independence used for the coefficient monomials is that of the witness basis $u$, by the first component of its transcendence-basis condition.
These are distinct uses of the original and witness bases.
The finite generating set $S$ is enumerated by its subtype when invoking den.
Membership in its range is converted back to membership in $S$ in the final line of the proof.
Thus the lemma applies with $N=2n$ and the same witness degree $l$.
This proves the entire graded-span input w329354, including the finite-generation and product assertions, not only the rank inequality.
The output is subsequently used as a named input of the graded-section and dimension-growth assemblies.

See [the controlled coefficients](../../Edition/P/UniformPoints/W/WeightedControlAndCommonDenominators.lean#L37-L54),
[the truncated span and growth proof](../../Edition/P/UniformPoints/G/GradedPowerSpansAndDimensionGrowth.lean#L17-L131),
and [the weighted-section assembly](../../Edition/P/UniformPoints/W/WeightedSectionProductsAndGrowth.lean#L20-L29).

---

Previous · [Generators of bounded degree](BoundedGenerators.md)

Next · [Taylor vanishing and intermediate fields](IntermediateFields.md)
