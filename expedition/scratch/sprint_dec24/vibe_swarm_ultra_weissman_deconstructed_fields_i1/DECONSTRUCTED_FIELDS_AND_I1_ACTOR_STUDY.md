# Deconstructed fields and the two-operation relation actor

## Conclusions

1. The two outputs of a matrix calculation conserve rank together. Their exact loss of distance is twice the excess rank of a specific intersection. This calibrates a weighted defect bound. Independent tensor probes provide a second calibration.
2. Smoothness in Chapter 5 of Martin H. Weissman's *The Galois Theory of Deconstructed Fields* permits **countable** sets of names. Finite slices have extra properties, including a rank quantum. Their support bound needs to be tracked through operations and completion.
3. For membership on $\mathcal P(D)$ both the identity and transpose are forced. Each singleton diagonal goes to a singleton diagonal, possibly a different one. The resulting elementary embedding yields $I_1$ in ZFC, and conversely $I_1$ gives an actor on a suitable carrier. Literal closure under ordered pairs alone misses transitivity. The least transitive version works.
4. The full relation algebra would transport a colouring that defeats every nontrivial embedding. The distinction between finite definitions and all predicates is exact. It provides no quantitative estimate for a rank, height or tail.

The proofs below include the infinite steps. The separate formal development concerns the relation and support laws. Exhaustive finite calculations check small instances and the limits of the hypotheses. They cannot settle the consistency of a large cardinal.

## Part I. Ranked geometry and independent names

### 1. Reading the definitions through their operations

The sources are the supplied preface dated 31 December 2026, roadmap, Chapters 1 to 6 and bibliography. The review boundary in Chapter 5 follows the section on smooth actions on ranked subgroup systems. The binary example and Chapter 6 follow that boundary. The preface distinguishes exposition from formal verification. The roadmap announces results beyond the arguments given in these chapters. The bibliography situates integral matrices in the additive Burnside category, the sheaf argument in the theory of continuous actions and sites, and the examples in measure theory and permutation methods.

**Chapter 1, subgroup systems.** Take an abelian group $M$. Objects of $\mathsf{Mat}_{\mathbb Z}$ are finite sets, including the empty set. Maps $I\to J$ are homomorphisms $\mathbb Z I\to\mathbb Z J$ on free abelian groups with those bases. The matrix $f=(f_{ji})$ acts by $(f_Mx)_j=\sum_i f_{ji}x_i$. Disjoint union gives biproduct, Cartesian product gives the tensor on indices and duality transposes matrices. In this additive rigid category multiplication by two is monic and epic but lacks an inverse.

A subgroup system consists of $\mathcal L_I\subseteq\operatorname{Sub}(M^I)$ closed under finite intersections, including the empty intersection $M^I$, and under **both**
$$
 f_!X=f_M(X),\qquad f^*Y=f_M^{-1}(Y)
$$
for every integer matrix. The adjunction $f_!\dashv f^*$ follows by the inclusion test. It restricts to allowed subgroups, with $f^*f_!X=X+\ker f_M$ and $f_!f^*Y=Y\cap\operatorname{im} f_M$. Products follow from intersecting inverse images under projections, sums by taking their addition image, and zero by the zero matrix. Each arity gives a bounded modular sublattice. Closure under arbitrary intersections was never required. Graphs of matrices are kernels of differences. Fibre products of maps with allowed graphs are projections of the intersection imposing both graphs with one common output.

The subgroup $X\otimes Y$ consists of arrays in $M^{I\times J}$ with columns in $X$ and rows in $Y$. It uses finite intersections of inverse images. For singleton arities it is $X\cap Y$. It requires no multiplication on $M$ and differs in type from a tensor product of abstract abelian groups.

**Chapter 2, rank and metric.** A rank is a real function $r_I$ at each arity, strictly increasing on proper inclusions, normalised by $r(M)=1$ at the singleton, with
$$
 r(X)=r(X\cap\ker f_M)+r(f_!X).
$$
The identity matrix gives $r(0)=0$. Injective restrictions preserve rank. Projection of a product gives additivity, hence $0\le r(X)\le r(M^I)=|I|$. Apply addition to $X\times Y$ in equal arity. Its kernel is a copy of $X\cap Y$, so
$$
 r(X+Y)+r(X\cap Y)=r(X)+r(Y),\quad
 r(f^*Y)=r(\ker f_M)+r(Y\cap\operatorname{im}f_M).
$$
The distance $d(X,Y)=r(X+Y)-r(X\cap Y)=r(X)+r(Y)-2r(X\cap Y)$ separates by strictness. For the triangle inequality put $C=X\cap Y,D=Y\cap Z$. Then $r(C)+r(D)=r(C+D)+r(C\cap D)\le r(Y)+r(X\cap Z)$. Paths through the meet add lengths exactly. Rank is distance from zero. Rank, image and inverse image are 1-Lipschitz. For images subtract the kernel contribution along inclusions, then split through the meet. Inverse images reduce to intersection with the image. Product distances add. Sum and intersection have distance bounded by the sum of the input distances. For arrays the bound is $|J|d(X,X')+|I|d(Y,Y')$ by the column and row tests. Completeness means convergence of every Cauchy sequence at every finite arity. It is additional.

**Chapter 3, maps.** A morphism is a family of functions on the allowed subgroups preserving finite intersections including top and commuting with every $f_!,f^*$. No map between ambient groups is part of the data. For instance $X\mapsto X\times X$ works over a doubled group. Over an additive group of order two no single map onto its double can implement this on top. Morphisms preserve inclusion, zero, sums, products, arrays, graph arithmetic and fibre products. A subgroup $L\subseteq M^I\times M^K$ is the graph of a map on $X$ precisely if its first projection equals $X$ and its inverse image under $y\mapsto(0,y)$ is zero. This transfers the graph and its kernel and image.

Subsystems use the same ambient group. Images, inverse images and equalisers give subsystems. Every member generated algebraically uses finitely many generators by directed union. Continuity gives the smallest closed subsystem by aritywise metric closure. A rank-preserving morphism is an embedding, isometric and order reflecting, with closed image for complete source. Agreement of embeddings on generators extends to the closed subsystem by continuity.

A specialisation preserves zero, top and rank and satisfies $f_!X\subseteq Y\Rightarrow f_!(sX)\subseteq sY$. Products are preserved by inclusion and rank equality. For the other operations,
$$
 f_!(sX)\subseteq s(f_!X),\quad s(f^*Y)\subseteq f^*(sY),\quad
 sX+sZ\subseteq s(X+Z),\quad s(X\cap Z)\subseteq sX\cap sZ.
$$
Thus $d(sX,sZ)\le d(X,Z)$. For rational subspaces take the reduction of $X\cap\mathbb Z^I$ modulo $p$. This lattice spans $X$ and intersects $p\mathbb Z^I$ in $p(X\cap\mathbb Z^I)$, proving rank preservation. Integer matrices respect the inclusion test. The lines $(1,0),(1,p)$ become identical. Their second projections after reduction both vanish, whereas the second line projects onto the full rational line before reduction. The inverse image of zero under multiplication by $p$ also changes from zero to the whole line.

**Chapter 4, recovery.** For a field $F$ use all $F$-subspaces of $F^I$ with dimension. Distances of distinct subspaces are at least one, so $\mathcal L(F)$ is complete. Extension of scalars along a unital field map is an embedding by exactness. Endomorphisms of the ambient group with allowed graph form a unital ring by subtracting outputs and composing graphs. In the field case they are precisely multiplications by $a\in F$, since the graph contains $(1,a)$ and is linear. Their graphs are the nonvertical lines $F(1,a)$. Choose pivot coordinates on any subspace. Setting all but one pivot to zero and projecting to a pivot and a dependent coordinate recovers each slope. Conversely the graph conditions and sums recover the subspace. Thus extension of scalars is fully faithful even for plain morphisms. Subsystems inside $\mathcal L(E)$ correspond exactly to subfields of $E$ by the allowed slopes.

For a possibly infinite Galois extension $E/F$ and every subgroup $H$ of its Galois group, the fixed subspaces are the scalar extensions from $E^H$. Stability is setwise. The Krull topology is detected by the graphs in arity two. Closed subgroups give the classical reversing correspondence. For right quaternionic subspaces, allowed operators are left multiplications and automorphisms give $\mathrm{SO}(3)\simeq\mathrm{SU}(2)/\{\pm1\}$. The cyclic subgroups of orders two and three about one axis and the entire circle fix the same subsystem, spanned from the same complex slice. The circle stabilising a nonreal pure unit slope is not open. There is also a direct obstruction to the trivial-action field axiom here. For two noncommuting slopes an array satisfying both graph conditions requires $(ab-ba)x=0$, hence has zero free entry. Both graphs have rank one.

### 2. Smooth sets and the field condition

**Chapter 5, topology.** Fix an uncountable $\Omega$. On the full symmetric group $G=\operatorname{Aut}(\Omega)$ take the cosets of pointwise stabilisers $G_S$ for **countable** $S\subseteq\Omega$ as a basis, allowing finite $S$. Conjugation carries $G_S$ to $G_{gS}$ and countable intersections correspond to unions of the sets fixed. The group is Hausdorff and countable intersections of opens are open. Every injection between countable subsets extends to a permutation by matching the complements. Countably many such partial bijections on disjoint domains with disjoint images can be glued.

For a left action write $X(S)=X^{G_S}$. An element there is $S$-smooth. A smooth set has all stabilisers open, equivalently the action is continuous for discrete $X$. Maps are equivariant. For $x\in X(S)$, $gx\in X(gS)$ and restrictions to $S$ determine $gx$. Hence $X$ gives a covariant functor on countable subsets and injections by extension. Equivariant maps preserve these witnesses and injections reflect them. On arbitrary $A\subseteq\Omega$ take the union over countable subsets of $A$. This can be smaller than $X^{G_A}$, as for $X=\Omega$ and $A$ omitting a single point.

The finite intersection law $X(S)\cap X(T)=X(S\cap T)$ is stronger than upward closure. Given $g$ fixing $S\cap T$, move $T\setminus S$ off $S\cup gS$ while fixing $S$. The moved witness still fixes the element. Extend $g|_S$ by the identity on the moved remainder. The resulting permutation fixes the element and acts on it as $g$ does. The law extends by unions to arbitrary pairs of sets. A finite witness of smallest cardinality is therefore least. A countably infinite injective tuple needs all its entries. Worse, the class of a countably infinite set modulo finite symmetric difference admits every tail as witness, but a permutation moving it to a disjoint set changes the class. There need be no least witness.

**Structure of the category.** Evaluation at an inclusion identifies maps from $P_S=\operatorname{Inj}(S,\Omega)\simeq G/G_S$ with $X(S)$. Global sections $\Gamma(X)$ are $X^G$. Products keep exactly tuples admitting a common countable witness, hence all countable products are ordinary products. Function objects keep smooth functions under conjugation, equivalently functions equivariant under some $G_S$. Power objects keep subsets invariant under some $G_S$. For $\Omega$ these are the countable or cocountable subsets. Invariant subsets give subobjects. Transitive smooth sets are atoms, each a quotient of the frame object $\operatorname{Inj}(\mathbb N,\Omega)$. The category is a Boolean Grothendieck topos, equivalent to sheaves on the atoms with nonempty covering sieves. Descent along an atom map tests equality on orbits of its fibre square.

Define $x\perp y$ by existence of **disjoint** countable witnesses. The independent product $X\boxtimes Y$ is the invariant subset of such pairs. Equivariant maps preserve it. A point is independent of itself exactly when global. Pairwise independence suffices for finite tuples by intersecting the alternative witnesses for one coordinate and taking unions for the other coordinates. This gives a symmetric monoidal product with singleton unit. On frames it glues injections into a single injection on the disjoint union. On atoms it is the unique choice of one orbit in each product natural under images by atom maps. In particular on two copies of $\Omega$ it is the off-diagonal. Choosing the diagonal would give contradictory results on projecting a pair of distinct points to its two entries. Applying evaluations of frames then forces disjoint images, and quotients give the result for all atoms.

**Limits.** For isometric actions, continuity in the metric topology suffices for smoothness here. The stabiliser is the intersection of the open conditions $d(gx,x)<1/n$ for positive $n$. Each $X(A)$ is closed by taking the countable union of witnesses of a convergent sequence. A separable subset lies in one $X(S)$ by the same argument on a dense set. Completion remains smooth. If $x_n\in X(S\cup T_n)$ converge with the $T_n$ pairwise disjoint and all witnesses countable, the limit lies in $X(S)$ by applying closedness to the even and odd subsequences and intersecting. For the product measure algebra of fair binary coordinates the distance is measure of symmetric difference. Disjoint witnesses allow representatives on disjoint coordinates, giving probability multiplication and a zero-one law for global events. General rank has no such probability interpretation.

A smooth action on a ranked system takes values in rank-preserving automorphisms, with open stabilisers of each allowed subgroup. An ambient action on vectors is unnecessary. Every $\mathcal L(S)$ is a closed subsystem, all the operations are equivariant and unions of witnesses suffice for products and arrays. Equivariant embeddings preserve and reflect witnesses. These statements apply to the specified permutation action. A separate compact Galois action may have continuous metric orbits without open stabilisers.

**Finite binary slices.** For a field $F$ put $M=\operatorname{Map}(\mathcal P(\Omega),F)$. Choose finite $S$ and a subspace $W\subseteq F^{I\times\mathcal P(S)}$. Impose
$$
 (u_i(A\cup B))_{i\in I,B\subseteq S}\in W
 \quad\text{for every } A\subseteq\Omega\setminus S.
$$
The resulting $X_S(W)$ constitute $\mathcal B(F)_I$. Enlargement to $T\supseteq S$ finite replaces $W$ by $2^{|T\setminus S|}$ copies, so $r(X_S(W))=2^{-|S|}\dim W$ is well defined. Work at a common enlargement to prove exactness by ordinary dimension. The variable action $(gu)(A)=u(g^{-1}A)$ makes the allowed subgroups smooth. A function indicating a single subset with both it and its complement uncountable shows why $M$ itself can fail smoothness.

If $X_S(W)$ is $T$-smooth for countable $T$, it has an $S\cap T$ description. Move $S\setminus T$ to fresh names while fixing $T$. Descriptions on two finite sets reduce to their intersection because repeating slices first on one and then on the other repeats a slice on the intersection, with all external assignments obtained. Thus global sections recover ordinary $F$-subspaces. The half-rank condition $X_s(a)$ imposes $u(A\cup\{s\})=a u(A)$ for $s\notin A$. Distinct slopes on the same site are complementary. Distinct sites give intersection rank $1/4$ by the slice $(c,ac,bc,abc)$. For $F=\mathbb Q(\sqrt2)$ coefficient conjugation commutes with renaming. It changes $X_s(\sqrt2)$ to a complement at that site, while moving $s$ gives the quarter intersection. The global sections after coefficient descent give $\mathcal L(\mathbb Q)$.

**Chapter 6.** A deconstructed field is a ranked subgroup system with this smooth $G$-action such that
$$
 (X,Y)\in\mathcal L_I\boxtimes\mathcal L_J
 \quad\Longrightarrow\quad r(X\otimes Y)=r(X)r(Y).
$$
Completeness is separate. Embeddings are equivariant rank-preserving morphisms. Ordinary subspaces with trivial action satisfy the law by choosing bases adapted to both subspaces. The binary example reduces to disjoint finite descriptions, then to the same grid calculation on the enlarged row and column spaces. No multiplicativity on a repeated half-rank site is claimed.

Write $R=\operatorname{End}_{\mathcal L}(M)$ for allowed endomorphisms. Its graph action is smooth. The scalars $k=R^G=\operatorname{End}_{\Gamma(\mathcal L)}(M)$ form a central field. Indeed if $\Gamma_a\perp X$ the first-column projection of $X\otimes\Gamma_a$ is injective and has full rank in $X$, hence is onto. Thus $a$ preserves $X$ coordinatewise. A global graph works for every $X$, in particular every other graph, giving commutation. Global unary subgroups have $r=r^2$, hence are zero or top. Apply this to kernel and image of a nonzero scalar and transpose its graph to obtain the inverse. Every allowed subgroup is a $k$-subspace. For a global subgroup choose a minimal set of coordinates giving injective projection. Each pivot separately has a nonzero global image after the others are set to zero, hence the full image. The projection is onto, and the remaining equations have global slopes. Thus $W\mapsto\operatorname{im}(W\otimes_k M\to M^I)$ gives $\mathcal L(k)\simeq\Gamma(\mathcal L)$ preserving rank. Global ranks are integral with minimum positive distance one. Embeddings from an ordinary field with trivial action correspond to field maps into $k$.

### 3. What the roadmap announces

The following distinctions matter when importing a theorem. The roadmap announces completion with the dense universal extension property. A subfield is a closed $G$-stable subsystem. Adjoining a family takes all its $G$-translates, algebraic generation and then closure. To extend an embedding $i$ from a base $\mathcal K$ to a complete target, prescribing $X_a\mapsto Y_a$, test
$$
 r\left(U\cap\prod_{j=1}^m g_jX_{a_j}\right)
 =r\left(i(U)\cap\prod_{j=1}^m g_jY_{a_j}\right)
$$
for **every** finite list with repetitions, every choice of translates and every base subgroup $U$ of the disjoint union arity. This is the stated necessary and sufficient criterion, with uniqueness. For a continuous real family over a subfield in a complete field, the criterion for all translates of the parameter gives a continuous real action on the generated subfield. Marginal ranks alone cannot suffice. Two coincident lines and two distinct lines have the same marginal ranks and their products meet the diagonal in different ranks.

For the Galois results assume completeness. A compact Hausdorff group $H$ acts faithfully by field automorphisms commuting with $G$, with orbit maps continuous in rank distance. The base is exactly the fixed subsystem. Embeddings agreeing on that base differ by a unique $h\in H$, identifying $H$ topologically with the automorphism group over the base, using pointwise convergence.

The general correspondence requires a rich base. For every $n\ge1$ it must contain a unary $Q$ and an allowed graph of an isomorphism $Q^n\to M$, forcing $r(Q)=1/n$. Further, for countable $S$, $g\in G_S$, base $X$ and $\varepsilon>0$, one needs an isomorphism $a:Q\to M$ for a base unary $Q$, with graph in the base over $\Omega\setminus S$ and
$$
 d(a^I(X\cap Q^I),gX)<\varepsilon .
$$
The first requirement already excludes ordinary field systems. Under the roadmap hypotheses closed subgroups and intermediate fields correspond in reverse order. Normal subgroups give exactly Galois intermediate extensions of the base with quotient group. If every displacement of $X$ is at most $\varepsilon$, a base object lies within $2\varepsilon$. A neighbourhood of the identity containing no nontrivial subgroup gives a single generator. Compact Lie intermediate Galois extensions generate in general. Composita have groups closed in the corresponding products.

The roadmap also announces extension after enlarging the target, a largest Galois extension unique up to base isomorphism with no proper Galois extension, and lifting continuous real actions to commute with $H$. Such lifts preserve intermediate fields and differ by a continuous homomorphism to the centre. Every compact Hausdorff group is announced as realisable with a possibly varying rich complete base, using translation and Haar probability. The examples of Chapter 4 do not establish these assertions. In particular applying the approximation theorem to arbitrary permutations would drop both compactness and the base hypotheses.

### 4. Comparison with the four layers

Here **Definition** means `DEFINITION.md`, **Isolation** means `ROOT_ISOLATION.md`, **Frontiers** means `PEELING_AND_FRONTIERS.md`, and **Atlas** means `DEFINITION_PILLAR_INTERSECTION_ATLAS.md`. The comparison uses the stated interfaces and reported traces. No assertion of a common code dependency between the two expositions is needed.

#### Layer 1. Exact realisation and limits of the converse

For integer matrices let $\operatorname{hom}(X,Y)=\{f:f_M(X)\subseteq Y\}$. This is a submodule of the matrix module. Additivity, the identity and composition are immediate. The order given by the identity is inclusion. Put
$$
 P_f(X,Y)=f_!X+Y,\qquad Q_f(X,Y)=X\cap f^*Y .
$$
Testing whether $s$ maps $P_f(X,Y)$ to $Z$ tests $sf$ on $X$ and $s$ on $Y$. Testing whether $s$ maps $Z$ into $Q_f(X,Y)$ tests $s$ into $X$ and $fs$ into $Y$. These are exactly the universal properties of `mapSup` and `infComap` in Definition §3. Exactness on $Q_f$ gives
$$
 r(Q_f)=r(X\cap\ker f_M)+r(f_!X\cap Y).
$$
Consequently $r(P_f)+r(Q_f)=r(X)+r(Y)$ by modularity. Setting $Y=0$ recovers exactness. Taking $f=1$ recovers modularity. The two distances coincide since $2r(X+Y)-r(X)-r(Y)=r(X+Y)-r(X\cap Y)$. Thus a ranked system realises the valued laws and the rank bounds over $\mathbb Z$. With metric completeness it realises the displayed `RankModule` laws over that ring. No unrestricted lattice representation theorem is required.

For a deconstructed field this comparison extends to matrices over its scalar field $k$. Construct their graphs from the fixed scalar graphs using coordinate equations, sums and projections. Intersecting with a domain or codomain and projecting gives allowed images and inverse images. For exactness project the graph restricted to $X$ first to $X$, an isomorphism, then to its image with kernel a copy of the kernel on $X$. Both projections are integer matrices. This proves exactness for the new coefficients as well. The same argument works for any compatible commutative ring of allowed operators. No specified number field embedding follows from the construction.

Conversely on actual powers of an abelian group with actual matrix images and inverse images and top and bottom, closure under $P,Q$ recovers both image operations, intersections and the rank laws. An abstract family of objects and matrix tests does not *specify* such a concrete realisation. One must provide it to reverse this construction. Nor does completeness give the independent tensor law. Take all subgroups over $\mathbb Z/4$ with $r(X)=\log_4|X|$. Finite exact counting gives every rank law, including completeness. The trivial action makes $2M$ independent of itself, yet $r(2M\otimes2M)=1/2\ne1/4$. Conversely the finite slices can have Cauchy sequences with no finite description, as shown in §5.

#### Layer 2. Filtrations, rotations and the gap in symmetry

Definition §3 assigns decreasing left-continuous filtrations with finite second moment. The complete `CatZeroCone` has scaling, a polarisation pairing and doubled-midpoint addition $\dotplus$, with positive homogeneity of the pairing, superadditivity in a sum and the squared norm bound by the two squared norms plus twice the pairing. The filtration construction and its metric estimates are additional mathematics. The bare subgroup lattice has sums and intersections. Neither is defined to be the cone operation.

The `GaussianModel` further requires a monoid action by matrix-compatible isometric embeddings, profiles from finitely supported coefficients, equivariance under local permutations and disjoint-copy rotations with $a,b\ge0$, $a^2+b^2=1$, positive homogeneity, coefficient additivity via $\dotplus$ and squared norm $\log 2$ for the unit binary profile. Smooth renaming does give disjoint copies and isometries of ranked objects. It supplies neither the rotations nor the distinguished filtration. A decisive negative test is $\mathcal L(F)$, whose unary lattice is just zero and top. Every rank-preserving symmetry fixes every unary step. Two disjoint copies of a binary unit profile would therefore give the same $v$. Equal rotation and coefficient additivity would imply $v=(v/\sqrt2)\dotplus(v/\sqrt2)=\sqrt2 v$, contradicting the scale. This tests the required action on that very lattice.

A half-rank binary site has an exact geometric use. Its intersection with a fresh half-rank site has rank $1/4$. Its intersection with itself has rank $1/2$, and with a different slope on the same site has rank zero. Thus overlap minus product can be $0,1/4,-1/4$. The three lines of the binary plane each have dimension one, pairwise meet zero and pairwise sum the plane. This precludes treating them as three disjoint classical events of normalised size $1/2$ in a unit space. The tripod failure of cancellation in Frontiers §1 is a distinct cone example. Neither example gives Gaussian moments, a tensor functional on all integer tensors or the required additive equivariant profile map.

#### Layer 3. Specialisation versus lattices

A `PlaceModule` uses the valued matrix laws and completeness with a base lattice $o$ and integer twists commuting with matrix structure. It has $\pi o\le o$ and valuation $-s|I|$ on $(\pi^s o)^I$. Such values for both signs of $s$ cannot be the bounded rank in one fixed nonempty arity. An integral structure links different spaces by a ray $L_n(S)$ between $\pi^n o^I$ and $o^I$, of value $n(r(S)-|I|)$. It obeys all depth shifts, including the recovery
$$
 (o^I\cap\pi^{-a}L_{a+n+b}(S))+\pi^n o^I=L_n(S)
$$
for nonnegative shifts $a,b$, and respects integral maps laxly. The global family needs the prime-power annihilators on the corresponding quotients and symmetry at every finite prime. Reduction in Chapter 3 exemplifies precisely the direction of the lax inclusion and rank preservation at a residue space. It does not give this compatible tower for an arbitrary deconstructed field.

Here is the actual tower on two rational lines locally at 2. For the saturated lines with slopes $0,2$ take the integral span of the primitive vector plus $2^n\mathbb Z_2^2$. Each residue image has $2^n$ elements. Their intersection modulo $2^n$ has two elements for $n\ge1$, since $2x=0$ there. Thus their lengths of intersection stay one while the two lengths grow like $n$. The second projection of the slope-two line has index two at every positive depth. This separates a shallow coincidence from equality. Likewise the index for the scalar $18$ is $\min(n,1)$ at 2 and $\min(n,2)$ at 3. The matrices $5I_2$ and $\left(\begin{smallmatrix}3&-4\\4&3\end{smallmatrix}\right)$ both have determinant 25 and Gram matrix $25I_2$. The latter has a unit entry at 5, giving elementary exponents $(0,2)$ against $(1,1)$. The lengths differ at depth one and agree at depth two. Determinants, Euclidean lengths and a single saturation check all discard information required by the comparison in Frontiers.

#### Layer 4. What still has to be supplied

The `AdelicModel` adds the following to the Gaussian and lattice inputs of Definition §3.

* Density of the specified matrix-generated definable steps in each arity. A subgroup system generated by named elements only gives finite dependence before taking closure. The completion theorem concerns its own image. It does not identify the designated steps.
* For $r\ge0$, squared truncation error at most $\exp(2^{17}\|F(x)\|^2+5-r)$. Neither countable support nor metric completeness gives that rate.
* With $V(\xi,a)$ the depth-one lattice of the step for coefficients $\xi$ at $a$, one needs
  $$
  V(\xi,a)\cap V(\eta,b)\le V(\xi+\eta,a+b)\le V(\xi,a)+V(\eta,b).
  $$
  This condition supports coefficient addition in the residue fibre. It is stronger than the implication on integral maps in a specialisation.
* One direct-sum additive height $\eta$ invariant under local permutations must satisfy, for definable $X$, integral $t$, every finite place set $s$ and depth $n$,
  $$
  \eta(X\cap\ker t)+\sum_{\mathfrak p\in s}
   \frac{\log N\mathfrak p}{[K:\mathbb Q]}I_{\mathfrak p,n}(t,X)
  \le\eta(X)+\sum_j\log(1+\sum_i\operatorname{house}(t_{ji})).
  $$
  A separate unit allowance for each of two unit costs would accept both individually and fail the joint inequality. Invariance of rank under the full permutation group does not manufacture the height or extend its specified invariance to rotations.

Definition §4 reports a route via a non-tree functional, curvature with tensor Liouville bounds, limiting global and local log volumes, separation and averaging. Its degree uses a kernel height plus index less source height and denominator cost. The supremum over row boxes and integral relative to zero give a height. Local Rees pairings lie between the original and reduced pairings. The slope comparison adds a local correction to the box degree and needs **the same maps** in both estimates. A row incurs a radius allowance and an additive unit. The pencil calculation needs marked discs, basis conversion and Rees conditions at every required order. The smoothed product estimate changes a Lipschitz budget $a$ to $a+2G$ and the meet and join estimate changes $a,b$ to $a+b+3G$ with signed local difference $T(x)+T(y)-T(x\sqcap y)-T(x\sqcup y)$. None of these signs, costs or choices is determined by rank. A metric loss computed below is not that signed difference.

**What the reported traces establish.** Isolation §§1 to 4 reports 490 common local imports across six targets, with 33 seed modules and none in the downstream zeta, Witt or Vojta folders. It reports two explicit calls to the existence result. The prime comparison leads to the three traced Riemann declarations. The height scales lead to the two traced rational radical declarations. The older construction with twisted lattices and iterated theta lifts is separate. Characteristic $p$ spectral measure on the multiplicative digit circle enters through a fibre. The Lipschitz height import closure excludes the spectral theorem. The two strands meet at the full norm criterion. The arithmetic input gives extra contact at Frobenius-related digits on one route, Teichmüller scaling and jet vanishing on the other. The prime estimate retains an error term. Imports of both callers by the optimal-subvariety argument do not constitute a full proof trace.

Atlas §§1 to 7 and 9 record the additional requirements. A nonzero short velocity uses a product formula. Zero detection needs the Mellin factor and a separate positivity test for poles. Higher-dimensional tangent frames need independent directions and a rank-one polar part. Orbit counts require distinct conjugate images. Adjacent flag inventories use modular rank but need a prescribed order and nonnegative prefixes. A constrained Schur complement needs the correct negative block and a uniform margin. Numerical equivalence on a realised image needs complementary tests actually available in the image. No graph recovery theorem supplies these data. In particular, independent *names* do not ensure linear independence of a chosen frame or complementary tests for a quotient.

This locates the scope of the four proposals in Frontiers §3. A four-point metric violation alone lacks multiplicativity and restriction monotonicity. Site independence gives no new count of the two-centre Witt equations. Under the product-stable level lower bound the mean estimate still sums harmonically, and improving an additive constant in an exponent cannot remove a tower. A new arithmetic base would need a positive local index and an improved slope comparison. The fourth direction, transferring identities on explicit domains, is precisely where the following results apply.

### 5. Quantitative strengthening with the missing comparison visible

Atlas §8 calls cofinal detection P1, the lower bound P2, the upper comparison P3 and eventual strict separation P4. In a weighted formulation one often groups the collector with detection, calls its lower constant the gap and uses error control to obtain separation. We keep the four requirements explicit. All inequalities below use one collector on the same pair at the same scale. We prove the refinements here.

#### A. Exact loss in joint contraction

For $u=(X,Y)$, $v=(X',Y')$ write $D(u,v)=d(X,X')+d(Y,Y')$, $u\wedge v=(X\cap X',Y\cap Y')$ and $T_f=(P_f,Q_f)$. Define
$$
 \delta_f(u,v)=r(P_fu\cap P_fv)-r(P_f(u\wedge v)).
$$
It is nonnegative by inclusion. The second output preserves meets exactly because inverse image commutes with intersection. Expand the metric of both outputs, use conservation at $u,v,u\wedge v$ and cancel the second meet. This gives the identity
$$
 D(T_fu,T_fv)+2\delta_f(u,v)=D(u,v).
$$
It sharpens the joint contraction of Definition §4 by an observable slack and gives its equality criterion by strictness. In the special case $Y=Y'=0$ the image alone loses
$$
 d(X\cap K,X'\cap K)+2\{r(f_!X\cap f_!X')-r(f_!(X\cap X'))\},\quad K=\ker f_M .
$$
For $f(x,y)=x$ on the rational plane take $X=\mathbb Q(1,0)$ and $X'=\mathbb Q(1,1)$. Both kernel terms vanish, both images coincide and the input distance two is lost entirely to the excess intersection. Along any composable chain the successive excesses telescope with factor two. This counts the loss even when each marginal rank appears unchanged.

Similarly for any specialisation $s$,
$$
 d(X,Y)-d(sX,sY)=2\{r'(sX\cap sY)-r(X\cap Y)\}.
$$
The right side is an exact penalty for using the specialised distance in a lower bound. For the two rational lines of §4 at depth one it equals two. With weight three the missing charge is six. Thus one cannot drop this term by appealing to rank preservation. Embeddings make it zero.

#### B. An exact distance formula from fresh variables

Suppose $X,Y\in\mathcal L_I$ share a countable witness $S$, and $Z\in\mathcal L_J$ has a witness disjoint from $S$. By equivariance $X\cap Y$ is also $S$-smooth. The grid test gives
$$
 (X\otimes Z)\cap(Y\otimes Z)=(X\cap Y)\otimes Z.
$$
Apply independent multiplication three times to obtain
$$
 d(X\otimes Z,Y\otimes Z)=r(Z)d(X,Y).
$$
This replaces the arity bound by the exact factor, with reflection of equality when $r(Z)>0$. Such probes can always be moved off a given countable family of witnesses. There is no requirement that the probes be independent from one another. The identity also holds for the two outputs together by adding distances. A second improvement follows by replacing one factor at a time through an intermediate grid. With $X,Y$ on one side independent from $Z,W$ on the other, the distance from $X\otimes Z$ to $Y\otimes W$ is at most
$$
 \min\{r(Z)d(X,Y)+r(Y)d(Z,W),\ r(W)d(X,Y)+r(X)d(Z,W)\}.
$$
Only the three required pairs on a chosen path need be independent. On a repeated binary site the first formula can fail in either direction. Probe $X_s(0)$ against zero with itself or with $X_s(1)$. The results are $1/2$ and $0$ respectively against the predicted $1/4$.

#### C. A common quantitative bound

Let $d_*$ be the original distance, either a single rank distance or the sum on a pair. At scale $n$ approximate both inputs with total error at most $t_n$ in that metric. At each of finitely many places $i$ apply a chain of the preceding matrix or specialisation operations, using sums of distances for paired inputs. Record its exact total loss $L_{in}$ by A. Probe each resulting component with the same fresh $Z_{in}$ as in B, then sum the component distances with weight $w_{in}\ge0$. Call the resulting collector $E_n$ and put
$$
 c_n=\sum_i w_{in}r(Z_{in}),\qquad
 \ell_n=\sum_i w_{in}r(Z_{in})L_{in}.
$$
If $\widehat d_n$ is the common approximating distance, A and B give
$$
 E_n+\ell_n=c_n\widehat d_n,\qquad
 E_n\ge c_n(d_*-t_n)-\ell_n .
$$
This furnishes detection and a lower estimate whenever the right side is positive. Suppose the additional comparison on this collector is $E_n\le b_n d_*+e_n$ with $b_n,e_n\ge0$ at positive records. It also holds at zero. For $c_n>b_n$ we obtain
$$
 d_*\le\frac{e_n+\ell_n+c_n t_n}{c_n-b_n}.
$$
Upper bounds for losses suffice. Any subsequence with this ratio tending to zero forces equality. For simultaneous tests on clusters with a common distance bound, take the infimum over successful tests for each pair, then the supremum over the pairs. For a uniform conclusion the error control must be uniform or the limit argument applied separately to each fixed pair. Tightening the loss, approximation error or upper budget cannot worsen the estimate at fixed positive gap. Increasing $c_n$ at fixed $b_n,e_n,\ell_n,t_n$ gives a nonincreasing bound since it is $t_n+(e_n+\ell_n+b_nt_n)/(c_n-b_n)$. The bound is constant in $c_n$ if $e_n+\ell_n+b_nt_n=0$ and strictly decreasing otherwise. A change of weights also changes the collector and may change the losses and budget. Monotonicity with those quantities fixed does not license reusing an old comparison.

**Exact thresholds.** For two fresh half-rank probes with weights $1,2$, $c=3/2$. The half-rank example against zero gives $E=3/4$. On a common binary support of size $m$ every positive distance is at least $2^{-m}$ by integer dimension. Thus with two sites and exact observations the minimum charge is $3/8$, attained by the intersection of two half-rank conditions on different sites against zero. Taking $b=1/2$ and $e=1/4$ attains the distance bound $1/4$. Any smaller $e$ forces equality in this two-site test. For growing supports the sufficient condition is that the displayed bound be strictly below the appropriate quantum for the original inputs. If only the approximants have bounded support, apply the quantum to $\widehat d_n$ and keep the approximation error. Global sections enjoy the stronger unit quantum.

There is a concrete limit obstruction. On distinct binary sites permit free function values exactly on assignments whose first present site among the first $m$ occurs at an even index, imposing zero elsewhere. These are nested slice subgroups. Their ranks are $\sum_{2j\le m,\,j\ge1}2^{-2j}$, by counting permitted coordinates. Nestedness makes the sequence Cauchy. Its limiting rank $1/3$ cannot occur at any finite binary support. Conversely the intersections of $m$ distinct half-rank zero-slope conditions have distance $2^{-m}$ from zero. Thus neither smooth completion nor an increasing number of sites gives a positive uniform floor.

**Failure tests.** Zero weights erase detection. A complementary probe on a reused site erases the lower bound despite positive nominal rank. A forgotten specialisation loss hides the rational pair of A. For a missing upper comparison take actual cost $3/4$ and announce a budget $1/2$ with no estimate. The distinct half-rank pair persists. At budget $3/8$ the two-site minimum survives equality, so strict separation is essential. More abstractly ranks active only on even scales and strict margins only on odd scales never meet. These examples retain the need for P3 and for synchronisation in Atlas §8. The new contribution is exact calibration of the other terms for the stated operations, without an arithmetic existence claim.

## Part II. What the two relation operations force

### 6. The statement and its quantifiers

Work in ZFC. The assertion to compare with $I_1$ is **existence of some** nonempty transitive set $D$ closed under Kuratowski pairing, with an actor as below. For each such $D$ the forward implication holds. In the reverse implication we construct a carrier. There is no universal assertion that every $D$ works. The statement examined here is the supplied transcription.

Put $A=\mathcal P(D)$, $M(x,y)\iff x\in y$, $I(x,y)\iff x=y$, $U=A^2$, $0=\varnothing$ and $d_a=\{(a,a)\}$. A bar means complement in the square and $R^\smile(x,y)=R(y,x)$. Write
$$
 R\downarrow S=\overline{R\cup S},\qquad
 (R;S)(x,z)\iff\exists y\in A\ (R(x,y)\land S(y,z)).
$$
Let $\mathcal R$ consist of the evaluations of finite terms in $M,M^\smile,d_a$ using these two operations. Induction and closure show this is exactly the least family specified. Equal evaluations are one relation. An actor preserves both operations into all relations on $A$, fixes $M$ and differs somewhere from the inclusion. We also use the same deductions for the inclusion itself.

**Theorem.** Such an actor exists for some $D$ if and only if there is a nontrivial elementary self-embedding of $(V_{\lambda+1},\in)$ for some $\lambda$ as in $I_1$. In fact for a given admissible $D$ the homomorphisms fixing $M$ correspond bijectively to elementary self-embeddings of $(A,\in)$, including the identities. A nontrivial one forces $|D|$ to be the supremum of a critical sequence. Neither the form $D=V_\lambda$ nor a cardinal arithmetic assumption on $D$ enters the proof. The claim about the *literal* pair closure requires a qualification in §11.

### 7. Identity before converse

Transitivity gives $D\subseteq A$. Every actual member of any $y\in A$ therefore occurs as a row index. Thus $M$ separates columns. This hypothesis alone suffices for the next algebraic argument.

* $\bar R=R\downarrow R$, $R\cup S=\overline{R\downarrow S}$, $R\cap S=\bar R\downarrow\bar S$, $0=M\downarrow\bar M$, $U=\bar0$. All these constructions transfer, as do inclusions tested by intersection.
* $(M^\smile;\bar M)(x,y)$ witnesses a member of $x$ missing from $y$. Its complement is $x\subseteq y$. The other failure test is $\overline{M^\smile};M$. Hence
  $$
  I=(M^\smile;\bar M)\downarrow(\overline{M^\smile};M).
  $$
  In particular $I$ is in the domain. This calculation by itself says nothing about the value assigned to $M^\smile$.
* Set $E=J(I)$. Apply the right identity equations to $M,\bar M,U$. We get $M;E=M$, $\bar M;E=\bar M$ and $U;E=U$. If $E(y,z)$ then, for each $x$, both the truth and the falsity of $M(x,y)$ imply the corresponding value at $(x,z)$. The columns agree, so $y=z$. For each $z$, $(U;E)(z,z)$ supplies a predecessor, necessarily $z$. Thus $E=I$.
* Transposing a term exchanges the two base matrices, fixes each $d_a$, commutes with NOR and reverses the factors of composition. Thus $R^\smile$ is available for every $R$. Its characterisation by
  $$
  I\cap(R^\smile;\bar R)=0,\qquad I\cap(\overline{R^\smile};R)=0
  $$
  transfers. Substituting an unknown $T$ for the converse in these equations tests $T(x,y)\Rightarrow R(y,x)$ and $R(y,x)\Rightarrow T(x,y)$, respectively, by taking the diagonal at $x$. Hence $J(R^\smile)=J(R)^\smile$, including $J(M^\smile)=M^\smile$. This avoids any assumption that the image is closed under arbitrary tests.

Why does column separation matter in this argument? On an infinite set take a surjection $p$ with a repeated fibre, for instance $p(n)=\lfloor n/2\rfloor$ on the natural numbers. Pullback by $p\times p$ preserves Boolean operations and composition, since intermediate witnesses lift. It fixes the empty matrix, $0$ and $U$, but takes $I$ to the kernel equivalence of $p$. This example uses the full domain and an unseparated base. It disproves an inference from the constant and unit equations alone. A proper subidentity could never satisfy $U;E=U$.

**Point recovery.** For any nonempty $R$, $U;R;U=U$, so its image is nonempty. Applying this to Boolean differences proves reflection of inclusion and injectivity. Now $d_a\subseteq I$ and $d_a;U;d_a=d_a$. The image is a nonempty subdiagonal on some set $B$. Its sandwich is $B\times B$, forcing $|B|=1$. Write $J(d_a)=d_{j(a)}$. Distinct inputs have disjoint images, so $j$ is injective. The singleton diagonals are transported, with no requirement of pointwise fixation or exhaustion. In fact
$$
 R(a,b)\iff J(R)(j(a),j(b))
$$
by testing $d_a;R;d_b$ for nonemptiness. All generators now have images in $\mathcal R$, so the whole image lies there. If $j$ fixes every point, induction on terms gives $J$ equal to inclusion.

### 8. Finite terms can bind arbitrarily many variables

Binary composition alone is not an unrestricted first-order quantifier calculus on arbitrary structures. Here the needed coding is internal. We give terms for **total projections** on $A$ whose joint map is onto $A^2$. They need no extra parameters, even when $D$ contains very few ordinals.

If $x,y\in D$, transitivity applied to $\langle x,y\rangle=\{\{x\},\{x,y\}\}$ gives $\{x\},\{x,y\}\in D$. Also $\varnothing\in D$ by foundation and transitivity. The iterated singleton chain already makes $D$ infinite. For a set in $A$ to have a member is exactly to lie in the range of $M$. Define the following fixed terms, writing $e=\varnothing$.
$$
 d_e= I\cap\overline{U;M},\qquad C=U;d_e,\qquad
 S=M\cap\overline{\bar I;M},\qquad
 B=M\cap(C;M)\cap\overline{(\bar I\cap\bar C);M}.
$$
$C(x,z)$ says $z=e$. $S(x,y)$ requires $x\in y$ and no other member, and $B(x,y)$ requires $x,e\in y$ and no member outside $\{x,e\}$. Their domains are exactly $D$. Thus $F_0=S$ and $F_1=S;B$ have values $f_0(x)=\{x\}$ and $f_1(x)=\{\{x\},e\}$ in $D$ for $x\in D$. Both are injections. Their ranges are disjoint by cardinality.

For $i=0,1$ put $H_i=F_i;M$ and
$$
 P_i=(H_i^\smile;\bar M)\downarrow(\overline{H_i^\smile};M).
$$
$P_i(c,y)$ says exactly that $y=\{x\in D:f_i(x)\in c\}$. For $x\in A\setminus D$ both membership tests are false. This proves totality and uniqueness on every $c\in A$. Given $a,b\subseteq D$, the code $c=f_0[a]\cup f_1[b]$ has outputs $(a,b)$. The code need not be unique. The two projections and all their composites are fixed by §7. Either projection can serve as the head if the other is used consistently as the tail. The pair code lives in $A$ even for arguments whose Kuratowski pair would be outside $A$.

Start the empty environment with any $c\in A$. Extend by using $P_0$ to retrieve the old environment and $P_1$ for the new variable. With $k$ variables the coordinate terms are $Q_i=P_0^{\,k-i};P_1$ for $1\le i\le k$, with zeroth power $I$. All tuples have codes. A constant $a$ can be read by the constant function relation $U;d_a$. For each formula form a relation $T_\phi(c,z)$ independent of the second argument. The clauses are

1. For an atomic test $R(x_i,x_j)$, use $(I\cap(Q_i;R;Q_j^\smile));U$, with $R=M$ or $I$ and the corresponding constant functions when needed.
2. Use Boolean operations for the connectives.
3. For an existential quantifier on a new last variable use $P_0^\smile;T_\psi$. For each *given* old code, all extensions occur by joint surjectivity. Renaming bound variables prevents capture.

Induction gives precisely ordinary satisfaction. For a sentence with parameters the resulting relation is either $U$ or $0$. Applying $J$ replaces each parameter by $j(a)$ and fixes both truth values. Thus $j:(A,\in)\to(A,\in)$ is elementary. The proof also works for additional binary predicates $R$ with their converses available, carrying each predicate to $J(R)$. This stronger version matters in §12.

Conversely the evaluation of each finite term has a first-order definition with finitely many parameters. Translate composition by an existential quantifier. If two terms agree, their universally quantified equivalence transfers by elementarity. Substituting $j(a)$ for each parameter therefore gives a well-defined homomorphism, inverse to point recovery. In particular this is distinct from taking direct image of all edges under $j\times j$, which would send $U$ to a smaller square for a proper embedding.

### 9. From a powerset to hereditary size

Put $\theta=|D|$ and $H=H_{\theta^+}=\{x:|\operatorname{tc}(\{x\})|\le\theta\}$, where $\operatorname{tc}$ denotes transitive closure. All members of $A$ belong to $H$. One must avoid assuming that $A$ itself belongs to $H$. The following interpretation controls the size of each code separately.

Inside $(A,\in)$ the formula $\exists y\ (x\in y)$ picks out $D$ and the unique set with those members is $D\in A$. All subsets of $D$ are available. Ordered pairs of elements of $D$ and their finite nestings are elements of $D$ with the usual absolute set definitions. Hence a binary relation on any subset of $D$ can be named by a single element of $A$.

Use triples $(V,E,r)$ with $r\in V\subseteq D$, $E\subseteq V^2$ coded as above, edges from member to container. Require the following first-order conditions in $A$.

* Different vertices have different predecessor sets.
* Each nonempty subset of $V$ has an $E$-minimal vertex.
* No proper predecessor-closed subset of $V$ contains $r$.

These are actual extensionality, well-foundedness and generation by the root, since every subset quantified over is present. Equality of codes means existence of a root-preserving graph isomorphism. Membership means isomorphism to the restriction below some immediate predecessor of the other root, using the smallest predecessor-closed set containing that predecessor. All maps and restrictions in these tests have codes. By well-founded recursion $c(v)=\{c(u):uEv\}$ defines the transitive collapse. Extensionality gives injectivity by induction. The value at the root has hereditary size at most $\theta$. Conversely copy the membership graph of $\operatorname{tc}(\{x\})$ onto a subset of $D$ for any $x\in H$. Uniqueness of collapse identifies the code tests with actual equality and membership. Translating formulas by restricting quantifiers to triples now proves that applying $j$ to their components induces an elementary $k:H\to H$.

**Check on old points.** There is a uniform code for each $a\subseteq D$. Give every $x\in D$ the vertex $\{x\}$, with membership edges between these vertices following membership between their labels, and use the separate root $\varnothing$ with predecessors $\{x\}$ for $x\in a$. Restrict to the predecessor closure of the root. Descendant vertices collapse to their labels $x$ and the root to $a$. No descendant can be labelled $a$, by foundation, even when $a\in D$. Thus extensionality holds after restriction. This description in $A$ uses only $a$ as parameter. Consequently $k(a)=j(a)$ and $k$ is nontrivial. In particular $k(D)=D$. Conversely an elementary $k$ on $H$ fixing $D$ restricts by relativisation to $x\subseteq D$. If that restriction is the identity, all the codes are fixed and collapse inside $H$ gives $k$ equal to the identity. Collapse maps here have hereditary size at most $\theta$.

### 10. Where the rank comes from

The ordinals in $H$ are precisely those below $\theta^+$. All maps between ordinals there have hereditary size at most $\theta$. Thus $H$ computes their cardinalities correctly and $\theta$, its largest cardinal, is fixed by $k$. If all ordinals below $\theta$ were fixed, then for any nonempty $x\in H$ a surjection $f:\theta\to x$ belongs to $H$. Evaluating $k(f)$ at the fixed arguments gives $k(x)=k[x]$. Foundation induction would fix all $x$. Therefore the least moved ordinal $\kappa$ exists and $\kappa<\theta$. Ordinal order gives $k(\kappa)>\kappa$. Finite ordinals and $\omega$ are fixed, ruling out countable $D$ already. A finite nonempty $D$ cannot satisfy the closure assumptions by §8.

Here are the size arguments that must precede any use of a cumulative rank.

1. A surjection from a smaller ordinal onto $\kappa$ would still have only values below $\kappa$ after applying $k$, yet would have to cover $k(\kappa)$. A cofinal map from a smaller ordinal gives the same contradiction to cofinality. Hence $\kappa$ is an uncountable regular cardinal.
2. For $\alpha<\kappa$, every subset of $\alpha$ is fixed pointwise and as a set, by the membership test on each ordinal below $\alpha$. If $2^{|\alpha|}\ge\kappa$, take an injection $f$ with domain $\kappa$ and values subsets of $\alpha$. This single graph is in $H$ even if the full power set as an object is unavailable. Then $b=k(f)(\kappa)\subseteq\alpha$ is fixed. Reflecting the statement that $b$ occurs in the range yields $f(\xi)=b$ for some $\xi<\kappa$. Now $k(f)(\xi)=b=k(f)(\kappa)$, impossible. This proves the strong limit property.
3. These tests are first-order in $H$ using individual graphs. They are absolute for cardinals at most $\theta$, since counterexample graphs have hereditary size at most $\theta$. Thus $\kappa_n=k^n(\kappa)$ are strictly increasing strongly inaccessible cardinals below $\theta$. Their sequence belongs to $H$. Its supremum $\lambda\le\theta$ is fixed, since applying $k$ shifts the sequence by one and fixes $\omega$. It is a cardinal of cofinality $\omega$ and a strong limit.
4. For each $\kappa_n$, induction gives $|V_\alpha|<\kappa_n$ for $\alpha<\kappa_n$ by regularity at limits and the strong limit property at successors. Thus $|V_{\kappa_n}|=\kappa_n$ and $|V_\lambda|=\lambda$. The hierarchy through $V_\lambda$ has a graph in $H$ and all subsets needed at its successor stages belong to $H$. Hence $k(V_\lambda)=V_\lambda$. Relativise formulas in $H$ to the definable domain $x\subseteq V_\lambda$. Every such subset is in $H$. This gives a genuine elementary self-embedding of $V_{\lambda+1}$ moving $\kappa$, without needing $V_{\lambda+1}\in H$.

**Sharp size.** In fact $\lambda=\theta$. Suppose $\delta=\lambda^+\le\theta$. Then $k(\delta)=\delta$. All subsets of $\delta$, all relevant maps and partitions of length at most $\delta$ into subsets of $\delta$ are individually in $H$. Club and stationary tests on $\delta$ are absolute. Let $S$ be the ordinals below $\delta$ of cofinality $\omega$. This set meets every closed unbounded set by taking the limit of a strictly increasing countable sequence in it.

For completeness, partition $S$ into $\kappa$ stationary sets. For each $\lambda\le\beta<\delta$ fix a bijection $b_\beta:\lambda\to\beta$. For each $\xi<\delta$ and $\beta\in S$ above $\max(\lambda,\xi)$ sort $\beta$ by the unique index $i<\lambda$ with $b_\beta(i)=\xi$. Some cell is stationary for each $\xi$, since an intersection of fewer than $\delta$ clubs is club. Indeed for unboundedness one may repeatedly take the supremum of points chosen higher in each club, then take the countable limit, using regularity. Some common index works for $\delta$ many $\xi$, by regularity again. The cells at that index are disjoint. Keep $\kappa$ of them and put the remainder in the first.

Write this partition as $(S_i)_{i<\kappa}$ and its image as $(T_i)_{i<k(\kappa)}$. The set of $\beta<\delta$ with $k[\beta]\subseteq\beta$ contains a club, by iterating the bound on images below an ordinal and taking limits. Choose such a $\beta\in T_\kappa$. A countable cofinal sequence in $\beta$ belongs to $H$, so $k(\beta)=\beta$ by continuity there and $k(\xi)\ge\xi$. But $\beta\in S_i$ for some $i<\kappa$, whence $\beta\in T_i$, contradicting disjointness. This size argument is additional to the implication to $I_1$.

### 11. The reverse direction and the least transitive carrier

Use the usual $I_1$ convention with $\lambda$ the supremum of the critical sequence of $h:V_{\lambda+1}\to V_{\lambda+1}$. See [Dimonte and Friedman on rank embeddings](https://users.dimi.uniud.it/~vincenzo.dimonte/Dimonte_Friedman.pdf#page=3) for the convention and the upper bound on the height. In particular $\lambda$ is a fixed infinite limit cardinal. The regularity and strong limit tests on the critical point and its finite iterates also work directly below this limit, since their graphs have rank below $\lambda$.

There are two readings of the proposed small carrier.

* The union of the finite stages starting with all ordinals below $\lambda$ and adding only $\langle x,y\rangle$ fails transitivity. Indeed $\langle 2,2\rangle=\{\{2\}\}$ enters, while $\{2\}$ is neither an ordinal nor a Kuratowski pair. A singleton which is an ordered pair has the form $\{\{u\}\}$, and $2$ is not a singleton. This construction fails the setup. Its definability still allows term substitution, but that alone cannot repair transitivity.
* The least **transitive** such closure is obtained from $D_0=\lambda$ by
  $$
    D_{n+1}=D_n\cup\{\{x,y\}:x,y\in D_n\},\qquad D=\bigcup_{n<\omega}D_n.
  $$
  Allow repeats. Each stage is transitive. Two more stages supply the Kuratowski pair of any two elements of a common stage. Conversely §8 forces every stage into every transitive pair-closed superset of $\lambda$. Each stage has cardinality $\lambda$, so $|D|=\lambda$. This is inclusion minimality among transitive pair-closed sets containing every ordinal below the chosen bound.

Every element constructed has rank below $\lambda$, since only finitely many steps are used on any finite list of initial ordinals. Thus $D\subseteq V_\lambda$ and $D\in V_{\lambda+1}$. To verify invariance internally, define $D$ by membership in some finite derivation starting from ordinals below $\lambda$, or as the least transitive pair-closed **subset** of $V_\lambda$ containing them. The second definition quantifies only over subsets available in $V_{\lambda+1}$. Here $V_\lambda$ itself is definable as the unique set whose members are exactly the objects having a singleton in this domain. One should avoid requiring a sequence of rank-$\lambda$ stages to belong to this domain. Uniqueness gives $h(D)=D$.

Relativise to $x\subseteq D$ inside $V_{\lambda+1}$. This recovers exactly $A$ as a definable domain, whether or not it is an element there. The restriction moves the critical ordinal, a subset of $D$. Use §8 to obtain $J$. This is substitution on definitions of finite terms. It does not require the square $A^2$ or the evaluated binary relations to belong to the rank. Even the literal first closure is definable by finite derivations and allows this substitution argument. Only the second supplies the desired admissible carrier among the two readings.

### 12. Why the full square of relations is too large

A subtlety is that an actor on **all** relations could in principle restrict to the identity on $\mathcal R$. Point recovery rules this out. If $j$ is the identity then the edge test of §7 fixes every relation in the full domain. Thus a nontrivial full actor still gives the $k,\kappa,\lambda$ of §§9 and 10.

We give the obstruction with sequences to make the only colouring input transparent. It is the mechanism of the [Erdős and Hajnal theorem and Kunen argument, Theorem 1.11 and following](https://math.bu.edu/people/aki/d.pdf#page=10). Here a direct construction suffices.

Since $\lambda$ is strong limit of cofinality $\omega$, $\lambda^\omega=2^\lambda$. Indeed a subset of $\lambda$ is coded by its intersections with $\kappa_n$, each with fewer than $\lambda$ possibilities. The reverse bound follows by coding graphs. In ZFC enumerate all pairs $(X,\xi)$ with $X\subseteq\lambda$, $|X|=\lambda$, $\xi<\lambda$ in at most $2^\lambda$ steps, indexed by an initial ordinal. At each step choose a fresh sequence in $\!{}^\omega X$ and give it colour $\xi$. Fewer than $2^\lambda$ have been used and $|{}^\omega X|=2^\lambda$. Give remaining sequences colour zero. This defines a function $f:{}^\omega\lambda\to\lambda$ taking every colour on the sequences from every subset of full size.

The graph can be an **external predicate** on $H$. Pull it back to a binary relation on $A$ by decoding a triple for each argument with the projections of §8, declaring false on malformed codes. The full algebra contains this relation and its transpose. The expanded formula translation transfers validity of codes, invariance under changing representatives, functionality, totality and the colouring property. In detail, these are first-order assertions about the predicate on codes, with all sequence, subset and bijection variables ranging over $H$ by §9. Every triple can be packed, and decoding commutes with $j$. Thus the image predicate descends to a function $f'$ satisfying
$$
 f'(k(s))=k(f(s)),
$$
with the same colouring property since $k(\lambda)=\lambda$. No quantifier over all predicates and no assumption $f\in H$ is used.

Take $X=k[\lambda]$. It belongs to $H$, has size $\lambda$ and omits $\kappa$. Every sequence in $\!{}^\omega X$ equals $k(s)$ for its coordinatewise preimage sequence $s\in H$, because $k$ fixes every natural number and $\omega$. Thus all its colours under $f'$ lie in $X$, a contradiction. Already adjoining this predicate and its converse suffices. This is a ZFC obstruction. The equivalence for the finite terms does not prove the consistency of $I_1$.

### 13. The finite search and what it proves

Here $n=|A|$ counts vertices of a test graph, independently of the set-theoretic closure conditions on $D$. On a finite square every cell is $d_a;U;d_b$. Finite unions yield the full relation algebra. A unital Boolean homomorphism on it is inverse image under a function $q:A^2\to A^2$, because the images of individual cells partition the square. This argument even permits some empty parts.

For each $a$ the row $\{a\}\times A$ satisfies $R;U=R$. The image is therefore a union of rows. Similarly the images of columns are unions of columns. Thus $q(x,y)=(p(x),t(y))$. Composing column $a$ with row $b$ gives $U$ for $a=b$ and $0$ otherwise. After transfer, some $z$ has $t(z)=a,p(z)=b$ exactly when $a=b$. Hence $p=t$ is surjective and therefore a permutation. Conversely every such simultaneous permutation works. Fixing $M$ is exactly the automorphism condition. For well-founded extensional finite graphs every automorphism is trivial by induction on predecessor height. On two vertices with just the two opposite off-diagonal edges, columns are distinct and the swap works. It moves both singleton diagonals and fixes the identity and converse. **Extensional alone does not imply rigidity.**

There is an exhaustive count without visiting every graph as a separate bit string. Encode columns by an injection $c:A\to\mathcal P(A)$. For a fixed permutation $p$, the condition is $c(px)=p[c(x)]$. A vertex cycle of length $l$ requires a distinct power-set cycle of exactly that length, with $l$ possible phases. If there are $a_l$ vertex cycles and $b_l$ subset cycles, the number of compatible labelled matrices is
$$
 \prod_l (b_l)_{a_l} l^{a_l},
$$
with falling factorial zero for a shortage. The identity contribution is $(2^n)_n$. Summing counts pairs of a graph and a preserving map, so graphs with symmetries contribute more than once. Every counted map commutes with the diagonal and converse by the structural classification. The executable supplements the counting proof with small direct tests. No sampling at size six, unbounded extrapolation or inference to large cardinal existence is involved.

The two counts of labelled graphs and of preserving pairs agree between the direct cycle enumeration and the independent period calculation.

| Vertices | Distinct-column graphs | Preserving pairs including identity | Pairs with a moving map | Well-founded classes |
|---:|---:|---:|---:|---:|
| 1 | 2 | 2 | 0 | 1 |
| 2 | 12 | 14 | 2 | 1 |
| 3 | 336 | 396 | 60 | 2 |
| 4 | 43,680 | 47,184 | 3,504 | 9 |
| 5 | 24,165,120 | 24,797,520 | 632,400 | 88 |
| 6 | 53,981,544,960 | 54,429,116,400 | 447,571,440 | 1,802 |

For the last column use the primary enumeration. The recursive code of a vertex in a well-founded extensional graph is the sum of $2^{\text{code of predecessor}}$ over its predecessors. Induction shows codes distinct, and each predecessor has smaller code. Sorting by these codes gives strictly increasing column masks using only earlier vertices, since comparison depends on the largest differing predecessor. Conversely these triangular masks give exactly that order by induction. This gives one representative per class. All labelled distinct-column matrices through four vertices are also tested directly. At two vertices all 256 Boolean maps are checked against all 256 operand pairs. Without composition, exchanging cells $(0,0)$ and $(1,0)$ preserves NOR and fixes the single edge $(0,1)$ but moves both the identity and the transpose of the base. This illustrates the need for the second operation.

## Part III. The exact comparison and its stopping point

### 14. Finite parameters, smoothness and defect control

There is a genuine common rule. Under any group of bijections preserving the base relation, the labels in a term are a finite witness for invariance. NOR preserves invariance, and a bijection transports the middle witness of composition in both directions. Equivariant maps preserve pointwise-stabiliser witnesses and equivariant injections reflect them. Exactly this union-of-witnesses argument works on finite stages of a subgroup system. For more general smooth sets finite unions of countable witnesses stay countable. The formal support results implement the implication for arbitrary specified witnesses and its finite-list case.

There is also an exact description peculiar to the powerset carrier. The generated algebra consists of **all binary relations first-order definable with finitely many parameters** in $(A,\in)$. One inclusion is the term translation of §8. For the converse take two free variables with coordinate maps $Q_1,Q_2$ and truth row $T_\phi$. Then $Q_1^\smile;(I\cap T_\phi);Q_2$ gives exactly the desired relation, since every pair has an environment. Arbitrary parameters can name infinite sets. A finite term can even give the universal relation.

**NO_FORCED_LINK.** There is no identification of these finite definitions with the stabiliser test, or with quantitative tail control, on the stated data.

* The membership structure is transitive, well-founded and extensional. A bijective automorphism fixes every point by membership induction. Therefore every binary relation is invariant with empty support under its automorphism group. There are only $|A|$ finite terms with parameters, exactly that many evaluations by the point diagonals, and $2^{|A|}$ binary relations. In particular even the obstructing predicate of §12 passes the invariance test. The full symmetric group on the names in Chapter 5 is different data.
* A nontrivial recovered embedding cannot be onto, by the same induction. Hence the union of the images of all point diagonals is strictly smaller than $I=J(I)$, although their original union is $I$. The actor has no such infinite join law. An action by permutations transports every union and has an inverse. At the level of the finite tests in §13 the only actors are permutations, which is precisely why those tests cannot realise this infinite phenomenon.
* Finite support at each stage gives no error rate. A sequence of rank-one global top subgroups can remain a unit distance from zero indefinitely. A sequence of increasingly small binary intersections can approach zero with no uniform minimum charge. Conversely the disjoint-witness limit theorem gives a qualitative improvement *if convergence is already known*. It estimates no tail. In the terminology of Atlas §§8 and 9 an inverse on names does not establish a controlled inverse after a specialisation or any dissipative operation.

The positive transfers are the support implication, exact matrix loss and independent grid formula on their own domains. Any stronger bridge would need named actions and a comparison preserving the measured record. Neither the rank-into-rank proof nor the field axioms provide such a comparison for the other problem.

