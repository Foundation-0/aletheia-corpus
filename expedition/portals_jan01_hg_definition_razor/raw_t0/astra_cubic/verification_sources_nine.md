# Nine singular points, the grid and the Brauer–Manin test

Checked 29 December 2026 against the following texts. Locations refer to these revisions.

| Text | SHA-256 | Applications covered |
| --- | --- | --- |
| **decision.tex** | `C80F60DC34C5E4B9433E5167AD125DC0EDCBF45EDC8BE301265C80768DDC3A1D` | Lines 168–175 and 239–346, the nine-point branch and the lift of the grid |
| **grid.tex** | `A9F0E4401B586615A9EACD7C50E23868FC0C714A1AD4B14DF37EB4A8D506395B` | Proposed comparison of the entire Brauer groups modulo constants |

The input is a geometrically integral cubic threefold $X\subset\mathbf P^4_k$ with precisely nine distinct geometric singular points and no other singularities, over a number field $k$. The blowup of the reduced singular scheme is $Y$, and $U=X^{\rm sm}$. We use the Brauer–Manin pairing with sums of local invariants. Our main claim is that a finite family of Azumaya algebras on $Y$, split in the Brauer group by a finite extension of constants, suffices to imply $X(k)\ne\varnothing$ from the existence of an orthogonal adelic point. The family may be empty. Neither (E) nor (W) enters this claim.

| ID | Claim and status |
| --- | --- |
| [NI-01](#ni-01) | Bibliographic comparison, objection and scope of the replacement |
| [NI-02](#ni-02) | Ordinary nodes and nine planes, proved directly |
| [NI-03](#ni-03) | The two Picard lattices and their first cohomology, proved directly |
| [NI-04](#ni-04) | The orbit reduction and ambient cubic over the number field |
| [NI-05](#ni-05) | A torus torsor extending across all nine exceptional quadrics |
| [NI-06](#ni-06) | Explicit Azumaya classes and the exact duality used |
| [NI-07](#ni-07) | Sufficiency on the blowup and the decision test |
| [NI-08](#ni-08) | Separate verification of the group comparison in **grid.tex** |
| [NI-09](#ni-09) | Lifting the grid and the final multinorm argument |

The main proof uses NI-02 and NI-04 through NI-07. NI-03 and NI-08 check the additional comparison, which the main proof does not require. [SN-01, SN-02, SN-04 and SN-05](singular.md) address the prior cone reduction, density, singularity counts and conjugate triples. For this branch the finite search on a smooth projective model needs only the classes in NI-06.

## NI-01

**Published source and access limit.** Nicholas I. Shepherd-Barron, [*The Hasse Principle for 9-Nodal Cubic Threefolds*](https://link.springer.com/chapter/10.1007/978-3-031-74134-0_7), in *Arithmetic and Algebraic Geometry*, Simons Symposia, Springer, 2024, pp. 353–365, first online 26 September 2024. The published abstract states sufficiency of the Brauer–Manin obstruction. The [publisher's update record](https://crossmark.crossref.org/dialog/?doi=10.1007/978-3-031-74134-0_7) reported the document current. The final chapter body was inaccessible. Exact final numbering, proofs and wording remain unverified. The following locations identify the preprints only. No theorem of this chapter is required as an input to the proof below.

* The [version history](https://arxiv.org/abs/1210.5178) records a correction following an objection by Yonatan Harpaz. The unqualified Hasse assertion in the arXiv summary exceeds the conclusion used here. In the [24 February 2024 revision, v2](https://arxiv.org/pdf/1210.5178v2#page=4), Lemma 3.1 and Proposition 3.2 on pp. 4–5 concern the nodes, planes and ambient cubic. Lemma 3.3 on [p. 6](https://arxiv.org/pdf/1210.5178v2#page=6) describes the divisor lattice. [Theorem 4.5 and Proposition 4.7, pp. 8–9](https://arxiv.org/pdf/1210.5178v2#page=8), respectively use the obstruction on the smooth locus and compare with the smooth compactification. In the application a rational singular point has already been tested separately.
* Colliot-Thélène with Harpaz, [*Arizona Projects 2015*, §2, p. 1, 22 March 2015](https://www.math.univ-paris13.fr/~harpaz/arizona_problems.pdf#page=1), report triviality of the proposed explicit Brauer class in [v1, 18 October 2012, Proposition 4.2, p. 10](https://arxiv.org/pdf/1210.5178v1#page=10). They distinguish this objection from the implication for smooth projective models. The corresponding explicit discussion in [v2, Proposition 6.2, p. 11](https://arxiv.org/pdf/1210.5178v2#page=11), also cannot be used literally for the full $A_3\times A_3$ action. Each individual plane then has orbit size nine, so an extension of degree three cannot define the three indicated planes individually. This observation concerns v2, without any claim that the final edition retained the passage. NI-06 uses different classes and does not require any one named class to be nonzero.
* A geometric comparison alone does not identify the two arithmetic Brauer groups. In particular the final Hochschild–Serre step in the proof of v2 Lemma 4.6 would require attention to the Picard modules. NI-03 and NI-08 supply the comparison in this case. NI-05 through NI-07 instead work on the blowup throughout. This also avoids reliance on the general descent or moving argument of v2.

This record supplies replacement mathematical arguments. It does not attribute them to the published chapter or assert that the replacement is already incorporated in either of the two texts identified above.

## NI-02

**A direct geometric proof.** Work over an algebraic closure in characteristic zero. Ordinary means that the quadratic part in four local affine coordinates has rank four. To find an ordinary point, intersect $X$ with three general polar quadrics. Their system has finite base locus on $X$, so successively avoiding the finitely many positive-dimensional components at each step gives a finite intersection. Its length is $3\cdot2^3=24$.

For the length calculation, append a linear form avoiding all the common projective zeros to the four homogeneous equations. They then form a system of parameters at the origin of the polynomial ring in five variables. The ring there is Cohen–Macaulay, and the equations are a regular sequence by the Stacks Project, [00ND](https://stacks.math.columbia.edu/tag/00ND) and [02JN](https://stacks.math.columbia.edu/tag/02JN). In the graded quotients a nonzero homogeneous relation remains nonzero at the origin, so regularity also holds before localization. Successive multiplication sequences give the Hilbert series. Modulo the last linear form the sum of the coefficients is the product of the four degrees. The ring modulo the first four equations is free over the polynomial ring in that last form, with homogeneous generators lifting a basis modulo it. Generation follows by degree induction and independence by canceling common powers of the form and reducing again. Setting the form equal to one proves the length assertion.

At a nonordinary singularity the linear terms of the three polars have rank at most three and lie in the image of the local Hessian. In rank at most two the constant and linear terms of the local algebra already give length at least three. In rank three the polars formally cut out a smooth curve tangent to the Hessian radical. On that curve the cubic has order at least three. Here independent linear terms allow formal elimination degree by degree. Nine nonordinary points would consume length at least 27.

Project from an ordinary point $O$. In suitable coordinates the equation is $wq(z)+c(z)=0$ with $Q=(q=0)$ a smooth quadric in $\mathbf P^3$. It is a Segre quadric with coordinates $z_{ij}$, $1\le i,j\le2$, and $q=z_{11}z_{22}-z_{12}z_{21}$. The divisor $C=(c=0)$ on $Q$ is of bidegree $(3,3)$ and has exactly eight singular points. Indeed the gradient condition on $Q$ is $dc=-w\,dq$ for a unique w, giving precisely the singularities distinct from $O$. In particular $C$ is reduced, since a repeated component would be singular everywhere along it.

Here is a count avoiding any classification of singular cubics. Remove the $r$ fibres of the first projection that are components of $C$. The remaining equation has bidegree $(3-r,3)$ and no fibre component in this direction. Its binary cubic discriminant on the first line has degree $4(3-r)$ and is nonzero by reducedness and separability. Each singular point of the remaining divisor costs at least two in this degree. There is at most one multiple root in a nonzero binary cubic. For an ordinary double root in the fibre, place it at zero and the other root away from infinity. The cubic has local coefficients $a,b,c',d$ in descending powers, with $c',d$ zero at the base point. Singularity also forces $d$ to vanish to second order. In the discriminant the only possibly linear term in $c',d$ is $-4b^3d$. At a triple root the discriminant already vanishes to second order. The removed fibres add at most $3r$ intersections. Thus $8\le 2(3-r)+3r$ and $r\ge2$. The other projection gives the same bound. Three fibres in either ruling would force exactly three of the other and nine crossings. Consequently there are two of each and an irreducible $(1,1)$ conic. The four line crossings are off the conic since there are eight singularities. Every crossing is transverse. Locally take $q$ as a parameter, absorbing the multiple of $q$ in $c$ into $w$. The quadratic part at each singularity is then a hyperbolic plane plus the nondegenerate form of a crossing. All nine points are ordinary nodes.

Choose the four fibres to be the zero divisor of $z_{11}z_{22}$ on $Q$, and a linear form $l$ cutting out the conic. Adjust w by a linear form to write
$$
                    (w+l)z_{11}z_{22}=wz_{12}z_{21}.
$$
Every coefficient of $l$ is nonzero by the four avoided crossings. The six linear factors span the five-dimensional dual space with a unique relation involving every factor. Denote the two triples by $x_i,y_j$. The nine planes $P_{ij}=(x_i=y_j=0)$ are distinct. Two meet along a line exactly within a row or column, and each such triple spans the corresponding factor hyperplane. The nine points $\Delta_{ij}$ supported on just $x_i,y_j$ in the six-coordinate description are all the nodes, by the equation and the count. The four planes incident to $\Delta_{ij}$ have both indices different from $i,j$.

There are no further planes. The two normal derivatives on any plane cut out the singular scheme there, a complete intersection of two conics of length four by the length computation above in three variables. At a node their differentials are independent because the tangent two-space of the plane is totally isotropic in a nondegenerate four-space and pairs perfectly with the normal quotient. Hence the plane contains four distinct nodes. Projecting from any node as above shows that the planes through it are precisely the cones over the four lines on its curve C. Counting incidences now gives nine planes in total. The six row or column triples are exactly the maximal cliques for line intersection. This proves the intrinsic grid and its Galois action, up to swapping the two triples. The action on the nodes is the same permutation of index pairs as on planes.

## NI-03

**The lattice argument in grid.tex.** Continue over geometric constants. Write $P=\operatorname{Pic}(\bar U)$, $M=\operatorname{Pic}(\bar Y)$, and $H$ for the hyperplane class. Projection from $\Delta_{33}$ gives on $\bar U$ the map to $\mathbf P^3$ with coordinates z of NI-02. On $q\ne0$ this identifies the source with $\mathbf P^3\setminus Q$. The five boundary divisors are the cones from the node over the four lines and the conic, restricted to the smooth locus. The first four are precisely $P_{ij}$ for $i,j\le2$. Each has multiplicity one in $q=0$ by reducedness of C, using $wq+c=0$ at a generic point over C.

For the divisor computations, smooth varieties have factorial local rings by [Stacks 0AG0](https://stacks.math.columbia.edu/tag/0AG0). Thus a line bundle is represented by the divisor of a rational section, and divisor classes restrict surjectively to an open by closure. A relation among boundary divisors comes from an invertible function on the open. On $\mathbf P^3$ divisor classes are the integers by degrees, since hypersurfaces are given by homogeneous polynomials and principal divisors by ratios of the same degree. The only units on $\mathbf P^3\setminus Q$ are constants, as even a principal divisor supported on Q has degree zero. Its Picard group is $\mathbf Z/2$ generated by the restriction of $H$.

It follows that the five boundary divisors are independent, and that together with $H$ they generate $P$. There is exactly the one relation that their sum is $2H$. Indeed the restriction first forces an even coefficient of $H$, after which that relation removes it. Thus $P$ has basis $H$ and the four planes through $\Delta_{33}$. Row and column sums are $H$ by the factor hyperplanes. The same basis statement holds at any node.

The blowup is smooth with disjoint exceptional quadrics $E_{ij}$. Locally divide the cubic by the square of the exceptional parameter. The exceptional equation is the smooth projectivized quadratic part, which also proves smoothness along the exceptional divisor. The units on $\bar U$ are constant by restriction to the preceding open. The divisor argument gives
$$
          0\longrightarrow\mathbf Z[\Delta]\longrightarrow M
                    \longrightarrow P\longrightarrow0 .
$$
In particular $M$ is free and generated by the strict transforms and the exceptional divisors. Both actions factor through the finite group $G$ acting on the grid, a subgroup of $(S_3\times S_3)\rtimes C_2$. Continuous cocycles into either lattice vanish on the kernel of the action by compactness and torsion-freeness, so first cohomology is computed on $G$.

For clarity, if $A$ is a trivially acted-on coefficient group, for each orbit in a finite $G$-set the first cohomology of its permutation module over $A$ injects into $\operatorname{Hom}(G_i,A)$ by evaluation on a stabilizer. Indeed if a cocycle b evaluates to zero there, put $u_{g i}=-b(g)_{g i}$. This is well defined and $b(g)=gu-u$. In particular permutation lattices have zero first cohomology. Any Sylow 2-subgroup fixes a node, because nine is odd. It permutes the basis there, so restriction of $H^1(G,P)$ to it vanishes. If a cocycle is zero on a subgroup after adjustment, summing it over representatives of the cosets $gH'$ shows that the subgroup index kills its class, since left translation permutes the cosets. Hence $H^1(G,P)$ is 3-primary. The exact sequence with rational coefficients and their quotient modulo integers identifies $H^2(G,\mathbf Z[\Delta])$ with $H^1(G,(\mathbf Q/\mathbf Z)[\Delta])$, since averaging contracts positive-degree cohomology over $\mathbf Q$. Grid point stabilizers have order dividing $2\cdot2\cdot2=8$, so the latter group is 2-primary. The displayed sequence now gives
$$
                     H^1(k,M)\simeq H^1(k,P).
$$
These groups are finite since the cocycles on the finite group with lattice coefficients are finitely generated and their classes are killed by the group order.

## NI-04

**Arithmetic input.** J.-L. Colliot-Thélène and P. Salberger, [*Arithmetic on some singular cubic hypersurfaces*](https://doi.org/10.1112/plms/s3-58.3.519), *Proc. London Math. Soc.* (3) **58** (1989), 519–549. Checked the [author-hosted published text, Theorem, p. 519](https://www.imo.universite-paris-saclay.fr/~jean-louis.colliot-thelene/CTSalberger.pdf#page=1) and [issue record](https://academic.oup.com/plms/issue/s3-58/3). The existence part applies over a number field to a cubic in projective dimension at least three with a conjugate triple of singular points and points over every completion. The singular points need not be isolated or the only ones. There is no ambient dimension-four exception to existence. The qualification there concerns weak approximation. No correction affecting this statement was found in the title and erratum check. See also [SN-05](singular.md#sn-05).

**Reduction to a transitive action.** Assume $Y$ has adelic points, so $X$ has points everywhere locally. If the Galois action on the nine nodes is not transitive it has an orbit of size at most three. Indeed the group order divides 72, so a partition into orbits all of size at least four other than a single nine would require the impossible size five. An orbit of size one gives a point. A pair gives a rational line on the cubic by multiplicity. A triple is covered by the cited theorem in $\mathbf P^4$. For these branches local points suffice. We henceforth assume transitivity on the nine pairs. The subgroup fixing the two triples separately has index at most two. Its orbits on the nine pairs must have equal size, so it too is transitive and in particular transitive on each triple.

**An ambient cubic with a rational torus open.** Normalize the six linear forms of NI-02 by evaluation at a single k-vector off their hyperplanes. They are now Galois permuted. Their values embed the original vector space into the permutation six-space with one linear relation $\ell=0$ defined over k, with all coefficients nonzero. In these coordinates $X$ is the section by $\ell=0$ of the ambient cubic $A$ in projective five-space,
$$
                        a\prod_i x_i+b\prod_j y_j=0 .
$$
The two monomials restrict to independent polynomials on the five-space, by their distinct factorizations. Thus the unique coefficients giving the original equation are permuted along with the triples, and the equation on the full space is defined over k. The elementary descent here is the identification of a permutation space over k with the direct sum of the finite separable fields of its orbits, using their conjugate coordinate maps.

The ambient cubic has local points everywhere from $X$. Over an extension of degree at most two fixing the two triples separately, its three coordinate vertices in the first triple are a conjugate triple of singular points. Apply the theorem on p. 519 in $\mathbf P^5$ over that number field. A point over a quadratic extension of k gives a k-point on any cubic. If distinct from its conjugate, their k-line either lies on the cubic or has a residual point of degree one. Hence $A(k)$ is nonempty. At a k-point a single zero coordinate forces all coordinates of its triple to vanish by transitivity, and the equation and transitivity then force the other triple to vanish as well. Thus a k-vector representative of the point has all coordinates nonzero. Divide each coordinate by the corresponding entry of that vector. This equivariant scaling takes the equation to $\prod x_i=\prod y_j$ and leaves all coefficients of the changed $\ell$ nonzero. Call the open of this ambient cubic with all coordinates nonzero $S$. It is a k-torus under projective componentwise multiplication. Write $X^\circ=X\cap S\subset U$, a dense open, and identify it with its preimage in $Y$.

## NI-05

**The extension across the boundary.** Let $N$ be the permutation torus with nine coordinates $z_{ij}$ indexed by the grid. The homomorphism
$$
        \pi:N\longrightarrow S,\qquad
        z\longmapsto [(\prod_j z_{ij})_i:(\prod_i z_{ij})_j]
$$
is defined over k, including when the two triples are exchanged. Over a splitting field one may choose a common projective scaling, assign the top-left four entries arbitrarily, and complete the last row and column to meet the indicated products. The two prescriptions of the final entry agree by equality of the total products. This gives a split surjection over that field with kernel a five-dimensional torus $D$. In terms of characters $\chi$ of $S$, write
$$
   \chi=\prod x_i^{r_i}\prod y_j^{s_j},\qquad
   \sum_i r_i+\sum_j s_j=0 .
$$
The exponents are taken modulo the product relation. The pullback has exponents $r_i+s_j$.

Let $p:Y\dashrightarrow S$ be the given coordinate map on $X^\circ$. With tildes denoting strict transforms on $Y$, one has
$$
              \operatorname{div}\chi(p)
              =\sum_{ij}(r_i+s_j)(\widetilde P_{ij}-E_{ij}).
$$
At the generic point of $P_{ij}$ just $x_i,y_j$ vanish, to order one. Indeed the other factors are units and the product equation identifies one vanishing parameter with a unit times the other. At $\Delta_{ij}$ just $x_i,y_j$ are nonzero. Set $x_i=1$ and eliminate $y_j$ by $\ell$. The other four coordinates are the four ambient parameters of an ordinary node, all of valuation one along its exceptional quadric, giving the negative coefficient in the formula. These are all boundary divisors. Equivalently, the cocharacter valuations at the strict plane and exceptional divisor lift to the opposite unit vectors $e_{ij},-e_{ij}$ in the permutation lattice.

Over a splitting field take the product of the bundles of nonzero vectors of $\mathcal O_Y(E_{ij}-\widetilde P_{ij})$. This is an $N$-torsor with the evident Galois descent. Write a local nonzero vector as $m_{ij}$ times the rational section 1 of the line bundle with its indicated divisor. The rational formulas
$$
               \chi(\rho(m))=\frac{\prod_{ij}m_{ij}^{\,r_i+s_j}}{\chi(p)}
$$
define a regular map from that torsor to $S$. In local frames the numerator and denominator have exactly the same divisor, so the ratios are units by local factoriality. They are multiplicative in $\chi$, independent of representatives and Galois equivariant. The map is equivariant for $\pi$, hence
$$
                      \mathscr F=\rho^{-1}(1)
$$
is a $D$-torsor on all of $Y$. Indeed in local frames this follows from the split description of $\pi$. On $X^\circ$ this is exactly the torsor $\pi(m)=p$. For the descent assertions we use the Stacks Project, [023T](https://stacks.math.columbia.edu/tag/023T). Quasi-coherent sheaves and morphisms descend effectively along fpqc coverings. Here the schemes being descended are affine over the base, by the relative spectrum description of a torus or product of punctured line bundles. Apply descent to their algebras and structure maps. The splitting extension is finite Galois and the local frames use open coverings. Thus no extension of an unspecified unramified class across a singular threefold is required.

## NI-06

**Explicit algebraic Azumaya witnesses on $Y$.** Let $\Lambda=\widehat D$ be the character lattice. Choose a finite Galois splitting field $K/k$ of the permutation data with group $G$. The group $H^1(k,\Lambda)=H^1(G,\Lambda)$ is finite by the same compactness and averaging argument as NI-03. For each class take one cocycle $a$ in additive character notation, so $a_{\sigma\tau}=a_\sigma+\sigma a_\tau$. The following construction realizes its pairing with the fibre classes of $\mathscr F$ by an actual Azumaya algebra.

Take the k-vector space W which over K has basis $e_g$ indexed by $g\in G$, permuted by left multiplication. Over K define
$$
              R(t)e_g=a_g(t)e_g,\qquad t\in D.
$$
On applying the semilinear action of $\sigma$ one obtains
$$
           \sigma(R(t))=a_\sigma(\sigma t)^{-1} R(\sigma t).
$$
Thus conjugation by R is defined over k. Using the right torsor of NI-05, form the algebra
$$
              \mathcal A_a=\mathscr F\times^D\operatorname{End}(W)
$$
where $(u t,A)$ is identified with $(u,R(t) A R(t)^{-1})$. The algebra is locally a matrix algebra on an étale cover, since the torsor is trivial on open charts after the finite separable splitting extension. The descent of algebras is as in NI-05. Over K this algebra is the endomorphism algebra of the vector bundle associated to the genuine linear representation R, so its Brauer class is killed by base change to K. We do not assert that the vector bundle is trivial.

Fix any field extension of k and a point of $Y$ over that field. Write $\sigma u=u d_\sigma$ for a geometric point u of its torsor fibre. Inflate characters through the action on the chosen constant splitting field. In the matrix frame from u the descent conjugations lift to $g_\sigma=R(d_\sigma)$. In the convention of the Stacks Project, [03R1, formula 59.61.5.1](https://stacks.math.columbia.edu/tag/03R1) and [03R7](https://stacks.math.columbia.edu/tag/03R7), the Brauer class under the isomorphism with Galois $H^2$ is represented by
$$
           g_\sigma^{-1}g_{\sigma\tau}\sigma(g_\tau^{-1})
              =a_\sigma(\sigma d_\tau).
$$
The right side is the evaluation cup product $a\cup[d]$. The opposite choice of connecting-map sign would negate every evaluation, leaving orthogonality unchanged.

**Published duality statement and match.** J. S. Milne, *Arithmetic Duality Theorems*, second edition, BookSurge, 2006, ISBN 1-4196-4274-X. Checked the [published second-edition text, I, Theorem 4.20(b), pp. 65–66](https://www.jmilne.org/math/Books/ADTnot.pdf#page=73) and [addenda and errata, revision of 26 October 2025](https://www.jmilne.org/math/Books/add/ADT2006.pdf). Use the author's correction at p. 49 concerning the restricted idèle product. We take all places as S, so the usual unrestricted set of places with the restricted idèle product applies. No change to the exactness used here was listed.

Take Milne's module to be $\Lambda$, finitely generated as an abelian group with torsion subgroup of order one, and take the field to be the given number field. The module denoted by $M^d$ there is $\operatorname{Hom}(\Lambda,\bar k^\times)=D(\bar k)$. The relevant segment of the **top row**, read from right to left, is exact at the middle term,
$$
      H^1(k,D)\longrightarrow\prod_v' H^1(k_v,D)
             \longrightarrow \operatorname{Hom}(H^1(k,\Lambda),\mathbf Q/\mathbf Z).
$$
To identify the second arrow, the proof on p. 66 uses the sequence from field elements to idèles to idèle classes. [I, Lemmas 4.12–4.13, pp. 58–60](https://www.jmilne.org/math/Books/ADTnot.pdf#page=66) identify the local term. [I, Corollary 4.7 and the preceding pairings, pp. 53–54](https://www.jmilne.org/math/Books/ADTnot.pdf#page=61) use the evaluation of a character on the torus. By [I, Example 1.6(b)–(c), p. 19](https://www.jmilne.org/math/Books/ADTnot.pdf#page=27), the invariant of each local contribution in the idèle class group is its local invariant, including the real injection. Thus on a tuple of finite support the functional on a is the sum of the local invariants of the products just computed. Ordinary and Tate cohomology agree here in degree one at the real places.

For an adelic point of $Y$ the local torsor classes actually have finite support. To see this, spread the projective blowup, the finite splitting field away from ramification, the affine torus and the torsor with its split trivializations over the integers with finitely many primes inverted. These data are given by finitely many charts, identities and inverse maps, so denominators and failures of the finite open covers can be removed after inverting finitely many primes. Outside them any local point is integral by projectivity. Its reduced fibre has a point over the finite residue field. In fact on the geometric torus $t\mapsto{\rm Frob}(t)t^{-1}$ is onto, as its exponent matrix is q times a finite-order integral matrix minus the identity for residue size q. Its determinant is nonzero, so surjectivity follows by diagonalizing over the integers by row and column operations. Applying this map to the discrepancy of any geometric point gives a Frobenius-fixed point. It lifts by smoothness over the complete valuation ring, by successively solving the linearized equations modulo higher powers of the maximal ideal with an invertible Jacobian minor.

Consequently, orthogonality to the finite collection of $\mathcal A_a$ supplies **one** class $d\in H^1(k,D)$ restricting to the classes of all the given fibres, simultaneously at every place.

## NI-07

**From the common class to a rational point.** We are in the transitive case of NI-04. The class $d$ in NI-06 is the connecting image of some $s\in S(k)$ for $1\to D\to N\to S\to1$. Indeed $H^1(k,N)=0$ for this permutation torus. For a direct verification, choose a finite Galois extension splitting the action and the cocycle, with semilinear action on the multiplicative entries. On a stabilizer, evaluation at its index gives a cocycle with coefficients in the multiplicative group of the splitting field. It is a coboundary, since for a cocycle $b_\sigma$ the sum $\sum b_\sigma\sigma(x)$ is nonzero for some x and transforms by the inverse cocycle. The automorphisms are linearly independent as maps, by shortening a putative shortest relation after evaluating on a product. Extend the resulting fixed vector for the twisted action from that index by translates to the other indices in its orbit. The stabilizer condition makes this well defined. This proves the vanishing orbit by orbit. In particular a cocycle for d is $n^{-1}\sigma n$ for some geometric n in N and one can take $s=\pi(n)$.

At each completion there is a point in $X^\circ(k_v)$ whose fibre class is still $d_v$. Indeed twist $\mathscr F$ by the inverse of the corresponding constant torsor. The resulting smooth variety has a local point over the chosen point of $Y$, by equality of the fibre classes. Its open above $X^\circ$ is dense, since geometrically it is a torus torsor trivial on open charts over a smooth integral base. The local points of a smooth integral variety over a completion, when nonempty, are Zariski dense. Locally one projects to as many free coordinates as the dimension with an invertible complementary Jacobian. The projection contains a ball about the given point. Explicitly, multiply the dependent equations by the inverse Jacobian at the point. On a sufficiently small closed ball in the dependent variables the map subtracting these normalized equations is a contraction, uniformly for sufficiently close free variables, and sends the ball to itself. Iteration solves the equations by completeness. The image of a proper closed subset has smaller dimension and cannot contain a ball over an infinite local field. This proves the needed density. The twist argument requires no simultaneous approximation at infinitely many places.

On $X^\circ$ the fibre is $\pi(m)=p$. Equality of the two connecting classes gives
$$
                     p_v=s\pi(m_v),\qquad m_v\in N(k_v),
$$
by taking the ratio of geometric lifts after adjusting by D to match cocycles. Lift s to a k-vector in the ambient six-space. In the hyperplane equation $\ell=0$ substitute its six entries multiplied by the three row and three column monomials in the nine slot variables. This is an everywhere locally soluble cubic Z in the projective eight-space of the permutation vector space over k. All six coefficients are nonzero and the six monomials are distinct.

For each permutation of three letters the plane on its three matrix positions is singular on Z. Each row and column there has at most one nonzero entry, so every partial vanishes. Row and column permutations and transposition preserve the partition of these six planes into the two parity triples, possibly exchanging the triples. Pass to a number field of degree at most two fixing the triples separately. A stable plane has a point by linear descent. Otherwise take a plane in a triple and a point over its field of definition of degree three. The three conjugates are distinct since the planes of a given parity have disjoint slot supports. The theorem in NI-04 applies to Z in $\mathbf P^8$ over the intermediate number field. It gives a point there, and the line argument in NI-04 gives a point over k.

By transitivity on the nine slots a k-vector representing that point has **no zero entry**. It therefore represents an element $m\in N(k)$ and $s\pi(m)$ lies on $X^\circ$. This proves sufficiency. In particular there is no reliance on density of rational points on a twist of an auxiliary singular cubic or on a formula for a generator of the Brauer group.

**Decision application.** A rational singular point of $X$ can be handled first. If none exists, every k-point is in U and lifts to Y, while every point of $Y$ maps to $X$. If one does exist and a point off a prescribed hyperplane is needed, projection from that node gives density directly, as in [SN-02](singular.md#sn-02). In the absence of a rational point, either $Y$ is locally insoluble somewhere or NI-06 gives a finite family obstructing it. Thus the negative search on the smooth projective blowup needs only finite tuples of Azumaya algebras whose Brauer classes become zero after a finite extension of constants. The search need not recognize a basis of a geometric or arithmetic Brauer group. Construction of the blowup is by the equations of the reduced finite singular scheme, and all group, orbit and projective descent choices above are finite. The existence argument itself does not require a bound on rational point heights.

## NI-08

**Additional comparison for grid.tex.** This verifies the group calculation independently of a general assertion about nodal varieties. Here $\operatorname{Br}$ denotes $H^2_{\rm et}(-,\mathbf G_m)$, and quotient by constants means quotient by the image of the base field. No assertion that every cohomological class has an Azumaya representative is needed.

First, for a smooth integral variety V in characteristic zero there is an injection
$$
          H^2_{\rm et}(V,\mathbf G_m)\longrightarrow
                         \operatorname{Br}(k(V)).
$$
Here are details for the purity input this avoids. Write j for the generic point and $i_x$ for each codimension-one point as maps into V. On the small étale site the sequence
$$
 0\longrightarrow\mathbf G_m\longrightarrow j_*\mathbf G_m
   \longrightarrow\bigoplus_x(i_x)_*\mathbf Z\longrightarrow0
$$
is exact. On quasi-compact étale charts the middle term is the rational functions on the components with zero excluded. Codimension-one points on these charts lie over codimension-one points and have ramification index one. The divisor map has the asserted kernel and is locally onto by factoriality of the smooth charts, [Stacks 0AG0](https://stacks.math.columbia.edu/tag/0AG0). Moreover $R^1j_*\mathbf G_m=0$ by [03Q8](https://stacks.math.columbia.edu/tag/03Q8) and [03P8](https://stacks.math.columbia.edu/tag/03P8). Indeed on this basis the generic fibres are finite unions of spectra of fields and have zero Picard group. By Leray, [03QC](https://stacks.math.columbia.edu/tag/03QC), each $H^1(V,(i_x)_*\mathbf Z)$ injects into $H^1(k(x),\mathbf Z)$, which is zero by [03QU](https://stacks.math.columbia.edu/tag/03QU) and the absence of nonzero continuous homomorphisms from a profinite group to the discrete integers. This also gives zero first cohomology for the direct sum. A torsor cocycle trivialized on a finite covering by quasi-compact étale charts has only finitely many nonzero indices, since the pairwise intersections are quasi-compact. Equivalently apply the initial exact sequence of [03OW](https://stacks.math.columbia.edu/tag/03OW) to such a covering trivializing the class. The divisor sequence and Leray for j now give the injection. We used [03QU](https://stacks.math.columbia.edu/tag/03QU) and [03R7](https://stacks.math.columbia.edu/tag/03R7) to identify the field term.

For a finite Galois extension $L/F$ and a geometrically integral smooth variety V over F, apply the Čech spectral sequence [03OW](https://stacks.math.columbia.edu/tag/03OW) to $V_L\to V$. Its iterated fibre products are disjoint unions of copies of $V_L$ indexed by tuples of group elements. Thus its second page is group cohomology of the étale cohomology of $V_L$. For the cases below the units are $L^\times$. The degree-two filtration, with [03P8](https://stacks.math.columbia.edu/tag/03P8) for the degree-one term, gives the exact segment
$$
 H^2(G_L,L^\times)\longrightarrow
 \ker(\operatorname{Br}V\to\operatorname{Br}V_L)
 \longrightarrow H^1(G_L,\operatorname{Pic} V_L)
 \longrightarrow H^3(G_L,L^\times),
 \qquad G_L=\operatorname{Gal}(L/F).
$$
Indeed the two successive pieces of the kernel are the image of the bottom-row edge map and the kernel of the outgoing differential from bidegree $(1,1)$. By pullback from $\operatorname{Spec} F$ the first map has image in the constants.

Take $V=\mathbf A^1_F$. Every Brauer class restricts to zero over $\bar F(t)$ by Tsen, [Stacks 03RF](https://stacks.math.columbia.edu/tag/03RF), since this is the function field of a curve over an algebraically closed field. A splitting matrix is already defined over $L(t)$ for a finite Galois extension of constants. By the injection above, the class therefore vanishes on $V_L$. Its Picard group is zero because $L[t]$ is principal, so the class comes from F. The zero section gives injectivity of constants. It follows also that for any smooth geometrically integral W the group on $W\times\mathbf A^1$ is pulled back from W. Indeed restrict to the generic affine line over the field of W and subtract the class from the zero section. The difference vanishes in the function field, so vanishes everywhere.

Both $\bar U$ and $\bar Y$ contain the open $\mathbf P^3\setminus Q$ of NI-03, which itself has an open $\mathbf A^2\times\mathbf G_m$ by setting $z_{11}=1$ and using the determinant as last coordinate. On this open the Brauer group is zero by two applications of the affine-line calculation and the injection for $\mathbf G_m$ into its function field, again using Tsen. Hence
$$
                       \operatorname{Br}\bar U=\operatorname{Br}\bar Y=0 .
$$
For either variety every arithmetic class thus dies over some finite Galois extension of constants by the same splitting-matrix and generic-injection argument. The units are constants for all extensions by NI-03. Pass to the filtered limit of the displayed exact segments over finite Galois extensions of k. Line bundles and their isomorphisms descend to a finite extension by finitely many transition functions on a finite affine cover. Every continuous cochain into the resulting discrete modules has finite image and factors at a finite stage, enlarging the extension to record its finitely many identities. This identifies the limiting group cohomology with continuous Galois cohomology. The first map has image exactly the constants by naturality and the same sequence on a point. Consequently
$$
 \operatorname{Br}(V)/\operatorname{im}\operatorname{Br}(k)
 \simeq
 \ker\big(H^1(k,\operatorname{Pic}\bar V)\to H^3(k,\bar k^\times)\big),
 \qquad V=Y,U .
$$
Restriction is the identity on the shared target of the last arrow and induces the isomorphism NI-03 on the sources. The two Brauer quotients are therefore finite and restriction identifies them. No inference from an isomorphism of geometric Brauer groups alone is involved.

For the *adelic implication* in the final paragraph of **grid.tex** one can entirely omit the moving argument. NI-04 through NI-07 produce a rational point, and in the transitive case it is already in $X^\circ$. In the other cases [SN-02](singular.md#sn-02) gives a rational point of U. Such a point gives a diagonal adelic point orthogonal to the Brauer group by reciprocity. For instance the total invariant is zero because principal elements map to zero in idèle classes in the pairing of NI-06, applied to a field Brauer class. Thus the implication is obtained without using v2 Theorem 4.5. The particular alternative route via Lang–Weil and simultaneous motion in **grid.tex** is unnecessary here and is not being used as a source for this conclusion.

## NI-09

**Lifting the planes.** This check concerns the geometric assertion in lines 239–320 after a general section has been supplied. It is independent of the construction of the locally soluble section. Let $n\ge6$ and $\dim\operatorname{Sing} X=n-5$ in $\mathbf P^{n-1}$. Assume that the general five-space section has finite singular locus. On a plane $\mathbf P P$ in such a section the two normal partials $q_1,q_2$ have no common projective curve. In the polynomial ring of P they are relatively prime quadrics. In particular there is no nonzero linear syzygy. A linear form $\alpha$ avoiding their common zeros is a non-zero-divisor modulo them by the same parameter-sequence argument as NI-02.

Here are details ensuring that all the formal variations used in the lifting proof exist. The fibre scheme of planes at the geometric generic five-space has zero tangent space at each plane. Differentiating a graph into the two normal directions gives exactly the linear syzygy equation. A finite type scheme with this property at every geometric closed point is finite and reduced, by Nakayama's lemma on each local ring and quasi-compactness. Hence the coordinates of each geometric generic plane are defined over a finite separable extension of the Grassmannian function field. Along a formal change of the generic five-space the denominators of its rational functions are units if nonzero at the initial point. Extend that substitution to the finite separable extension by lifting a simple root of a primitive polynomial coefficient by coefficient. The lifted graph continues to satisfy its defining equations.

With $H=P\oplus\langle e_1,e_2\rangle$, use the change $x\mapsto x+\tau\alpha(x)z$ on P for $z\notin H$, keeping the two $e_i$ fixed. A lifted plane is a graph in this basis since its reduction is P. At first order the relation is $\alpha q_z+\sum L_{i1}q_i=0$, where $q_z(x)=3B(x,x,z)$ in the trilinear notation of the manuscript. Canceling $\alpha$ modulo the ideal puts $q_z$ in the constant span of the two quadrics by degree. This is also true for $z\in H$. Thus the kernel $W$ of $z\mapsto q_z$ has dimension $n-2$ and $W\cap H=P$. For $z\in W\setminus H$ the linear corrections $L_{i1}$ vanish. At order two one has $3\alpha^2 B(x,z,z)$ in the ideal. Cancellation and degree make $B(x,z,z)=0$ and then $L_{i2}=0$. At order three $\alpha^3F(z)$ lies in the ideal, so $F(z)=0$. Thus the linear divisor $\mathbf P W$ lies on X.

For every linear divisor on X the common zero set of its normal quadrics is in $\operatorname{Sing}X$ and has codimension at least two in that divisor. Again there is no linear syzygy, giving zero tangent space and hence finiteness. On a general five-space a fixed lift meets it in vector dimension three. To pass from the geometric generic five-space to a dense open, the incidences are algebraic in Grassmannian charts. Nonexistence of a lift with $W\cap H=P$ is constructible by [Stacks 054K](https://stacks.math.columbia.edu/tag/054K), applied to the projections of these finite type incidences, and its image in the five-space Grassmannian misses the generic point. It therefore misses a nonempty open. This also explains the simultaneous choice of general position for the finitely many subspaces below.

**Dimension checks.** For rows and columns in NI-02 two lifts of dimension $n-2$ meet in dimension $n-3$, because their intersection has dimension two upon cutting by a general five-space. Their sum is a hyperplane and cuts the five-space in the four-space spanned by the planes. If the third lift were outside this hyperplane, its intersection with it would have dimension $n-3$ and consequently cut the five-space in dimension two rather than three. Here one requires general position also for intersections of sums of two lifts with a third. The six hyperplanes are distinct since their sections are distinct. The nine lifts are the pairwise row-column intersections.

On a row hyperplane the cubic restricts to a nonzero scalar times the product of the three column forms. Nonvanishing follows from geometric integrality, and the three factors are distinct up to scalars by the distinct intersections. The scalar is the same on every row, since the intersection of two rows cannot be contained in a column without identifying two lifts. Subtracting the common column product leaves a multiple of the row product. Both coefficients are nonzero. Nonconicality implies the six forms span the dual space, forcing $n=6$ and independence. This is the entire product cubic of NI-04. Its two triples of coordinate hyperplanes are defined up to interchange, either by the intrinsic grid on a general rational section or by the nine singular lines of this cubic. The latter join the two triples of coordinate vertices, since the gradient vanishes precisely when at most one entry in each triple is nonzero. Passing to a field of degree at most two fixing both triples, the three coordinate vertices of one triple are singular. A fixed vertex gives a point and otherwise NI-04 applies in $\mathbf P^5$ with all local points from the hypothesis. Quadratic descent gives the claimed contradiction. This also supplies an alternative to the following multinorm step.

**Published multinorm check, lines 321–346.** T. P. Pollio and A. S. Rapinchuk, [*The multinorm principle for linearly disjoint Galois extensions*](https://doi.org/10.1016/j.jnt.2012.07.014), *J. Number Theory* **133** (2013), 802–821. Checked the [author-hosted journal reprint, definition (M), p. 803](https://uva.theopenscholar.com/files/ixqrlw/files/multinorm_reprint_01_9.pdf#page=2), and [Proposition 13, p. 813, proof pp. 813–814](https://uva.theopenscholar.com/files/ixqrlw/files/multinorm_reprint_01_9.pdf#page=12). No correction affecting this proposition was located. It covers two separable extensions of **the same prime degree**, including intersecting Galois closures. The disjointness hypothesis of the paper's introductory theorem is not a hypothesis of Proposition 13.

After the degree-at-most-two extension K, normalization of the six independent forms at one K-vector gives the two permutation three-spaces, each the underlying space of a cubic étale algebra. Independence makes their direct sum the whole space. If either algebra is not a field a nonzero element of zero norm gives a point. Otherwise the extensions $E,L$ are separable of degree three. When both completions are fields, any local projective point in $N_E(u)=b_0 N_L(v)$ has both entries nonzero. If one completed algebra splits, a degree-one factor makes that norm surjective. At almost all places $b_0$ is a unit and the extensions are unramified. Norms there are onto on units by the finite-field norm followed by successive lifting using the surjective finite-field trace on the higher unit quotients. Hence $b_0$ belongs to
$$
       K^\times\cap N_{E/K}(J_E)\,N_{L/K}(J_L),
$$
where $J$ denotes idèles and one takes the inverse of the second local argument for a quotient. Formula (M) and Proposition 13 identify this with $N_{E/K}(E^\times)N_{L/K}(L^\times)$. Inverting the second argument back gives the displayed equation and a point over K. The same line descent finishes.

**Scope of this record.** The Stacks Project links above are permanent tags of the published online statements read for this check. The numerical statements use finite orbit counts and polynomial identities proved here, with no computational premise. The publisher access limitation in NI-01 remains a bibliographic gap only for the unused original chapter text. The conditional assumptions of the wider decision procedure and the separate arguments providing the slice and the witness search are outside this check.
