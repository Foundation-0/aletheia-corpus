VERDICT: PASS_WITH_FIXES

# Independent referee report on the wall criteria

**Both union theorems survive.** I would withhold publication of the submitted text until the corrections below are made. The proof needs a measure in one missing dimension case and a justification of the integrated variation formula at degenerate power diagrams. Two auxiliary claims about the global dimension test are false. The finite numerical certificates check out.

**Theorem B strictly extends A as a test.** A complete example in dimension six has joint rank ten on four moving walls of positive relative volume. **A negative term in Proposition A3 occurs on an actual expanding lift** in dimension three. Neither observation decides the sign of a general sum of wall terms. Both examples are referee additions.

**Novelty grade — N1_provisional** for the local formulations and proof refinements against the two specified papers. I find no basis for N2_provisional. Priority beyond the sources examined remains uncertain.

## Disposition

### Blocking defects

| ID | Location in the submission | Required correction |
|---|---|---|
| B1 | R99–109, 126–141 | For two centers or collinear influences, the claimed density on a sphere of dimension −1 is undefined. Use the radial pushforward measure, including its possible unit atom. |
| B2 | R63–64, 111–124 and P16 | Pairwise distinct centers do not justify counting every closed wall once per pair at every instant. Three coincident bisectors can double the answer. Prove the integrated formula almost everywhere on this lift. |
| B3 | R264–267 and the interpretation in P63 | The two-dimensional residual equivalence fails for deficient initial span. Replace 2 by d+2−rank G, or add full initial affine span to the equivalence. |
| B4 | R157–162, S89–109, P73 and first verifier line 509 | E1 admits a straight expansion in dimension three. Retract the exclusion of Bezdek–Connelly Remark 1, including the printed success message. Keep the separation from the counting theorem. |
| B5 | R178–187, 198–220, 229–237 | Strict negativity needs positive intrinsic volume of Q. Discard the two tautological pair constraints in B, treat zero normals separately, and use current rank only for the current wall estimate. The barycentric statement requires a noncollinear triangle. |

### Non-blocking polish

- **NB1.** R12–14, 148–151, 164–176. Two failed disk tests do not make a particular influence set necessary. The key choice is to retain joint affine dependencies. The name of the interpolation is secondary.
- **NB2.** R33–37, 70, 86–97, 143–146. State finiteness, positive radii, the reduction for repeated initial centers, the use of moving centers in the wall formulas, and one enlargement protecting empty pairs and triples. The foot is defined even for an empty disk.
- **NB3.** R17–18, 222–227, 248–251, 322–330. Distinguish a kernel calculation from geometric sharpness. Update the open questions using the constructions below. A uniform enlarged current-rank test already follows from the proof.
- **NB4.** R26–27, 280–301 and S3–6, 149–152. Tighten test predicates, arithmetic guards, input checks and mutation diagnostics. Passing a fixed list of mutations says little about untested edits. The historical claims of source independence, previous warnings and resource use cannot be authenticated from this snapshot.
- **NB5.** R56–66, 303–330 and P26–82. Correct the scope of Remark 3 and the missing hypotheses in the source summaries. Limit unrestricted-problem status claims to what this submission proves.

R denotes `KNESER_POULSEN_599_REPORT.md`, S denotes `CLAIMS_SPEC.md`, and P denotes `PRIOR_ART_KP599.md`. All line numbers refer to the supplied versions. BC and G refer to the bundled papers, with printed page numbers below.

## 1. Integrity and independence

The first operation on the snapshot was its manifest check. All 28 entries passed. The final check also passed all 28, with identical transcripts in [before](review/integrity.before) and [after](review/integrity.after). These receipts establish agreement with the supplied manifest. They do not authenticate an external release. The source was only read. [The replay copy](review/suite/) and all generated files are local to this audit.

I derived the arithmetic and wrote [the independent core](review/exact.py), [extra witnesses](review/witness.py) and [falsification searches](review/search.py) from the mathematics and specified data before reading the submitted implementations. [The wall event search](review/events.py) uses a separate three-center discriminant. No mathematical check imports or executes submission code. Execution of the release and edited copies is confined to the separate software audit.

## 2. Interpolation and reduction to walls

**R1–54, S8–29.** Work with finitely many closed balls, fixed nonnegative radii, and the same labels at both ends. For unions delete zero radii. For coincident initial centers retain a largest ball, breaking ties arbitrarily. This preserves the old union and can only reduce the new one. A retained pair has a subset of its old influences, so ranks cannot increase and ownership requirements are inherited. This extends the distinct-center statement to the range needed for G. For the separate intersection comparison under global rank one can instead retain a smallest ball per initial location. A zero radius already forces zero intersection volume.

Put u=p_i−p_j, v=p'_i−p'_j just for this calculation. The lifted difference is
`((u+v+c(u−v))/2, s(u−v)/2)`. Its norm squared is
`((1+c)|u|²+(1−c)|v|²)/2` by c²+s²=1. Thus distances are positive and smooth after the reduction. A changed distance has derivative σ′(D′−D)/(2d_ij)>0 in the interior. The two-by-two transformation on each pair of coordinates has determinant −s/2. It preserves every affine relation in the interior, including those on subsets. Endpoint ranks can drop. Padding by D−2d zero coordinates costs zero or one dimension. The motion requires no generic position assumption.

**R68–84, S46–53.** Resume u as the common increment in squared radii. Orthogonal sections give the d-dimensional union with parameter u−|z|². The radial substitution contributes half the area of the unit sphere in 2k dimensions, namely π^k/(k−1)!. The slice volume vanishes far to the left and is continuous by dominated convergence on bounded parameter intervals, including when a ball becomes a point. Iterating the fundamental theorem gives the claimed kth derivative π^k V. Only the two endpoints need this regularity. The finite polynomial test checks the constants and differentiation, while this argument supplies the result for actual volumes.

**R86–109, 143–144.** For a moving pair use q throughout. In H the equality of powers reduces both ball tests to `|x−f|² ≤ ρ²+u`, with ρ² possibly negative. Any omitted constraint strictly violated on the enlarged disk has unshifted power below the common power, which is at most δ. This would witness an enlarged triple. Equality cannot exclude a point. The reverse contraction from the lifted centers to the initial centers takes a common witness to a common witness by Lipschitz extension, or directly by BC Corollary 7. Projecting to the initial plane only reduces distances.

Choose one δ>0 below half the minimum positive squared radius, further reduced to keep every initially empty pair and triple empty at level δ. Otherwise a bounded sequence of witnesses along enlargements tending to zero has a convergent subsequence giving a forbidden witness. Finiteness makes this uniform. Tangencies count as nonempty. This proves propagation even for unequal radii, strict containment and contacts of arbitrarily high multiplicity. An initially disjoint changed pair has zero wall throughout the interval of shifts.

Translate by f and put e=q_j−q_i. Then `H−f=(L∩e^⊥) ⊕ L^⊥`. All comparison normals belong to L, so the second factor is free. With a=ℓ−1, b=D−ℓ, the correct formula is

```
μ = (y ↦ |y|²)_# (Lebesgue measure on Q in dimension a)
m(u) = ω_b (K_b * μ)(ρ²+u).
```

For a>0 polar coordinates give exactly the stated density, locally integrable even when a=1. For a=0 the only nonempty Q is {0} and μ is the unit mass at zero. For instance take two centers ±e₁ and R=2. The disk parameter is 1 and the wall volume is ω_{D−1}(1+u)_+^{(D−1)/2}. An ordinary zero-dimensional density in (3.1) cannot supply it. When b=0, a=D−1>0 and the sphere of equality has measure zero, so the step convention is harmless. Empty disks and empty or lower-dimensional Q give zero in positive intrinsic dimension. External and internal tangencies require no division by the disk radius.

### The variation formula at a repeated facet

**R63–64, 111–124.** Both bundled statements print the familiar sum with pairwise distinct centers. Under the supplied definition of closed walls there is a pointwise exception. In dimension n≥2 take centers `−te₁, 0, te₁`, squared radii `2,1,2`, near t=1. At t=1 all three walls are the same unit disk in x₁=0. The middle cell has no interior. Pair speeds are 1,2,1. The printed sum gives 4ω_{n−1}, while the derivative is 2ω_{n−1}. Only the two outer hemispherical boundary patches contribute, each with projected area ω_{n−1}. Equivalently the middle ball adds nothing for t≤1 and only O((t−1)²) on the other side, since its excess has axial width and squared cross-sectional radius difference both O(t−1). The same event can occur at one interior instant of the interpolation by choosing the end separations on either side of 1.

Here is a direct repair that avoids perturbing the centers or radii.

1. At fixed shift the union volume is Lipschitz in t by enclosing each translated symmetric difference in a shell of thickness O(|Δt|). Its derivative is the sum of normal velocity fluxes on exposed sphere patches. To see this replace one ball at a time. Along an old radial direction θ the moving boundary advances by `Δt q'_i·θ+O(Δt²)` uniformly. The indicators of exposure to the other balls converge off their intersections with this sphere. Those intersections are surface-null for distinct centers. Dominated convergence in the signed shells gives the formula.
2. Apply zero total flux of the constant velocity q'_i on each full-dimensional truncated cell. The spherical part is exactly the exposed patch up to null sets. On an ordinary common facet the outward normal for i is e/|e|. Moving the two flat fluxes to the other side gives `(q'_j−q'_i)·e/|e|=d'_ij`. Lower-dimensional intersections of facets have zero wall measure. A cell without interior has no exposed patch of positive surface measure.
3. A multiple tie on positive facet area forces coincident bisectors and collinear centers. At an interior time (1.2) forces a common, time-independent ratio `q_l=q_i+α(q_j−q_i)`, with α different from 0 and 1. The bisectors coincide precisely when
   `R_l=(1−α)R_i+αR_j−α(1−α)d_ij²`.
   The common shift cancels. For a changed pair this happens at most once. For a persistent tie all distances in this triple are constant. Outside finitely many exceptional times, every multiply counted facet therefore has zero coefficient for every pair, including the actual adjacent cells. This also handles four or more ties and zero projected normals. Coplanarity alone causes no problem.
4. Integrate the almost-everywhere identity by absolute continuity. Wall volumes are jointly measurable by using local continuous orthonormal frames of e^⊥ and integrating indicators of the defining inequalities. A common disk bound and bounded speeds suffice for Fubini. No continuity of individual wall volumes in time is needed.

**Wall events.** For a fixed shift, the set of σ with a nonempty specified wall is an interval, possibly empty or a singleton. Combine witnesses and configurations at any two parameters by orthogonal concatenation with factors √(1−s), √s. Powers and squared distances interpolate. By distance congruence and projection to the new affine hull this gives a witness at every intermediate parameter. Thus a genuine gap followed by reappearance is impossible on this particular path. The argument concerns nonemptiness, not positive measure. As a test, move `(−1,0),(1,0),(0,0)` to `(−2,0),(2,0),(0,3)` with squared radii 2,2,3/2. The first wall is empty at both endpoints, yet has positive relative volume at σ=1/5. Its disk parameter there is 2/5 and the third power at the foot is 3/10.

### Distributional reduction and Theorem A

**R115–151, S55–64.** After integration in time, test against `(−1)^k φ^{(k)}` with φ smooth, compactly supported and nonnegative. The endpoint factors give exactly π^k times the integral of the d-volume gain against φ. On the right one integrates the distribution pairings with the nonnegative speeds. The bounded functions used for Fubini are the undifferentiated volumes times test derivatives. No pointwise bound on kth derivatives is assumed. Nonnegativity for each test implies the continuous endpoint gain is nonnegative everywhere on the shift interval.

For order r≥1 and β=b/2 the derivative of the one-sided power has the following cases.

| b | Order r |
|---|---|
| ≥2r−1 | Falling product times x_+^{β−r}, locally integrable and positive for x>0 |
| 2r−2 | (r−1)! times unit mass at zero |
| 2r−3 ≥0 | Strictly negative on x>0, with exponent −3/2 there |

Integration by parts through the last locally integrable power gives the first row. Differentiating the step gives the second. The third row only describes the restriction away from the singularity. Convolutions are locally well-defined since the factors have support bounded below. Taking r=k and ℓ≤d+2 gives b≥2k−2. Convolution with μ preserves positivity, including the atom case. Unchanged pairs vanish by speed. This proves A. At d=2, k=1, the step derivative covers b=0.

The inequality `jrank(S) ≤ |S|−1` recovers G Theorem 1.3 in d≥2 with the deletion argument above. His interior version follows separately by shrinking positive radii then taking limits. The strictness witness below even fails that interior count. In dimension one the usual interval argument is separate from A.

## 3. E1, E2 and wall sharpness

**R153–162, S89–109.** All 120 distances strictly increase. The disjointness rule follows by squaring only after checking D−R_i−R_j>0. The 45 remaining pairs include tangencies. The exact local ranks have frequencies 3,9,33 for ranks 1,2,3. The larger pairwise filter also has maximum rank 3. All seven cluster balls strictly contain (3/7,3/7,3/7), with largest squared distance 41/49. The exact N₀₁ also includes index 7 by tangency. Hence the count condition fails while A applies.

The global rank is 6. The standard lift has excessive span and the displacement vectors span three dimensions. But for v_i=p'_i−p_i one has
`min_{i<j} (p_i−p_j)·(v_i−v_j)=1`. Along p+tv the derivative of the squared distance is twice that initial dot product plus `2t|v_i−v_j|²`. This is a smooth expansion in dimension three, with piecewise constant affine dimension. BC Remark 1 and Theorem 1 apply directly. E1 separates A from the count condition, with no separation from existence of other small-dimensional motions.

**R164–176, S111–124.** The three lengths change as stated. The foot is x/2+1/x for x in [1,5/4], decreasing from 3/2 to 57/40. The squared disk radii are 7/4 and 3151/1600. For R_k=198/25 the power gap R_k−5−2f is constant on the candidate disk and changes from −2/25 to 7/100. The final actual wall is empty. For R_k=15129/2500 the minimum third power on the disk changes from 124/625 to −6839/40000. In both variants 1 belongs to the initial triple. These are genuine failures of initial disk propagation. Pairwise-overlap supersets already give another sufficient monotone test. The example does not prove a theorem with a weaker rank test false.

**R178–187.** On a full-dimensional compact Q strictly inside the disk there is uniform slack, so differentiation under the integral is valid. With b=2k−3 exactly one factor is negative and the last exponent is −3/2. The integral is strictly positive before multiplication. A point polytope in positive dimension would give zero. For explicit realization place the base centers at ±e normal to H with squared radii 1+ρ². For each inequality n·y≤c take a center n+αe of squared radius |n+αe|²+ρ²−2c, choosing α for positivity and distinctness. This gives exactly that constraint. A simplex with projected normals spanning d+2 dimensions gives affine rank d+3 after adding the base direction.

### A negative growing wall on the actual lift

For d=3, k=2 use the following eight labeled centers. The ± signs are paired in the same order.

| Initial | Final |
|---|---|
| ±e₁ | ±5e₁ |
| ±2e_s for s=1,2,3 | ±8e_s+w_s with w₁=e₂, w₂=e₃, w₃=−e₂−e₃ |

Write v for the six-coordinate lift at t=1/2 before padding. Set R=100+|v|² on the first pair and R=100+|v|²−1/10 on the others. All 28 comparisons are strict and all eight initial balls contain zero. Joint rank is 6. The foot is zero and ρ²=100. On the bisector in the six active coordinates the six inequalities are `2v_l·y ≤ 1/10`. Their normals sum to zero. Omitting one inequality at a time in the displayed order, the five equalities and the bisector have unique solutions with squared norms

```
287/400, 287/400, 397/800, 301/800, 193/800, 97/800.
```

Each omitted slack is 6/10. These are the vertices of a full five-simplex. Indeed the six slacks have constant sum 6/10 and the affine slack map has rank five. The simplex is strictly inside the disk, with one additional free coordinate in D=7. Thus m''<0 near shift zero and d′>0. Invertibility, positive dependence, positive volume and strict containment persist on a time neighborhood. This settles R326–327 for individual terms only. Even this example has only d+5 centers, consistent with a favorable integrated comparison.

## 4. Theorem B and the triangle identity

**R189–196, 229–237, S66–87.** Let a=D_ij, b=D_il, c=D_jl in this paragraph, with x=R_i, y=R_j, z=R_l. The pair is distinct. At f the power gap is
`z−x−b+(a+x−y)(a+b−c)/(2a)`. Multiplying by 2a yields

```
Φ = a(a−b−c) + (b−a−c)x + (c−a−b)y + 2az.
```

This displays swap symmetry and gives the claimed sign even if the foot is outside the segment or outside both balls. Ownership means **smaller power**, and is a comparison to the tied pair, with no requirement that the third ball win against every other label. In the cyclic sum each radius coefficient cancels. The remainder is `a²+b²+c²−2(ab+bc+ca)`. Its negative is `4ab−(a+b−c)²`, four times the two-vector Gram determinant, hence 16 times squared area.

Let h be the component of p_l−p_i perpendicular to the pair direction. For a noncollinear triple the in-plane radical center is f+λ_l h by orthogonal projection, with λ_l its barycentric coordinate at l. The affine power gap has gradient 2(p_l−p_i) and vanishes there. Thus Φ=−4aλ_l|h|². For collinear centers 0,1,2 with R=1, Φ₀₁|₂=−4 although the area vanishes and there is no common radical center. Even when bisectors coincide, barycentric coordinates need not be unique. Only the polynomial and its strict-sign obstruction are unconditional. All three positive is impossible even at zero area. With coincident centers use the polynomial alone, since the foot divides by a.

**R198–227.** Drop i,j from the list in Lemma 3.2. For each remaining index take
`n_l=proj_{L₀}(q_l−q_i)` and `c_l=(π_l(f)−π_i(f))/2`. The inequality is n_l·y≤c_l. Strict ownership gives c_l<0. A zero normal then means an empty wall. For a nonempty list of nonzero normals the admissible directions have every n_l·θ<0, and start at
`α(θ)=max_l c_l/(n_l·θ) ≥ min_l |c_l|/|n_l|>0`.
All greater radii work. The angular measure is nondecreasing and so is h since a′≥2. An empty list falls under the small-rank calculation.

On any wall with current ℓ≤d+2 apply A's kernel estimate, even if the **initial** rank fails (a). The implication in R218 from current rank to initial (a) is invalid. On the remaining walls a′≥2 and the zero extension of h has nonnegative distributional derivative. Taking r=k−1 above proves
`∂^k m = ω_b K_b^{(k−1)} * h′ ≥ 0`
at the translated argument for b≥2k−4, equivalently ℓ≤d+4. This includes b=0,k=2. In dimensions three and four the rank cap follows from 2d≤d+4, while the ownership test remains substantive.

For k=2 one may integrate over rays of the entire (D−1)-space. Each nonempty ray contributes
`((ρ²+u)_+^{(D−1)/2}−α^{D−1})_+/(D−1)`.
This gives precisely the missing convex-composition argument. A finite upper cutoff subtracts a similar expression. The negative kink belongs to that ray and may disappear after integration.

### Sharp limit of the radial argument

**R126–132, 222–227, S55–64.** C4B alone checks a coefficient. Taking h a positive step starting at 1 gives failure for the abstract kernel at b=2k−5, k≥3. If the kernel derivative were positive at any smaller nonnegative b, integrating over extra free coordinates would make it positive at this first failed value as well. For k=2 there is no smaller nonnegative b.

There is also a **geometric** obstruction. Take b=2k−5, n=d+3, and use a′=n+1 constrained coordinates. For ε>0 impose

```
x ≥ 1,     |y_j| ≤ ε(x−1/2),    1 ≤ j ≤ n.
```

All offsets in the ≤ convention are strictly negative, and the projected normals span the constrained space. Realize them with the preceding construction of ball centers. At disk parameter T divide the wall volume by ω_b(2ε)^n. The change y=ε(x−1/2)z averages over the unit box [−1,1]^n. By uniform continuity on compact ranges of T, the result converges locally uniformly as ε tends to zero to

```
∫_{1}^{∞} (x−1/2)^n (T−x²)_+^{b/2} dx.
```

Set T=1+u, x²=1+ut. For small positive u this equals u^{k−3/2} times a smooth factor positive at zero, by integration over 0≤t≤1. Its kth derivative is strictly negative just to the right of zero. Test on a nonnegative smooth function supported there. Distributional convergence forces the same negative pairing for sufficiently small ε. This establishes sharpness for general radial walls. It makes no assertion about necessity for a complete expanding configuration.

[Exact bounds](review/search.out) also exhibit negative kth forward differences for k=3,…,8. Here d=2k−1, h=10^{−k−2}, ε=h², u=jh for j from 0 through k. With v=x²−1 the normalized weight, after another fixed positive scaling, is `(2x−1)^n/x` between 1 and (1+kh)^n. The squared transverse radius costs at most nε². Integrating the remaining power bounds the rescaled values between `(u−nε²)_+^{k−3/2}` and `(1+kh)^n u^{k−3/2}`. The upper endpoint of the signed difference enclosure is negative in every case. The enclosure uses integer square roots at scale 10³⁶.

### Complete separation of B from A

**R239–251, 324–325 and S133–147.** E4 is local only. All 21 pairs strictly expand, all balls share zero, and rank is 6. The exact five minima of Φ for pair 01 are 192/25 twice and 184/25 three times. Only one of 21 high-rank pairs passes. The quadratic test is correct by checking both endpoints and, only for an interior minimum, the discriminant condition 4AC>B².

For a complete example let m=3 or 4, d=m+2, and fix anchors 0,e₁/2,e₂/2. Assign the first m directions u in (e₁,e₂,−e₁,−e₂) distinct axes w in (e₃,…,e_d). For each direction use the following pair, fixing A and changing only B.

```
A = 2u+w/10       B = u+w/10       B' = u−w/10
R_x = 10^6 + |x|² + Z_x,      Z_A = 100, all other Z_x = 0.
```

All balls contain zero. Orthogonality shows only matched AB distances change, from square 1 to 26/25. The fixed centers span dimension d, and the m displacements give independent extra directions in the paired space, hence joint rank d+m. Thus all changed pairs fail A.

At parameter σ the lifted A,B are `a=(A,0)` and `b=(u+(1−2σ)w/10, √(σ(1−σ))w/5)`. Their norms are constant. Larger score `2x·f+Z_x` for a lifted center x means smaller power. The foot is

```
f = a−λ(a−b),    λ=(52+σ/50)/(1+σ/25),    50≤λ≤52.
```

The common score is `108+1/50−(4+σ/25)λ < −91`. All other pair directions have nonpositive dot product with u, and their private axes are orthogonal to w. Their scores are at least zero. Anchor scores are at least −50. This proves strict ownership throughout the closed interval. At σ=1/2 the wall point (w,501w) has matched scores 100+1/5 and every other score at most 100. Its common power is −3745491/5. Hence each moving wall contains a relatively open patch, persisting locally in time. In dimension six the ranks are exactly d+4 and b=2k−4. This answers the global existence question, including the critical rank. These examples separate conditions, without excluding other proofs.

A smaller separation in d=3 is also possible with an empty radical disk. Write e,f,g for the coordinate vectors. Use 0,e with squared radii 25,1, then x=3e/2, x±f/4, x±g/4 with squared radii 1/100. Double all centers, adding e/100 to the doubled x, f/100 to 2(x+f/4) and g/100 to 2(x+g/4). All pairs strictly expand. Only the first pair needs (b), with rank 6 and minimum Φ=4079/200. The five small balls are initially disjoint from each other and inside the first two. Here strict containment makes the separation less informative. [Witness calculations](review/witness.out) cover all three dimensions.

## 5. Gram differences and motion

**R253–278, S31–44, 126–131.** Let X,Y have centered position columns. Double centering kills both terms in D coming from individual squared norms, giving G=−JDJ/2. The paired affine rank is the rank of the vertically stacked X,Y. Its kernel is ker G ∩ ker G′, also ker(G+G′) by positivity. Orthogonal complements give the column-space formula. On ker G the difference is positive semidefinite with kernel exactly this intersection. A complement has dimension jrank−rank G, proving the positive inertia bound by the maximal-positive-subspace characterization. Interchange endpoints and negate the form for the negative bound. Either hypothesis of C3 gives jrank≤d+2. In particular either inertia count at most two suffices.

| Data | rank G | rank G′ | joint | inertia of G′−G | rank of difference |
|---|---:|---:|---:|---|---:|
| E1 | 3 | 3 | 6 | (3,3,10) | 6 |
| E3 | 3 | 3 | 6 | (3,3,1) | 6 |
| E3b | 3 | 3 | 5 | (2,2,3) | 4 |
| E4 | 3 | 3 | 6 | (3,3,1) | 6 |

In E3 before each phase the moving coordinate is 2 and all competitors have that coordinate at most 1. The squared-distance derivative is positive for moving pairs and zero elsewhere. E3b stops after two phases and separates the inertia test from rank ≤2. E3 admits a motion already in dimension three and fails both unadjusted inertia alternatives and the global rank test.

**Counterexample to the equivalence in C1.** In dimension three take initial centers j e₁, j=0,…,4, and final centers 0,10e₁,10e₂,10e₃,−10e₁ in that order. Every distance grows. Initial rank is 1 and joint rank 4≤5. The minimum residual dimension is 3. In general project the paired direction space onto the initial direction space of dimension r and choose a linear section. Its graph gives an affine map after translation and extension, leaving residuals in the vertical kernel of dimension jrank−r. Conversely any affine graph plus a residual space of dimension h bounds joint dimension by r+h. This proves the exact replacement for B3.

BC Remark 1 needs the **dimension** of the evolving affine span piecewise constant. One can also realize the distances in d+2 dimensions directly. On the fixed interior column space of G+G′ take the positive square root of (1−σ)G+σG′. It is smooth inside and continuous at the ends. Embed this space isometrically, and align endpoints with rigid motions, possible by proper rotations because both endpoint spans have positive codimension. Necessity for this particular distance interpolation follows from interior Gram rank. The literal union of all moving spans need not fit in one fixed small subspace. [Cheng, Tan and Zheng](https://arxiv.org/abs/1107.0140) rule out a universal additive dimension bound independent of d. They do not rule out characterizations of existence by other invariants.

## 6. Source and novelty audit

**R56–66, 303–330 and P1–82.** I read both bundled texts, including their proof sections. The [BC preprint](review/suite/prior_art_sources/bezdek_connelly_math0108098v1.pdf) has 12 pages and the [G article](review/suite/prior_art_sources/gorbovickis_cdm_9_1_2014.pdf) has 10. Both full digests agree with P12–13 and the manifest. BC is the 2001 preprint version. G p. 10 gives the 2002 journal citation. G p. 1 confirms volume 9, issue 1, pages 1–10, 2014, with receipt and revision in 2010 and 2014. The [central-set article](https://arxiv.org/abs/1511.08134) is a separate work on other special cases.

| Submission lines | Primary text | Finding |
|---|---|---|
| P18–24, 28–35 | BC pp. 2–4, 9–10 | Lemma 1 gives the analytic lift. Section 2 explicitly relates it to Alexander. Theorem 1 gives both inequalities under a piecewise smooth expansion in d+2. Remark 1 permits a larger ambient space with the stated dimension property. Corollaries 3 and 4 cover planar displacement subspace and N≤d+3 for arbitrary expansions. Corollary 5 requires an expansion and a common λ>1. |
| P16, 36–38 | BC pp. 5–9, 11 | The closed nearest and farthest cells, clipping, Corollaries 6–7, common shift and Lemma 7 support the reductions. Theorem 3 concerns weighted boundary measure. Remark 3 is about opposite signs of mixed derivatives of the **total** volumes expressed as weighted sums. It does not demand positivity of every wall. Theorem 2 has the counting caveat in §2 above. |
| P40–45 | G pp. 1–4, 6 | Theorem 1.3 counts other balls separately meeting each closed pair intersection. They need not all share one witness. Corollary 1.4 uses common interior points. Theorem 1.5 restates the small-cardinality result. Theorem 2.2 prints the union formula. Lemma 3.1 reformulates BC Corollary 6 and Corollary 3.2 iterates it. Proposition 4.2 supplies shift-independent cells. |
| P46–50 | G pp. 4–10 | Lemma 3.3 requires n≥3, k≥0. Its proof really uses a subspace containing the halfspace normals. For walls use n=d+1 and replace k by k−1. Lemma 4.3 separates boundedness from continuity under affine independence. Lemma 5.1 and Corollaries 5.2–5.3 use that continuity, Alexander's path and Kirszbraun. The final proof deletes duplicates, chooses d+2k≥N−1, perturbs both endpoints to affine independence, then passes to the limit in (5.3)–(5.4). |
| P14–15, 52–57 | [Cheng–Tan–Zheng abstract](https://arxiv.org/abs/1107.0140) and [Aishwarya–Li, version 2](https://arxiv.org/abs/2609.07041v2) | The former gives (d+1)² points and a dimension lower bound of 2d. The latter describes full preservation through dimension two and partial results above it. Neither is needed for the two proofs. |
| P59–82 | Comparison below | The claimed history of the original search is outside the evidence. The mathematical existence question has the answer in §4. |

G's normal-subspace observation already supplies much of the static geometry of A. The new step relative to the bundles is to use the dimension of the particular local span along the unperturbed interpolation and to test time integrals in the radius variable. The proof works without G's independence perturbation. E1 proves strict inclusion of the **hypotheses** in the common dimension range, after the elementary reductions. This is a refinement of known machinery.

A time-local version of the same argument is immediate if a common shift interval works, the integrated formula holds, and enlarged current sets satisfy the rank bound almost everywhere on pairs of positive speed. On this lift a violating initial triple set persists for some positive time after strict enlargement. All initially nonempty triples have witnesses with strict enlarged slack, and interior joint rank is fixed. Thus merely using the enlarged sets in R328–330 cannot rescue a violating changed pair. Other motions or a different limiting argument would be separate questions.

For context, [Wu–Peng](https://arxiv.org/abs/2612.00056) address d+4 **balls**. [Arman, Bondarenko, Prymak and Radchenko](https://arxiv.org/abs/2611.41086) address d+5 balls and a common-boundary intermediate configuration. Their [Lemma 2.1](https://arxiv.org/pdf/2611.41086#page=4) already states the endpoint integral and their [Remark 4.3](https://arxiv.org/pdf/2611.41086#page=9) distinguishes individual and time-integrated convexity. These comparisons do not identify either submitted local condition with a cardinality theorem. A [separate preliminary spherical-cap manuscript](https://hexagonmath.org/2612.04790v1) claims general comparisons. I have not refereed it and make no determination about that claim. The defensible release statement is that **this submission** does not resolve unrestricted KP. The attribution to the originating problem is treated as supplied, without an independent priority finding.

| Item | Grade | Reason |
|---|---|---|
| BC motion, global dimension argument C1, endpoint reduction, A1, propagation | N0 | Explicit or immediate in the cited work |
| Gram identities, rigidity of the interpolated rank, triangle algebra | N0 at the level of method | Elementary linear algebra and weighted-center geometry. No priority claim for the specific notation |
| A, B and their distributional implementation | N1_provisional | I found no identical local statement in the two papers. The individual ingredients are close to their proofs |
| A2, A3, use of the triangle obstruction, inertia packaging C3 | N1_provisional, minor | Useful refinements or examples. C3 has the substance of the global dimension argument |
| E1, E3, E3b, E4 | Illustrations | They do not by themselves establish priority or a new unrestricted volume comparison |

## 7. Independent verification and attempted falsification

All exact comparisons use integers and rational arithmetic. The square-root enclosures use integer square roots, with the next integer giving an upper bound. The only shared mathematical inputs are the supplied definitions, data and prescribed sample stream.

| Claims | Independent method and result |
|---|---|
| S20–29, C1 | After clearing denominators the scalar identity is quadratic in the two differences and degree at most four in m. Three homogeneous coefficient tests at five m values determine it. The specified four parameters were also checked on every pair, adding E3b for a total of 732 pair tests and 16 rank tests. |
| S31–44, C2 | Primitive integer rows and difference coordinates for ranks, centered products against distance averages, rational bilinear-form orthogonalization for inertia. If all diagonal entries vanish with a nonzero cross term, the sum of the corresponding vectors gives a nonzero pivot. Compare positive plus negative counts with an independent rank. |
| S46–64, C3–4 | Exact polar products through k=10, substitution and integrated polynomial coefficients through k=6, and all 471 coefficient cases through k=12, including the two delta thresholds. |
| S66–87, C5 | The 28 inputs 0, e_i, 2e_i, e_i+e_j for i<j determine all coefficients of a total-degree-two polynomial in six variables. Both identities vanish there. The specified 40 spatial and 30 planar draws end at states 1751560842 and 1367191900. No skipped draws. Perpendicular projection recovers the radical-center coordinate independently. |
| S89–147, C6–9 | Actual triple tests as well as the conservative filter, exact closest powers on collinear disks, phase velocities, and quadratic minima with an extra evaluation. See §§3–5. |
| S149–152, C10 | Separate syntax inspection of all four originals and targeted edit probes below. |

For exact triple feasibility minimize the maximum of the powers. This coercive convex function has a minimizer in the convex hull of its active centers, since zero is in the convex hull of the active gradients. Choose an affinely independent active subset spanning it convexly. Its equal-power point in that affine hull is the minimizer. Enumerating all independent subsets, evaluating the full maximum on each solution, and taking the minimum is therefore exact even for tangencies or redundant constraints. The test threshold is the minimum common squared-radius increment. It is monotone under expansion by contraction of witnesses.

[Core results](review/exact.out) record 1,848 checks, and [referee witnesses](review/witness.out) record 350 including successful falsifications of the auxiliary assertions. [Randomized results](review/search.out) record 21,074 checks at seed 590023. The counts describe program predicates, not independent theorems.

- In 450 collinear three-dimensional comparisons, I integrated the upper envelope of the positive disk-area quadratics exactly after removing π. Splitting at all endpoints and pair crossings gave 266 strict gains and 184 equalities, with no loss.
- In 125 expansions including collinear, coplanar, unequal-radius and common-power data, 2,725 triple thresholds were checked at the initial, lifted and final configurations. There were 1,094 losses before the sampled interior time and 915 persistent through the end. There were 1,134 tests of a strict cutter at a real disk foot. Rank and inertia tests also covered arbitrary second endpoints.
- Of 1,000 random weighted triples, 335 were collinear. The cyclic obstruction held whenever the three feet were defined. In 160 ownership trials the exact minimum rejected 100 cases and accepted 60. Ten randomized complete high-rank families passed B with active walls.
- All 800 tested favorable kernel differences had certified nonnegative enclosures. The 400 strictly interior A3 samples had negative upper bounds. In 36 additional expanding simplex examples the full vertices, slack, balance and strict negative sign were certified. Six cone tests challenge the next radial rank.
- [Wall events](review/events.out), seed 10991, cover 1,433 expansions including the explicit transient wall. At each level with a single cutter, put S=4aR_i−(a+R_i−R_j)² and C=16 Area². The wall is empty exactly if S<0 or if Φ>0 and Φ²>CS. This follows by minimizing the affine gap over the disk. Across 30,093 levels there were 357 observed births and 517 deaths, with no gap in the 1,011 nonempty traces.

These searches did not falsify A, B or the full-dimensional version of A3. General high-dimensional volume comparisons rely on the proofs. The search uses exact comparisons and covers only the indicated families. The [repeat checks](review/run_checks.sh) reproduced all four [mathematical transcripts](review/repeat.out) byte for byte.

## 8. Submission software and parity

**R26–27, 280–301, S3–6, 149–152.** The [syntax inspection](review/inspect_submission.py) and [probe results](review/inspection.out) cover every submitted source, including both harnesses. There are zero executable assertions, inexact or complex literals, direct inexact conversions, division operators or floor-division operators. The mutation strings contain deliberate violations as data. All executed exponent sites in the original verifiers have nonnegative integer exponents. No dynamic evaluator or exception-based arithmetic fallback was found. Both verifiers import only the three listed modules. Their allowlists admit one additional module as S152 permits. Neither verifier parses S as a runtime input. The second also reads the first for hygiene. Distinct rank, inertia and polynomial methods are evident, but a history of zero shared code cannot be established by inspection.

| Location | Finding |
|---|---|
| First verifier 15–29, 35–158, 162–224 | Boolean coercion accepts arbitrary truthy objects. Paired iteration can truncate unequal lengths. Row elimination and symmetric pivot repair produce the correct active Schur complements. The negative pivot-repair sign branch is unreachable when every active diagonal is zero. No effect on these data. |
| First 227–305, 309–429, 432–501 | Sparse polynomial arithmetic, interpolation, double centering, differentiation and falling products agree with S. The two polynomial identity checks use a separate symbolic expression for Φ. The scalar foot tests link its formula to actual powers. The integration check alone cannot detect a changed lower limit after k derivatives. |
| First 504–604, 607–646 | C6b prints an inference it never tests. C6c prints the pair count but originally checks only the rank maximum and bound. E2 checks less than its length label. E3 phase direction follows from reading the fixed update. E4 correctly handles an interior quadratic vertex. Direct syntax tests miss aliases and implicit negative integer powers. Success compares with the number executed, allowing skipped sections. |
| Second verifier 21–127, 131–223 | The result collector also coerces truthiness. Integer conversions of scaled rows are exact on the data, but the elimination remainder is discarded at lines 60–61. Require zero remainder. The characteristic recursion is correct. For a real-rooted polynomial, after removing zero roots the two sign-variation bounds sum to at most its degree and the root counts sum to that degree. Thus both bounds are exact. The identity-matrix Boolean conversion is intentional. |
| Second 226–379, 382–465, 468–496 | The grid determines the low-degree identities, and the planar determinant formulas agree. The E2 expansion at line 411 compares literals disconnected from the data and omits the fixed length. The witness uses precomputed distances. C6c does not check the count. The E4 coefficient expansion is valid. The final count also depends on executed sections. |
| Mutation harness 20–131 | All 53 old patterns occur exactly once and all edited sources parse. The original predicate accepts crashes or changed output alone and discards child stderr. Its cleanup suppresses errors. A [stricter replay](review/original_mutants.out) on the original verifiers confirmed all 53 actually report a failed check with status 1 and empty stderr. The mutation children always use the base mode. |
| Parity harness 14–57 | It records return codes, stderr sizes and output hashes. The audit independently required the nine prescribed combinations, compared output bytes directly and checked archived receipts. The supplied runner rebuilds its environment, so the audit passed a local scratch directory directly to each original entry point. The revised runner also keeps temporary directories local. |

The [additional probes](review/inspection.out) accepted edits substituting truthy integers, a Boolean coordinate, an implicit inexact power, an aliased conversion, a new generator seed and an altered displacement. Changing the strict disjointness test to exclude tangency passed both verifiers. Only the first transcript changed in that test. Removing a section also passed with a shorter transcript. These are gaps in edit detection, not evidence of inexact arithmetic in the pinned originals. The [revised probes](review/candidate_inspection.out) reject all eleven applicable edits. One old coercion pattern is gone. No finite syntax filter guarantees the behavior of arbitrary rewritten code.

### Replay receipts

Each entry ran with `-I -B`, `-I -O -B`, and `-I -B -W error`. In every row, each of the three runs exited 0 with zero stderr bytes and identical stdout, including the final newline.

| Entry | Original stdout bytes per run | Patched bytes per run | Result |
|---|---:|---:|---|
| First verifier | 5,401 | 5,390 | 77/77 |
| Second verifier | 4,133 | 4,133 | 76/76 |
| Mutation harness | 3,557 | 3,557 | 53/53 killed, zero invalid |

The [independent replay](review/replay.py) produced an [original run record](review/replay.out) that agrees with every archived byte and all nine recorded hashes. The [candidate run](review/candidate_run.out) and [fresh patched replay](review/patched_replay.out) both passed 9/9. The first verifier's corrected E1 message accounts for the changed receipt. The submission checks do not certify the analytic arguments or the new referee examples.

## 9. Tested repair

[The complete patch](review/candidate_hardening.patch) is relative to a writable copy of the submitted root, with one leading directory component to strip. It includes all three texts, four sources, affected receipts and a regenerated manifest. I applied it with zero context fuzz to a fresh copy, verified all 28 entries, compared that tree with the candidate and repeated the nine executions. See the [application record](review/patch_application.out) and [patched report](review/patched/KNESER_POULSEN_599_REPORT.md). The patch adds the active-wall, negative-derivative and cone examples separately from the original certificate counts. It was not applied to the source snapshot.
