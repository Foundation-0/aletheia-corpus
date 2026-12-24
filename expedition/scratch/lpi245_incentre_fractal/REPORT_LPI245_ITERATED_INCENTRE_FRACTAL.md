# LPI-245 | Iterated incentre lattices
**Executive summary · 21 December 2026 · WEIGHTS=0**

The square supports an infinite three-way construction. Its edges become dense, yet its vertices leave permanent holes. Area and triangle counts see different limiting shapes.

| Question | Law-4 verdict | Finding |
|---|---|---|
| Which centre? | VERIFIED | I bisects angles. G preserves equal areas. O gives two right halves and fails on obtuse inputs. |
| Similarity classes | VERIFIED | (3^k+1)/2. Depth 8 has 3,281 classes per square. |
| Fattest orbit | VERIFIED | π/7 sustained, π/4 at a single limit point. Repeating 123 realizes the heptagonal cycle. |
| Typical shape | VERIFIED | Counts converge to the gasket law. Area converges to a mixture of uniform edge laws. |
| Ink and closure | VERIFIED | Θ(2^k) length. Closure dimension 2. Vertex coverage fails. |
| Unit square, unit bars | VERIFIED | Wired left-to-right conductance 1+2(5/3)^k. Opposite corners give half. |
| Four points | VERIFIED | Squared-resistance tripod test changes sign at k=2 on the hub and three first dots. |
| Higher dimensions | FALSIFIED/OBSTRUCTED | Old dihedrals halve. New ridges already escape rational multiples of π in 3D. |
| Merge 1 · solver | VERIFIED_UNLOCK | Exact linear arithmetic on this hierarchy. Cotangent condensation is exact. Tidepool deployment remains a bridge. |
| Merge 2 · spherical mesh | FALSIFIED/OBSTRUCTED | Permanent covering floor. Matched Fibonacci samples win both spacing measures at k=2..5. |
| Merge 3 · binary indexing | VERIFIED_UNLOCK | d+1 a power of two gives exact local bit addresses. Equal area and rational angles do not follow. |
| General lattice folds | PARTIAL/BRIDGE | D roots occur as differences. No general motion to D or E follows from subdivision. |

**Decision.** Use the hierarchy for elimination and angle experiments. A covering application needs an additional operation that splits old edges or moves points.

## 1. Starting geometry and evidence

Public source anchors are the lattice study's README, research/1-mechanics.md, research/3-culture-cognition.md, results/radius-ratio/PROOF.md, results/rigidity-nd/PROOF.md, papers/source/main.tex (elastic theorem), and studies/maraldi-rhombic-dodecahedron-exact/README.md. The three cartography records provide the Schur, tripod and V120 context. The metric convention follows continuum/studies/curvature-triad-and-transform-crossover/STUDY_REPORT.md. Tidepool's src/pressure.hpp contains a dense factor and batched triangular solves. The inspected material did not establish the requested general folds or supply full LPI-243/244 or P1-P5 statements. The tests below address their specified mathematical claims. No priority, production or general PDE claim is inferred.

**Two scales.** Coordinates use the side-two square unless explicitly rescaled. Electrical inverse lengths and ink use the unit square. The diagonal seed in one sector is A=(0,0), B=(1,1), C=(1,-1). Write q=√2, t=2−q, δ_S=1+q. The pyramid wall and base distances satisfy t/q=1−t=q−1=1/δ_S. Thus I=(t,0), and the four dots are ±t e_i. In [0,1]² these are (1/2,1/2) ± (t/2)e_i.

In d dimensions the repository takes cones from the origin to the 2d cube facets. Its separate contact framework has joints 2z ± t e_i and bars of length qt=2(1−t), inside each cross-polytope and across neighbouring faces. The mirror-wall hypothesis H1 gives tangency. The hole/ball ratio is (t−r)/r=q−1. For relaxed unit axial springs the stated C11 and C12 are 4(d−1)²/(d²2^d) and 4/(d²2^d), hence ratio (d−1)², with the d=2 bulk-only exception to full stiffness. Neither the red spokes nor their descendants are that spring graph.

**Centre obstruction.** Let a,b,c be opposite lengths. Positive barycentric weights (a,b,c) give I since the three base times height formulas have common height r=2Δ/(a+b+c). Equal distances to intersecting sides give the internal bisectors. The centroid G uses weights (1,1,1), stays rational on this seed and divides area by three each time. Strict interiority alone permits any positive weights. Among these three choices only I bisects all angles.

Put a side at (±u,0) and the opposite point at (v,h), h>0. The circumcentre has height (v²+h²−u²)/(2h), whose numerator is the dot product at that vertex. This proves the right and exterior cases, and the acute case by testing all sides. On ABC, O=(1,0). Deleting the zero-area child gives two similar right triangles forever, with conforming midpoint splits here. On IBC, O=(2,0), across the tile boundary. An equilateral tiling starts successfully, but three 120° children per face obstruct the next step. For vertices (0,0),(2,0),(1,√3) the first centre is (1,√3/3) and the lower child centre is (1,−√3/3). More generally three interior sectors sum to 360°, so at least one is ≥120°. Voronoi duality joins neighbouring circumcentres across Delaunay edges and gives no guarantee of three interior children.

No interior rule avoids all slivers. Follow the child retaining one fixed edge. At each step one can also force a small angle by retaining the smaller of the two sectors cut at a fixed vertex, giving ≤A/2^k. The Fermat point sticks at an angle ≥120° because the sum of the two unit directions has norm ≤1, the subgradient criterion at the corner. The orthocentre is the right vertex on the seed and exterior on obtuse triangles. An equal-child-inradius rule also faces the sector and small-angle bounds.

With aspect defined as longest side divided by its altitude, the exact maxima are 2 cot(π/(4·2^k)) for I and 2·3^k for G. The first equals the upper bound from summing cotangents of the two smaller angles. The second follows from diameter monotonicity and equal areas. Repeatedly preserving BC attains both. At k=8 they give 651.896602 and 13,122.

## 2. Angle dynamics and exact fields

Use angles in units of π. Slot i always replaces the vertex opposite the retained side. The two old angles halve and the new one is (1+x_i)/2. Thus T_i(x)=(x+e_i)/2. Starting from (2,1,1)/4, the numerator vector at denominator 4·2^k is

    (2,1,1) + 4 Σ_{j=0}^{k−1} 2^j e_{w_j}.

Modulo four distinguishes the first slot. Binary expansion recovers the whole word. Swapping the other slots fixes only the constant first-slot word. This proves the class count, also for k=0. At denominator 8 the sorted triples are 116 once and 125 twice. At denominator 16 they are (1,1,14) once and (1,2,13), (1,5,10), (1,6,9), (2,5,9) twice each.

**Periodic classification.** The fixed point after reading w from left to right is Σ 2^j e_{w_j}/(2^L−1), by summing the affine maps. Cyclic rotations give all phases. The denominator may cancel. Constants give a vertex, alternation gives (1,2,0)/3 and 123 gives (1,2,4)/7. The latter angles are realized by gaps 1,2,4 on a regular heptagon. These are limits along nested addresses. Forward iteration generally cycles through several labelled shapes.

| Primitive period | Necklaces with labels | Best orbit minimum / π | Best single phase / π |
|---|---:|---:|---:|
| 1 | 3 | 0 | 0 |
| 2 | 3 | 0 | 0 |
| 3 | 8 | 1/7 | 1/7 |
| 4 | 18 | 1/15 | 1/5 |
| 5 | 48 | 1/31 | 7/31 |
| 6 | 116 | 5/63 | 5/21 |
| 7 | 312 | 9/127 | 31/127 |
| 8 | 810 | 1/15 | 21/85 |

Any three consecutive symbols omitting a slot drive it to ≤1/8. Avoiding that forces every block of three to be a permutation and hence period three. This proves the global sustained optimum 1/7, including for liminf since finitely many defects leave a periodic tail. At any single point of the attractor a coordinate is ≥1/2, so the minimum is ≤1/4. The bound occurs at (1/2,1/4,1/4), given by binary allotments .1, .01 and .001111… . Finite repetitions of long prefixes approximate it. Odd denominators preclude periodic equality. The original seed's early steps can lower the all-time floor before convergence.

**Coordinates.** Let h=|IB|=√(4−2q)=t√(2+q). On IBC the new centre is ((t+h)/(1+h),0). On AIB it is (t(1+q)/(2+h),t/(2+h)). Reflection and rotation finish the list. SymPy's primitive irreducible polynomials for these three nonzero coordinates in order are

    X^4 − 8X^3 + 12X² − 4
    2X^4 − 8X^3 + 8X² − 1
    2X^4 + 8X^3 − 16X² + 8X − 1.

Each generates Q(√(2+√2))=Q(cos(π/8)). In general the full coordinate field at k is Q(ζ_{2^{k+2}})^+ of degree 2^k, starting at Q. Indeed all line directions are multiples of π/2^{k+2}, inductively by bisection. Their finite slopes are in that field by the double-angle formula, and intersections preserve it. The axial path has x=1−tan(π/2^{k+2}) by bisecting the base angles, which recovers cos(π/2^{k+1}). The field with index k+3 can accommodate unit direction components. It overestimates the coordinate field. The heptagon's 2cos(π/7) has irreducible cubic X³−X²−2X+1, outside this tower.

## 3. The two measures and the ink

The exact transition for a uniformly sampled material point is p_i=sin(πx_i)/Σ sin(πx_j), by the common altitude and sine law. For counts it is 1/3. For each sorted triple the exact mass is the sum over its one or two words of the product of these p_i at successive prefixes. This is also a compact exact radical representation. The JSON spectrum includes all sorted numerator triples, multiplicities and certified mass intervals, and the minimum-angle marginal. The integer interval oracle uses 10^52 fixed-point units, half-angle square roots and directed division. Decimal entries below are rounded.

| k | Classes | Count mean min / π | Area mean min / π | Area fraction min ≥ π/8 | Unit-square ink |
|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 1/4 | .250000 | 1 | 6.828427 |
| 1 | 2 | 1/8 | .125000 | 1 | 12.329569 |
| 2 | 5 | 11/144 | .069458 | .111324 | 23.635718 |
| 3 | 14 | 59/864 | .043692 | .059988 | 46.670137 |
| 4 | 41 | 347/5184 | .028822 | .041080 | 93.336322 |
| 5 | 122 | 2075/31104 | .019375 | .027984 | 187.518564 |
| 6 | 365 | 12443/186624 | .013121 | .019043 | 377.093801 |
| 7 | 1094 | 74651/1119744 | .008912 | .012957 | 757.969734 |
| 8 | 3281 | 447899/6718464 | .006060 | .008817 | 1522.180803 |
| 9 | 9842 | 2687387/40310784 | .004123 | .005999 | 3054.108001 |
| 10 | 29525 | 16124315/241864704 | .002805 | .004082 | 6122.958135 |

**Count law.** Independent uniform symbols allocate each successive binary place to a coordinate, giving the equal-mass Sierpiński gasket law. The three half-scale pieces have disjoint interiors and meet at points, so the support and uniform measure have dimension log(3)/log(2) by the 3^k covers and bounded overlap at scale 2^−k. The last of three symbols first seen in the binary expansion determines the minimum coordinate. Its arrival time τ is 1 plus independent geometric waits of parameters 2/3 and 1/3 on {1,2,…}. Hence E min=(4/3)E 2^−τ=1/15. The limiting fraction ≥1/8 is 2/9 from the first three distinct symbols, also the exact finite count at k≥2 on this seed. Long missing-symbol runs drive the pathwise liminf to zero almost surely.

**Area law, proof of the limit.** Sort coordinates m≤b≤c. If the smallest is chosen, the next minimum is b/2, otherwise m/2. Since sin(πc)+sin(πm)≥sin(πb) and sin(πb)≥2b, p_m b ≤ πm/4. Thus E[m'|x]≤ρm with ρ=(1+π/4)/2<1. Summability gives m→0 almost surely.

To identify the boundary law, each p_i≤1/2 by triangle inequality. If b<ε, one coordinate exceeds 1−2ε. For r with 2ε<2^−r this requires r identical recent symbols, probability ≤3·2^−r once k≥r. Off this event p_m≤πm/(4ε), and the two remaining probabilities are each within p_m of 1/2. Take ε=ρ^{k/2} and r the largest integer satisfying the strict bound for large k. The expected total variation cost of replacing the step by a fair choice of the two larger slots is summable. Couple using fresh fair bits at each step, breaking ties consistently. With probability tending to one, after any sufficiently late deterministic time there are no further discrepancies. The omitted slot then stays smallest and the other slots receive complementary fair binary digits. Equivalently, compare the entire tail with the fair chain started at that time, with error at most the sum of the remaining costs. This proves weak convergence to a mixture of uniform edge laws, with weights equal to the probabilities of eventual omitted slots. Sorting removes dependence on these weights. The limiting measure has dimension one and no vertex atoms. This is slivering without collapse to a single corner. No complete multifractal spectrum is claimed.

**Numerical check.** Seed 245, 100,000 paths per law. At k=20 the sample mean minimum in π units, fraction ≥1/8 and fraction with maximum >.99 are (.0663033,.22081,.00172) for counts and (.00005032,.00003,.02001) for area. The last entry approaches .02 under the edge law. Rare-event estimates have large relative uncertainty.

**Exact ink recursion and growth.** For each face with angles A_i in radians and sides a_i, put D=a_i/sin A_i and d_i=2D sin(A_j/2) sin(A_l/2)=|Iv_i|. Child i has sides (a_i,d_l,d_j) in slot order i,j,l. Start at (1,1/√2,1/√2), L_0=4+2√2. Add Σ_faces Σ_i d_i at each step. Equivalently if P_k sums all face perimeters, L_k=(P_k+4)/2. These finite radical recursions count each edge once.

For tangent lengths u_i from each vertex, Σu_i equals the semiperimeter and d_i=√(u_i²+r²) lies between u_i and u_i+r. Therefore 0≤P_{k+1}−2P_k≤6Σr. Disjoint incircles and Cauchy give Σr≤√(4·3^k/π). Thus P_k/2^k converges to a finite positive constant. The union of all finite edges has Hausdorff dimension 1. Every child area fraction is <1/2, so the maximum inradius tends uniformly to zero. Every point approaches some edge, even though BC survives unchanged. The closure is the whole square, of Hausdorff and box dimension 2. The unclosed union also has box dimension 2.

## 4. Tiling, Schur flow and four points

On the plane the periodic densities per tile, or counts on the one-tile torus with multiplicities, are (V,E,F)=(2,6,4)·3^k. Each face adds one vertex, three edges and two net faces. Hence χ=0 and the dual is cubic, replacing each old dual vertex by a three-cycle with the external edges reattached. Per tile one original grid corner has degree 8·2^k, one hub has 4·2^k, and 4·3^{j−1} points born at j have 3·2^{k−j}. Every old incident triangle adds one neighbour. A 3×3 quotient verifies these identities without loops. The isolated disk has (2·3^k+3,6·3^k+2,4·3^k), χ=1. Each seed triangle independently generates a planar 3-tree. The square frame is a wheel with a chordless rim, so neither the entire disk nor the torus is a 3-tree.

For edge weights c_i from a new centre to each parent and S=Σc_i, eliminate its scalar diagonal S. The minimizing voltage is Σc_i V_i/S for zero source. Completing the square adds c_i c_j/S on each parent pair. For source f, add c_i f/S to the neighbouring right-hand sides and add f/S at reconstruction. The newest vertices are independent and each parent is already a clique. Reverse order preserves this structure. Only the current layer has a diagonal block. Eliminating all old interiors simultaneously would violate this condition.

**Unit bars.** Each interior edge receives two contributions of 1/3, a free rim edge one. In the periodic case every edge scales by 5/3. On the disk after k reductions spokes have a=(5/3)^k and rim edges b=1+(a−1)/2. This follows by summing the geometric increments a_j/3 on each rim edge. The rim weights never enter a later star. Thus the two wired sides give 2b+a, and opposite corners with the others floating give b+a/2. The adjacent resistance is 1/(2b+a)+1/(4b+a) from the two nonconstant rim Fourier frequencies. Shorting opposite rims of the one-tile torus would identify the terminals, hence the separate disk calculation.

| k | Unit G left-right | Unit G diagonal | Unit adjacent R | Inverse length G left-right, I | Same, G |
|---:|---:|---:|---:|---:|---:|
|0|3|3/2|8/15|3.414214|3.414214|
|1|13/3|13/6|34/91|6.149298|6.149302|
|2|59/9|59/18|456/1829|11.676653|11.753067|
|3|277/27|277/54|6354/39611|22.820945|23.539405|
|4|1331/81|1331/162|90936/903749|45.223224|48.351690|
|5|6493/243|6493/486|1324674/21342491|90.168357|100.485539|

The unit results hold for I and G. For inverse length, initialize each original edge once with reciprocal length. On a face return zero increments at depth zero. Otherwise add the three child increment triples to the old sides and reciprocal-length spokes, then add the reduced star to the old sides. This is an exact radical recurrence, using the ink recursion for I and integer coordinates over 2·3^j for G. Symmetry gives half the left-right conductance across the diagonal in both cases. The JSON carries outward brackets for both terminal pairs. Even the first-step I and G brackets are disjoint. No uniform geometric multiplier fits these data.

**Cotangent FEM.** Assemble half the opposite cotangent per incident face, only one term on the rim. The seed local matrix in A,B,C order is

    [  1   −1/2  −1/2 ]
    [−1/2   1/2    0  ]
    [−1/2    0    1/2 ].

An affine extension matches all coarse boundary data along the three edges. Its constant gradient has zero integral pairing with any zero-trace bubble gradient by the divergence theorem. This is the unique energy minimizer, so the reduced matrix equals the original exactly for I or G at every depth. The symbolic local checks include an asymmetric rational control. The disk has a=1,b=0, giving conductances 1 and 1/2. Individual fine weights can be negative on obtuse meshes. The claim concerns stiffness and old-terminal energies with piecewise constant parent coefficients. A load vector still needs condensation.

**Tripod diagnostic.** For a ring let u=R adjacent, v=R opposite. Record v/u and the four-point half gap v−u, since the sums are 2v,2u,2u. The bare unit C4 has u=3/4,v=1, ratio 4/3. For corners of the disk the ratio is (4b+a)/(3b+a), tending to 6/5. For the four first dots put z=(5/3)^{k−1}. After eliminating later levels, the rim weighs (1+z)/2, all other edges z. Inverting the hub-grounded matrix gives

    h = R(hub,dot) = (65z+18)/(15z(10z+3))
    u = 2(11z+3)/(3z(10z+3))
    v = 2(4z+1)/(z(10z+3)).

For example at k=1 the corner ratio is 21/17 and dot ratio 15/14, with gaps 8/91 and 2/39. The JSON contains exact 9×9 matrices for depths 1..5, indexed corners 0..3, hub 4, dots 5..8 in cyclic order. For root o define G_ij=(R_oi²+R_oj²−R_ij²)/2. A unit-arm tree tripod has diagonal 1, off-diagonal −1, hence sum −3. With the hub and three dots the sum here is

    9h²−2u²−v² = −(575z²−660z−216)/(225z²(10z+3)²).

This is 301/38025 at k=1 and −2531/2175625 at k=2, remaining negative thereafter since the numerator polynomial increases for z≥1. The verifier checks all 504 rooted triples per depth, finding 0,4,4,4,4 negative sums. A negative sum rules out a Euclidean embedding of R for these points. Using √R as distance yields the positive grounded Green Gram instead. This distinction prevents a spurious curvature claim.

### Merge 1 · exact direct solve

**VERIFIED_UNLOCK** for a fixed coarse mesh and bounded dimension. Each pivot costs O(d²), creates no new parent adjacency and requires O(d) reconstruction data. For N unknowns this is linear arithmetic and storage at fixed d plus the coarse solve. Exact rational bit lengths need separate accounting. With an exact inverse preconditioner the condition number is 1. The following unpreconditioned κ∞ values ground all four corners. The inverse is entrywise nonnegative by the discrete maximum principle, so solving against ones gives its infinity norm exactly. A second nonconstant right-hand side also has zero rational residual.

| k | Unknowns | κ∞ | Dense μs | Hierarchy μs | Dense / hierarchy |
|---:|---:|---:|---:|---:|---:|
|1|5|27/5|11.74|9.32|1.26|
|2|17|504/25|13.01|33.25|0.39|
|3|53|396/5|25.11|108.22|0.23|
|4|161|6789/25|119.25|332.47|0.36|
|5|485|2992248/3125|1517.43|1005.87|1.51|

Empirical medians of 31 single-thread CPU calls after warm-up, factor plus one solve, SciPy dense Cholesky against Python dictionary star elimination, inputs already assembled as a matrix or edge list. Timing is machine-dependent and excluded from deterministic JSON. These are small tests with different implementation overheads. **PARTIAL/BRIDGE** for the continuum Schur/Thomson interpretation and Tidepool pressure path. No evidence establishes the same elimination graph in that pressure operator. No application speedup is claimed.

## 5. Lifts through dimension eight

**Three seed conventions.** The repository's 2d pyramids in [−1,1]^d have cube bases. For d>2 they are not simplices. The ordinary Kuhn split of a cube has d! chambers obtained by ordering translated coordinates. Ordering absolute values and retaining signs gives 2^d d! signed chambers, a different refinement. The oracle uses 0≤x_d≤…≤x_1≤H, with H=1 for a signed chamber and H=2 for Kuhn before translating by −1. Their volumes are H^d/d!. A simplex splits by coning its facets to I, which in 3D includes the interior faces spanning the new point and every old edge. There are (d+1)^k descendants per simplex. This is a stellar subdivision in the volume. A boundary Kleetope operation has different incidence.

**Exact radii and fractions for both simplex families.** With outward unit normals n_0=e_1, n_j=(e_{j+1}−e_j)/q for 1≤j<d and n_d=−e_d, take W=(1,q,…,q,1), D=ΣW. The identity ΣW_j n_j=0 gives the facet area ratios. The unit-normal slacks s_j obey ΣW_j s_j=H. Consequently

    r1=H/D,   I_l=H−[1+(l−1)q]r1,   p1_i=W_i/D.
    a_ij=|n_i−n_j|,   U_i=D,   U_j=W_j a_ij (j≠i).
    r2_i=H/ΣU,   p2_{j|i}=U_j/ΣU,   s_j(I2_i)=(1+a_ij)r2_i.

Indeed child i is the region where s_i is least, so its new distances are (s_j−s_i)/a_ij. Summing the slack identity proves r2. The positive balance of the new normals gives U, or equivalently use the ratios of facet area times common height. Absolute grandchild fractions multiply p1 and p2. These formulas instantiate every child for d=2..8 in JSON including centres. In the signed tetrahedron D=2+2q, r1=(q−1)/2, and r2_0=1/(4+3q+q√(2+q)). The internal slot 1 has r2_1=1/(D+√(2+q)+q√3+q). Reversal gives the remaining two.

**Original pyramid iteration.** Put A=√(2+q). The outward normals are e_1 and (−e_1±e_j)/q for j>1. The original r1=q−1. The base child takes fraction 1/(1+q), each of 2(d−1) side children takes q/[2(d−1)(1+q)]. For any child keep its facet normal and use normalized differences to adjacent facet normals as above. For the base child the positive balancing weights are 1+q and Aq/[2(d−1)] per side. For a side child they are 1+q on its retained facet, A on the wall toward the base, and q/[2(d−2)] on each of the 2(d−2) other-axis walls when d>2. At d=2 the opposite side is adjacent and receives weight 1. Normalize each list to get conditional volume fractions. The reciprocal sums are the radii

    r2_base=1/[1+q(1+A)],   r2_side=1/[1+A+2q] for d>2,
    r2_side=1/[2+A+q] for d=2.

For instance in the side child toward +e_2 with d>2, x_1=2qr2, x_2=qr2 and other coordinates vanish. The base slack is (1+A)r2. This verifies all active walls. No general insphere existence for arbitrary later nonsimplices is assumed.

**Dihedrals.** With G the Gram matrix of outward unit normals, interior angle cosines are −G_ij. Keep n_i and substitute (n_j−n_i)/a_ij at all other slots. Thus inherited ridges have cosines √((1−G_ij)/2)=cos(θ_ij/2). For two new walls the cosine is

    −(1+G_jl−G_ij−G_il)/(a_ij a_il).

Applying this substitution twice gives exact Gen-2 angles. All 4×6 and 16×6 tetrahedral cosines are in lift → 3 → coxeter → children → cos1, cos2, in pair order 01,02,03,12,13,23. Kuhn has identical angles. In child 0 the first three angles are π/8,π/4,π/4. Pair 23 has cosine −1/2+q/4. Twice that cosine has primitive polynomial 2X²+4X+1, so it is not an algebraic integer, whereas a rational multiple of π would give a sum of roots of unity. In child 00 the same pair has cosine −3/4. For every d≥3 using i=0 and the last two slots reproduces the first obstruction. Bisecting old ridges survives exactly. The planar dyadic system does not extend to all ridges.

**Conductance in dimension d.** An isolated unit star contributes 1/(d+1) per pair. At depth k let A_k be the extra weight on any original simplex edge due to that simplex alone. Each parent edge belongs to d−1 children and each new spoke to d. Therefore

    A_0=0,  A_{k+1}=(d−1)A_k+(1+d A_k)/(d+1)
    B=d−1/(d+1),  A_k=(B^k−1)/(d²−2).

| d | Branching | B | Single-step addition | C11/C12 of original framework |
|---:|---:|---:|---:|---:|
|2|3|5/3|1/3|1|
|3|4|11/4|1/4|4|
|4|5|19/5|1/5|9|
|5|6|29/6|1/6|16|
|6|7|41/7|1/7|25|
|7|8|55/8|1/8|36|
|8|9|71/9|1/9|49|

The effective edge weight is 1+m_e A_k where m_e counts incident coarse simplices. Only uniform incidences give a common multiplier. B alone gives that multiplier to power k when m_e=d²−2. The verifier independently builds and eliminates each depth-two simplex. In a tetrahedral mesh edges can have differing valences, so extrapolating the periodic planar multiplier is obstructed.

### Lattice and Maraldi checks

Within one cross-polytope, differences divided by t include ±e_i±e_j. Their integer span is D_d by even parity and a determinant-two basis, verified in each dimension. This is an additive span. The framework has degree 2d−1, whereas the full D_d contact graph has 2d(d−1) neighbours and E8 has 240. A graph isomorphism is impossible. A physical fold could acquire extra contacts, so this argument neither establishes nor rules out such a motion. The cited lattice work gives a specific 3D close-packing path. The signed chambers already have different Gen-1 coordinates from the 2d axial dots. Their Gen-2 slacks depend on i and j. Even in the pyramid version, retaining the original centres and adding their descendants introduces distances below the original bar length, for example the base-child axial displacement (1−r2_base)−t lies strictly between 0 and 1−t. Fixed-radius packing fails immediately.

For the rhombic dodecahedron, take a cube-type vertex (1,1,1) and adjacent axial tips (2,0,0),(0,2,0). The edge vectors have dot product −1 and squared lengths 3, giving Maraldi cos θ=−1/3. The study's facet normal n=(1,1,0) gives dot 2n/3 and r²=2/9 with hole/ball=1. These are distinct from the cube's axial data. Neither the computed tetrahedral dihedral nor the second-generation pyramid radius inherits that rhombus identity. The exact E8 root test below uses the additional half-integer coset explicitly.

## 6. Merge 2 · sphere experiments

Subdivide on each planar face before normalizing. Great-circle arcs follow from planes through the origin and each straight edge. There are 24·3^k triangles, 36·3^k edges and 12·3^k+2 distinct vertices. Equal-weight quadrature here samples the vertices, including all older points. Compare with z_j=1−(2j+1)/N and longitude jπ(3−√5), the midpoint Fibonacci convention. This specifies the baseline independently of any implementation variant.

Separation is the minimum pair angle, twice the packing radius. Cover is the maximum nearest-point angle. For unit points enclosing the origin, the latter is arccos of the least origin-to-supporting-facet distance of the convex hull. The numerical oracle uses a nearest-neighbour tree and hull facets. E4 is the largest absolute discrepancy among degree-four coordinate monomials, with spherical targets 3/[d(d+2)] for x_i^4 and 1/[d(d+2)] for x_i²x_j². All odd-index moments vanish by symmetry for the cube set, and permutation invariance gives second moments 1/d. This proves a spherical 3-design. The JSON includes numerical errors by degree 1..4.

| k | N | Cube sep | Fib sep | Cube cover | Fib cover | Cube E4 | Fib E4 |
|---:|---:|---:|---:|---:|---:|---:|---:|
|0|14|.955317|.850170|.631914|.730311|.006349|.012327|
|1|38|.510991|.506356|.398953|.443222|.006461|.000906|
|2|110|.145501|.295746|.317275|.260275|.007285|.000730|
|3|326|.058244|.171434|.292316|.151129|.007731|.000139|
|4|974|.026574|.099111|.281265|.087421|.007927|.0000266|
|5|2918|.012750|.057248|.276470|.050505|.008004|.00000570|

Angles are radians. The cube initially does well for spacing. A small exact check on the seed gives E[x_1^4]=(2+8/9)/14=13/63, exceeding 1/5 by 2/315. The higher-depth estimates are empirical.

**A permanent hole, independent of floating-point experiments.** In a face sector based at the face centre A, suppose the two incident lengths are at least m and the angle is θ. The triangle contains the isosceles wedge cut at equal distances m. Along the bisector, the maximal inscribed disk tangent to the two rays grows until touching the opposite side. Hence the new centre has distance at least m cos(θ/2)/(1+sin(θ/2)) from A, by the isosceles case. A child retaining A halves θ. The first factor at θ=π/2 is √2−1 and later factors are ≥1−θ/2. The product of the later factors is at least 1−π/4 by the geometric sum. Starting with m=√2, all new points while A persists therefore have distance ≥√2(√2−1)(1−π/4). If a child drops A, all its vertices have projection along the original bisector at least this bound times cos(π/4), and convexity preserves that projection. Thus every other vertex stays farther than 2/25 in planar distance from the face centre. Other cube faces project at angles ≥π/4 from its normal. The spherical separation from that particular normal is ≥atan(2/25). A point halfway across the empty cap proves a covering floor atan(2/25)/2 at every depth. This conservative bound does not predict the actual limit. It suffices to obstruct arbitrarily fine vertex coverage.

**Dimension-matched controls.** V120 lives on S³, E8 roots on S⁷. Direct ranking against S² is inappropriate. On the tesseract boundary each of eight cubic faces uses 48 signed chambers. The radial seed has 80 distinct directions, the first level 464. Numerical (separation, cover, E4) are (.523599,.530693,.016667) and (.211686,.419485,.024538). The regular 600-cell V120 gives (.628319,.388140,<10^−15) at 120 points. The hull computation uses the eight axial, sixteen sign and ninety-six even-permutation golden-ratio vertices after normalization.

For S⁷, the radial chamber seed consists of all 3^8−1=6,560 normalized nonzero ternary vectors. Nested supports of sizes 7 and 8 give maximal distinct inner product √(7/8). Equal supports with one sign change and unequal supports with smaller overlap cannot exceed it. Its covering cosine is

    [Σ_{j=1}^8 (√j−√(j−1))²]^(−1/2).

Indeed after sorting absolute coordinates, the support function is the maximum prefix sum divided by √j. Constraining it to ≤1 bounds all prefixes by those of the decreasing square-root increments. Summation by parts against the sorted coordinates and Cauchy bound the norm by the increments' norm, attained there. The signed fourth moment error in one coordinate is −1381/114800 by counting support sizes. For E8, use 112 two-coordinate roots ±e_i±e_j and 128 half-sign roots of even minus parity. The oracle checks their separation π/3, covering radius π/4 and degree-four moments exactly. For the cover, constrain unnormalized root support to ≤1. On sorted absolute values y one needs y_1+y_2≤1 and Σ_{1..7} y_i ± y_8≤2 according to sign parity. Enumerating vertices in both chambers gives maximum norm 1, hence normalized covering cosine 1/√2. Symmetry under even sign flips and permutations reduces fourth moments to the two tested cases.

## 7. Merge 3 · arithmetic of addresses

**VERIFIED_UNLOCK for indexing.** A depth-k subtree has (d+1)^k leaves. Unique factorization makes this a power of two for any positive k precisely when d=2^m−1. Use a fixed m-bit block per child. For d=3,7,15,31,63 the local branch counts are 4,8,16,32,64 and depth five uses 10,15,20,25,30 bits respectively. The 2D case requires ternary addresses and the 8D simplex branches nine ways. A spherical mesh of intrinsic dimension d lies on S^d in ambient dimension d+1. Thus an S⁷ simplex takes eight children and an S⁶³ simplex 64. No high-dimensional mesh was materialized for d=63.

**FALSIFIED/OBSTRUCTED for the stronger inference.** The seed multiplicity still matters. A signed-chamber cube boundary on S^d starts with 2(d+1)·2^d d! simplices, already containing an odd factor for d≥3. Local binary slots cannot remove that factor. Even for one tetrahedron W has unequal entries. Equal index lengths imply neither equal volumes nor equal spherical masses. The planar period denominator 2^L−1 comes from the angle contraction 1/2, independently of the three child labels. Fibonacci longitude has irrational turn fraction (3−√5)/2 and never repeats exactly. Neither the golden angle nor any transcendence conjecture is needed for the algebraic obstruction. In ambient dimension eight the seed already contains normalized e_1 and (e_1+e_2+e_3)/√3. Twice their cosine has primitive polynomial 3X²−4, excluding a rational multiple of π. This is a concrete failure of all-pairs π-rationality, without any inference about a universal dimension ceiling or every possible packing.

## 8. Reproduction and audit scope

Run in this directory with CUDA_VISIBLE_DEVICES="" and [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3, supplying each flag set below before verify_lpi245_incentre_fractal.py. The script writes lpi245_results.json beside itself. Append --bench to print fresh timings. The numeric sphere and Monte Carlo sections use NumPy and SciPy. Their replay claim is local to this environment. The exact sections use integers, Fraction, symbolic radicals and certified intervals. There are zero bare Python assertions.

| R4 flags | Result |
|---|---|
| -I -B | PASS |
| -I -O -B | PASS |
| -I -B -W error | PASS |

Verifier SHA-256 `e8f74767f56b89c4404ee7b71f7f24af8c81f55365636510b6ef86ebc92f1340`

Identical JSON SHA-256 `2fdfea65614ae0f971f30d0f4e7e2aba86423c733a8cd663ef25b7fce4982504`

The offline explorer uses planar shape statistics before radial projection. Schur colour records the oldest edge of each face. In circumcentre mode the square branch remains right-isosceles, so a separate exact obtuse example shows exterior failure. Chromium exercised 162 combinations of six depths, three rules, three domains and three palettes. This checks execution and nondegenerate displayed faces, without a cross-browser guarantee.
