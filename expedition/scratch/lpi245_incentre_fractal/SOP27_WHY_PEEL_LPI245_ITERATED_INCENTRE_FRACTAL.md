# SOP-27 recursive peel: LPI-245

Public workspace audit. WEIGHTS=0. The independent script assembles exact local stiffness and first-generation networks; the sphere hull comparison is numerical, not an exact oracle. The original report is the source for its stated long-depth recurrences and its seed-specific hole proof. `FALSE_BEDROCK_SUSPECT` means that the specified stronger claim has not been proved here, even if a related claim has been proved.

## Layer-by-layer sieve

| Surprise and layer | T1: prototype / bug split | T2: representation or metric swap | T3: dual, quotient or inversion | T4: explicit bedrock or remaining wall |
|---|---|---|---|---|
| A1: dense edges, holes | Edge closure is not vertex closure. The source's hole is centred on an existing vertex, so the covering floor uses a point halfway across the empty cap. | Arbitrary interior centres can produce dense vertices; the universal impossibility claim is false. | Reverse the argument: an empty cap around one vertex makes a nearby point far from *all* vertices. | Seed-specific incentre bound in source: separation at least atan(2/25), covering radius at least atan(2/25)/2. See scope and proof below. |
| A2: repair | An incircle contact triangle is not a 1-to-4 split containing the incentre. | Uniform midpoint 1-to-4 refinement gives vertex density and retains this seed's dyadic angles. | Its new midpoints are connected, so their Schur block is not diagonal; a following interior stellar layer does have a diagonal new block. | Diameter halves exactly each level. Spherical covering converges to zero; finite comparisons are numerical. Minimality of a combined rule is `FALSE_BEDROCK_SUSPECT`. |
| B1: flat Schur | The centre is a red herring. | Exact symbolic arbitrary (x,y), including rational and incentre controls. | Eliminate the interior degree of freedom; the reduced boundary quadratic form is the coarse one. | T4 holds for every strictly interior point of every nondegenerate flat triangle with a constant scalar coefficient. |
| B2: alternate models | Geometry-dependent FEM weights and one-ohm bars are different operators. | Unit stars add 1/3 per boundary pair; flat FEM is invariant. | Spherical coordinates are not harmonic, unlike flat affine coordinates. | T4 unit graph identity, sphere Laplacian defect, and exact spherical-angle cotangent counterexample below. True spherical FEM requires its own basis and integration. |
| C: four points | The dots do not exist at k=0. A request for k=0 values is undefined. | Unit R versus cotangent R: opposite signs from k=2. Cotangent exact values are irrational, so demanding rational answers for both is incompatible with this seed. | Replacing R by sqrt(R) changes the Gram test and restores the positive semidefinite resistance Green kernel. | T4 exact formulas and counterexample below. The sign alone does not establish topological or continuum curvature. |
| D1: shape measure | Counts and areas choose children with different probabilities. | Uniform ternary symbols versus sine-weighted symbols. | Binary digit allocation gives the gasket; suppression of the vanishing slot yields a boundary law. | T4 count mean maximum 2/3 and area mean maximum 3/4, with the source's coupling argument as stated below. |
| D2: 3D and indexing | A binary code is a combinatorial statement, not an angle statement. | The tetrahedral normal Gram matrix already gives a non-rational-pi angle. | Nonintegrality of 2 cos(theta) excludes a root-of-unity representation. | T4: an explicit 1/24-cube tetrahedron has an incentre-to-origin dihedral with cosine -2/3. |
| D3: S^63 transfer | A depth-5 address fits 30 bits; the tree has over a billion leaves. | Index size and geometric or statistical quality are independent. | Sparse elimination needs the actual sparsity graph, not merely the address tree. | T4 arithmetic only. Tidepool, interpolation and quantization gains are `FALSE_BEDROCK_SUSPECT` absent implementation and benchmarks. |

## A. Why old edges are not enough

**Counterexample to the universal claim.** Enumerate a dense sequence q_n in a triangle. At round n, the current mesh has finitely many edges, so a point p_n exists in the interior of some current face within 1/n of q_n. Choose p_n as that face's stellar point and choose any interior point in each other face. Every old edge remains unsplit, but the resulting vertices are dense: every open ball contains infinitely many distinct members of a dense set, and eventually the 1/n error is small enough. This is a construction, not a claim that arbitrary stellar rules are dense. It also shows that splitting old edges is sufficient in the repair below but is not logically necessary for density.

**The incentre invariant.** In the specific cube-face seed, for a sector at A with minimum incident length m and angle theta, an incentre is at least `m cos(theta/2)/(1+sin(theta/2))` from A. Children that retain A halve theta. The product of these factors has a positive lower bound because the angles are summable. If a descendant drops A, convexity keeps its vertices beyond the positive bisector projection. The source proves the concrete planar gap 2/25 and hence the normalized spherical separation atan(2/25). A point halfway from A to the cap boundary is at least atan(2/25)/2 from all vertices. This argument uses incentre placement, finite seed geometry, and convexity, not just the persistence of an edge. The edge closure result and Theta(2^k) ink are source results, not independently rederived by the script.

**A repair with a proof.** On each original cube-face triangle, split all three edges at their midpoints and connect the midpoints. Four children are similar to the parent with diameter exactly half. The triangulation is conforming, the vertices are nested, and the largest planar triangle diameter tends to zero. Radial projection of the cube faces is uniformly continuous, so every point of S^2 approaches a projected mesh vertex. Its spherical covering radius tends to zero. The seed triangle angles remain pi/2, pi/4, pi/4 at every depth, so dyadic pi-rationality survives. The newly born three midpoints form a central triangle, giving off-diagonal stiffness and graph couplings among them. Thus their simultaneous Schur block is not diagonal. A subsequent stellar insertion in every face has an independent last layer, but the earlier midpoint layer still needs its own elimination.

A different proposed repair, a median from a vertex to the midpoint of the opposite side of the right-isosceles triangle, does lose rational-pi angles: with A=(0,1) and M=(1/2,0), the angle between the vertical and AM has `(2 cos theta)^2=16/5`. If theta/pi were rational then 2 cos theta, and therefore its square, would be an algebraic integer; 16/5 is not. This certificate applies to the median split, not the uniform four-midpoint triangles. Three incircle touchpoints connected to each other produce four triangles but omit I. Including I and all three touchpoints gives at least six triangular faces by Euler's formula, so it cannot be a 1-to-4 triangulation with those seven distinct vertices. We do not claim the touchpoint method converges or is minimal.

The following radii use the same radial cube-face seed, scipy convex hull facet distances, and midpoint Fibonacci longitudes `j*pi*(3-sqrt(5))`, with matched N. Angles are radians. The independent script recomputes these floats; no certification of floating hull output is claimed.

| midpoint depth | N | midpoint cover | Fibonacci cover |
|---:|---:|---:|---:|
| 0 | 14 | 0.631914312 | 0.730311041 |
| 1 | 50 | 0.393978238 | 0.386283919 |
| 2 | 194 | 0.231910456 | 0.195937844 |
| 3 | 770 | 0.122492813 | 0.098323891 |
| 4 | 3074 | 0.062177614 | 0.049206494 |

## B. Exact flat Schur identity and its limits

Let `A=(0,0), B=(1,0), C=(0,1), P=(x,y)` with x,y>0 and x+y<1. The script constructs the cotangent stiffness matrices of ABP, BCP, CAP using exact symbolic coordinates, adds them and verifies the Schur complement equals

```
[ 1   -1/2  -1/2 ]
[-1/2   1/2    0  ]
[-1/2    0    1/2 ]
```

Every entry of the symbolic difference simplifies to zero. It also substitutes P=(1/5,1/3) and the incentre P=(1-sqrt(2)/2,1-sqrt(2)/2). An arbitrary nondegenerate triangle follows by the energy proof directly: the affine interpolant agrees with each prescribed linear boundary trace, and for a zero-boundary piecewise-linear bubble v, `integral grad(u) dot grad(v)=grad(u) dot integral grad(v)=0`. The remaining energy is nonnegative and uniquely minimized at the affine value at P. This holds for a fixed positive scalar or constant symmetric positive definite tensor per parent, provided assembly uses the corresponding tensor FEM stiffness. It does not apply to spatially varying coefficients or arbitrary boundary functions without additional assumptions.

**Unit graph control.** An added unit star has a central diagonal 3. Its Schur complement adds 1/3 to each of the three original pair conductances. A shared interior edge receives two additions, so a uniform interior edge becomes 5/3 after one step. Iterating gives the source's uniform periodic `(5/3)^k` and isolated square wired conductance `1+2(5/3)^k`. These laws concern unit conductance, not cotangent stiffness. The script independently assembles the first unit graph and verifies its three relevant effective resistances.

**Curvature wall.** On the unit sphere, the ambient coordinate x restricted to S^2 satisfies `Delta_S2 x = -2x`, whereas on a flat plane the coordinate has zero Laplacian. For a spherical patch with boundary fixed to x, its Dirichlet energy has nonzero first variation against a compactly supported test bubble wherever x is nonzero, since integration by parts gives `integral grad(x) dot grad(v)=integral 2xv`. Therefore the flat harmonic-affine proof fails, and x is not the spherical harmonic energy minimizer for these boundary values. For an explicit discrete spherical-angle cotangent test, take the spherical octant with vertices e1,e2,e3 and split it at (1,1,1)/sqrt(3), using great-circle edges. Each original angle is pi/2. Every child has pi/4 at each original vertex and 2*pi/3 at the new centre. Apply the planar half-cotangent assembly formula to these spherical angles: each coarse edge has weight 0, each fine old edge has weight `-1/(2 sqrt(3))`, and each spoke has weight 1. Condensing the centre adds 1/3 per old pair, leaving weight `1/3-sqrt(3)/6 > 0`, not 0. The script checks the resulting exact expression. This is a precisely specified spherical-angle graph operator, not a claim that this ad hoc formula is the exact stiffness of spherical finite elements.

## C. Tripod and metric swap

The three dots first occur at k=1, so all four-point entries at k=0 are undefined. Root at the hub and choose three consecutive dots. With h=R(hub,dot), u=R(adjacent dots), v=R(opposite dots), define the Gram sum `D=9h^2-2u^2-v^2`. This uses resistance itself as the distance and the report's squared-distance Gram convention. It is not automatically the same as every quantity called SignedDefect elsewhere; no identification with an independently specified external normalization is asserted.

The exact unit values are:

| k | h | u | v | D |
|---:|---:|---:|---:|---:|
| 0 | undefined | undefined | undefined | undefined |
| 1 | 83/195 | 28/39 | 10/13 | 301/38025 |
| 2 | 379/1475 | 128/295 | 138/295 | -2531/2175625 |
| 3 | 5361/34625 | 1812/6925 | 1962/6925 | -1740411/1198890625 |
| 4 | 77499/831875 | 26208/166375 | 28458/166375 | -534552291/692016015625 |

For k>=1 put z=(5/3)^(k-1). The source's elimination gives `h=(65z+18)/(15z(10z+3))`, `u=2(11z+3)/(3z(10z+3))`, `v=2(4z+1)/(z(10z+3))`, and `D=-(575z^2-660z-216)/(225z^2(10z+3)^2)`. The independent script evaluates these exact Fractions, and independently assembles and inverts the k=1 unit network. It does not independently assemble all deeper networks. For z>=5/3 the numerator is positive and increasing, certifying the sign thereafter given the recurrence.

For the independently assembled flat cotangent network at k=1, exact symbolic inversion gives

```
h = 6 - 4 sqrt(2)
u = 9 - 6 sqrt(2)
v = 12 - 8 sqrt(2)
D = 34 - 24 sqrt(2) > 0.
```

The strict inequality follows from 34^2 > 2*24^2. By the local Schur identity, these same values hold for k=1,2,3,4 and all later depths, as the hub and dots are retained terminals. They are not rational; a Fraction-only output cannot represent them exactly. Negative D witnesses failure of positive semidefiniteness for the Gram matrix built from R as distance; it does not by itself prove a topological phase transition or a curvature sign. For `d=sqrt(R)`, the rooted Gram matrix is the grounded Green kernel and is positive semidefinite for positive unit conductances. The different outcome on the same graph under cotangent weighting proves metric dependence.

## D. Measure, dimension and transfer

**Count law.** Angle fractions transform as `T_i(x)=(x+e_i)/2`. Uniform triangle counting gives independent equiprobable i. The limiting binary digits are assigned one per step to one of three coordinates, giving the equal-weight gasket. The coordinate receiving the first bit is the unique maximum except a null set, and its mean is `1/2 + (1/2)(1/3)=2/3`, or 120 degrees.

**Area law.** The child retaining the side opposite angle pi*x_i has area fraction proportional to that side, since the three child altitudes from the incentre are equal. The sine law yields `p_i=sin(pi*x_i)/sum_j sin(pi*x_j)`. This is a child-area transition weight, not the Jacobian of the affine angle map, whose determinant on the two-dimensional angle simplex is 1/4. Let m<=b<=c be sorted coordinates. The next minimum is b/2 if the minimum slot is selected and m/2 otherwise. The source's sine inequalities give `p_m*b <= pi*m/4`, and hence `E[m_next|x] <= (1+pi/4)*m/2`. The contraction factor is less than one, so m tends to zero almost surely. The source further couples the two remaining slots to fair binary choices after controlling excursions near the corners; it obtains a mixture of uniform laws on the three edges. On an edge the nonzero coordinate is uniform on [0,1], so the maximum has mean 3/4, or 135 degrees, and the minimum tends to zero. The uniform-edge conclusion is reproduced as the source's proof argument, not newly verified by the script. This limit is a distributional boundary law, not pathwise convergence of the entire shape to one fixed degenerate triangle.

**3D break.** For the source tetrahedral chamber, its first child has a dihedral cosine `-1/2+sqrt(2)/4`. For `X=2 cos(theta)=-1+sqrt(2)/2`, the primitive polynomial is `2X^2+4X+1`, not monic; therefore X is not an algebraic integer. If theta/pi were rational, X would be a sum of two roots of unity and hence an algebraic integer. Thus this explicit child dihedral is not a rational multiple of pi. This uses the source's computed outward-normal Gram data, not a new independent reconstruction. An independent T_24 certificate uses the 1/24 cube tetrahedron `O=(0,0,0)`, `A=(1,0,0)`, `B=(1,1,1)`, `C=(1,1,-1)`. Its opposite-face doubled areas are `(2,2 sqrt(2),sqrt(2),sqrt(2))`, so its incentre is `I=((8-2 sqrt(2))/7,(4-sqrt(2))/7,0)`. In the child OIBC, the dihedral along OI has `cos(theta)=(I cross B) dot (I cross C)/(|I cross B| |I cross C|)=-2/3`. The two face outward normals have opposite orientations relative to these cross products, giving this interior-angle sign. The script computes the areas, incentre and cross-product cosine exactly. Its doubled cosine -4/3 is a nonintegral rational, proving theta/pi irrational.

**Binary addressing.** A d-simplex has d+1 children per stellar step. When d+1=2^m, each child index uses m bits; for d=3,7,15,63 the widths are 2,3,4,6 bits. At d=63, depth five means 64^5=1,073,741,824 local leaves and 30 address bits, before encoding the root simplex, metadata or numerical values. These are volume-simplex descendants, not automatically the facets of a boundary Kleetope or an equal-area partition of S^63. The source's signed-chamber seed multiplicity remains separate and enormous. A code does not imply angles, equal mass, neighborhood locality, bounded degree, an efficient tensor layout, or reduced approximation error.

**Tidepool / interp / quant.** Local child addresses can label a sparse hierarchy and a last-level independent stellar block can support structured elimination if the actual operator has those edges and pivots. A general diffusion operator, learned attention graph, interpolation stencil, or quantizer need not have that structure. No performance, accuracy, speedup, conditioning, memory saving, equal-mass cell, or weight-compression claim is established. Evaluation would require an instantiated operator and data, numerical stability and accuracy checks, and measured memory/runtime against an appropriate baseline. No model weights were written.

## Reproduction and limits

Run the companion script with `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` and each of `-I -B`, `-I -O -B`, `-I -B -W error`. It uses SymPy for exact symbolic arithmetic, Fraction for rational recurrence evaluation, and NumPy/SciPy only for spherical floating-point comparisons. It has no bare asserts. Outputs and mode parity are recorded in the receipt. Long-depth unit-bar recurrence, the explicit source hole bound, the area-law coupling and the tetrahedral normal example are independently scrutinized but not independently rebuilt by this script. The exact stiffness Schur comparison for a specified intrinsic spherical FEM basis, and minimality of the repair, remain open in this audit.
