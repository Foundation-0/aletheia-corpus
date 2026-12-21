# LPI-247 | Quadrilateral moduli, periodic Schur flow, affine lifts and ray shifts

**Public-workspace study, WEIGHTS=0.** Evidence labels in this report are EXACT (identity or proof under stated hypotheses), FINITE EXACT (specified algebraic cases), NUMERICAL/SAMPLED (finite enumeration or geometric sampling), and FALSE_BEDROCK_SUSPECT (a stronger inference has no certificate). The companion verifier emits the exact coefficients, exact arithmetic circuits, finite witnesses and numerical sweeps to `lpi247_results.json`. Local evidence is confined to the named public repositories and scratch directories. Classical bisection references are public literature.

## Executive verdict

| Mission | Verdict |
|---|---|
| All convex quadrilateral moduli | EXACT four parameters, alternating perimeter cotangents, orthodiagonal star collapse, all six resistances. The four-point gap can vanish on a signed cycle. |
| Pure incentre dynamics | EXACT seed-independent count attractor and area-weighted minimum converging to zero. Rational seed angles survive. All 13 controls enumerated through k=8. |
| Periodic symbols | EXACT one- or two-tile Laurent symbols, cell-local reverse Schur, affine FEM invariance. Unit growth in 2D is (5/3)^k. Higher-dimensional Kuhn edges have different incidence counts. |
| 3D and all-d lifts | EXACT body-diagonal and central fan stiffness comparison. FINITE EXACT Niven obstruction in all 51 evaluated tetrahedron instances (36 cell chambers, 3 standalone controls, 12 additional parameter cases). Universal quantification over all tetrahedra remains open. |
| Ray-slide combos | NUMERICAL depth-six mean angle recovery throughout the tested shapes. The 4x corner-gap gate passes narrowly for the chosen parallelogram and fails for the generic Q. The sampled covering-radius gate fails for both. |
| Bare-operator transfer | Exact scalar FEM and Schur identities, affine geometry and conditional simplex IFS transfer. Application-level Tidepool, interp and quant gains remain FALSE_BEDROCK_SUSPECT. |

## 1. Complete convex quadrilateral moduli

### 1.1 Coordinates and strata

Scale the first diagonal to length 1, set its intersection C to 0, place V0 on the positive x axis, and choose counterclockwise vertex order. Put h=sin(omega)>0, c=cos(omega), e=(c,h). Then

```
V0 = (u,0)             V1 = rv e
V2 = (u-1,0)           V3 = -r(1-v)e
0<u,v<1, r>0, -1<c<1, h=sqrt(1-c^2).
```

The determinants of successive rays are positive and the two diagonals intersect internally, which gives a strictly convex simple quadrilateral. Conversely each strictly convex quad gives these data up to similarity and orientation. Area is rh/2. These four real coordinates are essential. Three moduli (u,v,omega) omit the diagonal ratio.

Parallelograms have u=v=1/2. With adjacent edges U=(1,0), V=a(cos(phi),sin(phi)), the directed diagonal rays are proportional to -(U+V) and U-V. Their dot and determinant are a^2-1 and 2a sin(phi). Therefore

```
r = sqrt((1+a^2-2a cos(phi))/(1+a^2+2a cos(phi)))
cot(omega) = (a^2-1)/(2a sin(phi)).
```

A rhombus sets a=1. A rectangle sets phi=pi/2. The non-square rhombus has r!=1; the non-square rectangle has r=1. For the specified pair of parallel opposite sides, u=v makes V0V1 parallel to V2V3. The other parallel pair has u=1-v. An exact trapezoid has just one of these relations. A kite has perpendicular diagonals with at least one bisected, whereas general orthodiagonal quads need neither bisected. Cyclicity follows from intersecting chord powers u(1-u)=r^2 v(1-v), with the converse obtained by intersecting the circumcircle of three vertices with the fourth ray. For tangentiality the four inward distances from a common interior point to the side lines must equal a positive radius. Pitot's sum is necessary. The explicit unit-circle examples here admit exact common-distance certificates.

The following controls overlap as expected. Every listed stratum receives the same FEM, unit-bar, metric-length and geometric protocols. h and c in the ledger are exact algebraic numbers.

| Control | (u,v,r) | h,c | Property |
|---|---|---|---|
| square | 1/2,1/2,1 | 1,0 | square |
| rhombus60 | 1/2,1/2,1/sqrt(3) | 1,0 | phi=pi/3 |
| rhombus_2pi7 | 1/2,1/2,tan(pi/7) | 1,0 | phi=2pi/7 |
| kite | 1/3,1/2,3/2 | 1,0 | one bisected diagonal |
| orthodiagonal_generic | 1/3,2/5,3/2 | 1,0 | neither bisected |
| rectangle2 | 1/2,1/2,1 | 4/5,3/5 | a=2 |
| parallelogram2_60 | 1/2,1/2,sqrt(21)/7 | 2/sqrt(7),sqrt(21)/7 | a=2, phi=pi/3 |
| trapezoid | 1/3,1/3,3/2 | 4/5,3/5 | one parallel pair |
| cyclic | 1/5,1/2,4/5 | 4/5,3/5 | intersecting powers 4/25 |
| tangential | 1/4,1/4,sqrt(65)/15 | 8/sqrt(65),-1/sqrt(65) | tangent to unit circle, vertices (1,1),(-1/3,1),(-3,-1),(1,-1) |
| bicentric | 4/5,4/5,1 | 40/41,-9/41 | bases 4 and 1, height 2, legs 5/2; incircle (0,1), radius 1 |
| heptagon_0124 | sin(pi/7)/sin(2pi/7), sin(pi/7)^2/sin(3pi/7)^2, sin(3pi/7)/sin(2pi/7) | sin(3pi/7),cos(3pi/7) | cyclic {0,1,2,4}; inscribed angles give ratios |
| generic | 1/3,2/5,3/2 | 4/5,3/5 | free moduli |

### 1.2 Cotangent stiffness and the universal collapse

Triangulate by the four fan faces (C,Vi,V(i+1)). Define p0=u, p2=1-u, q1=v, q3=1-v. Half the cotangent of the angle opposite an edge is its local stiffness weight. At C the angles alternate omega, pi-omega, so the four rim weights are t,-t,t,-t with t=c/(2h). For each spoke the two opposite-angle contributions have cancelling cosine terms. The resulting spoke weights are

```
g0=r/(2uh)              g2=r/(2(1-u)h)
g1=1/(2rvh)             g3=1/(2r(1-v)h).
```

The script independently assembles the four triangle dot/determinant cotangent expressions symbolically and checks all eight weights modulo c^2+h^2=1. All spokes are positive. Hence all four rim weights vanish iff c=0 iff omega=pi/2. The nonzero weighted seed graph is then K_{1,4}, with five vertices, four edges, and zero cycle rank. Path resistance in that star is 1/gi+1/gj, so its three four-point pair sums coincide. This argument covers **all** strictly convex orthodiagonal quads, including asymmetric ones.

The total matrix is a sum of positive-semidefinite triangle gradient energies. A useful exact second proof grounds C. With D=diag(gi), X=(1,0,-1,0)^T and Y=(0,1,0,-1)^T,

```
K = D - t (XY^T+YX^T),
H = D^(-1),
X^T H X=2h/r, Y^T H Y=2rh, X^T H Y=0.
```

The two nontrivial eigenvalues of D^(-1/2) K D^(-1/2) are 1+c and 1-c, and the other two are 1. They are strictly positive. The ungrounded matrix has exactly the constant null vector. The bare signed rim Laplacian has eigenvalues 0,0,+c/h,-c/h, with energy indefinite whenever c!=0. Two rim cotangent weights are negative, since their opposite angles exceed pi/2. A boundary edge has one incident triangle, so the vanishing/negative rim criterion differs from the two-triangle interior Delaunay criterion. This explains simultaneous signed edge coefficients and positive total energy.

### 1.3 Closed form for every four-point resistance

Woodbury gives the exact grounded Green operator

```
K^-1 = H + H [t(XY^T+YX^T)+t^2(2rh XX^T+2h/r YY^T)] H / h^2.
```

SymPy verifies K K^-1=I and all six resistance formulas. For f=(u,1-u), g=(v,1-v), i,j in {0,1}, set alpha=2i and beta=2j+1. Then

```
R02 = 2/(rh),    R13 = 2r/h,
R(alpha,beta) = (2/h) [
    (h^2 f_i+c^2 f_i^2)/r + r(h^2 g_j+c^2 g_j^2)
    - 2c (-1)^(i+j) f_i g_j ].
```

Every opposite/adjacent ratio follows by division of these positive resistances. For example R02/R(alpha,beta) is the reciprocal of r times the bracket. R13/R(alpha,beta) is r divided by the bracket. A general Q has four adjacent and two opposite resistances, so a single ratio requires a convention. The ledger stores all six. Define S0=R01+R23, S1=R02+R13, S2=R03+R12, and four-point half excess delta=(largest S - second-largest S)/2. The explorer's excess uses twice delta. Sorting matters.

More explicitly, let B=c^2[u(1-u)/r+r v(1-v)], J=uv+(1-u)(1-v), H0=u(1-v)+(1-u)v. Then

```
S1 = (2/h)(r+1/r)
S1-S0 = (4/h)(B+c J)
S1-S2 = (4/h)(B-c H0).
```

For every parallelogram, the adjacent resistances are (1/h)[(1-c^2/2)(r+1/r) minus or plus c]. The average-opposite/average-adjacent ratio is 1/(1-c^2/2). All individual ratios use the two opposite values above. At phi tending to 0 for fixed a!=1, r tends to r0=|a-1|/(a+1)>0, |c| tends to 1 and h tends to 0. Eventually S1 is largest, because r0+1/r0>2, so

```
delta = [c^2(r+1/r)-2|c|]/(2h)
      ~ (r0+1/r0-2)/(2h) -> infinity.
```

The dimensional resistance gap is unbounded. The average ratio tends to 2 and individual ratios have finite positive limits at fixed a. This is a degeneration of the planar metric and a signed stiffness resistance diagnostic. An exact counterexample to the converse of the gap statement has u=v=1/2, r=2, c=4/5, h=3/5. S1=S2>S0 despite four nonzero rim edges. Orthodiagonal collapse makes delta zero, but delta zero alone is insufficient to establish a tree.

### 1.4 Pure incentre fractal and two measures

At every finite level k, a seed triangle has 3^k children. In ordered angle fractions x=(A,B,C)/pi, the child retaining side i has x'=(x+e_i)/2 with slot i occupied by the incentre angle. This follows from bisecting the other two angles and subtracting their sum from pi. Consequently any two seeds under the same address differ by exactly 2^-k times their initial difference. Counting gives independent equiprobable symbols, so all nondegenerate seeds have the same uniform three-corner Sierpinski angle distribution in the limit.

The first binary digit determines a maximal coordinate except at a null set. Its mean is 1/2+1/6=2/3. The first digit assigned to either of the other two coordinates occurs at position j>=2 with probability (1/3)^(j-2) (2/3). The remaining smaller coordinate has mean 2^-j/3. Summing the geometric series gives E_count[min]=1/15 (12 deg) and E_count[max]=2/3 (120 deg). This is a proof of distributional convergence independent of the original shape.

Area chooses child i with probability p_i=sin(pi x_i)/sum_j sin(pi x_j), by the common incircle altitude and sine law. Order m<=b<=c0. The next minimum is b/2 when m is selected, and m/2 otherwise. Since b<=1/2 and b<=c0<=1-b, sin(pi b) and sin(pi c0) are both at least 2b, while sin(pi m)<=pi m. Hence p_m b<=pi m/4 and E[m_next|x]<=(1+pi/4)m/2, a strict uniform contraction. Area expectation tends to zero geometrically, and summability of the large-minimum probabilities gives almost-sure convergence of the minimum to zero. This supplies the requested area starvation theorem for every convex Q, independent of orthodiagonality or cyclicity.

Every finite angle is a dyadic-affine function of a seed angle. Thus all angles remain rational multiples of pi exactly when all seed angles are rational multiples of pi. Square, both rhombi, and the cyclic heptagon pass. The heptagon fan angle triples (in units pi/7) are (3,1,3),(4,2,1),(3,3,1),(4,1,2). Exact rational word enumeration covers k=0..8 for these four controls. For each remaining control the ledger gives an exact rational noninteger value of (2cos(theta))^2 for a seed angle. If theta/pi were rational, 2cos(theta) would be a sum of roots of unity and its square an algebraic integer. A rational algebraic integer is an integer. The irrational seed angle persists in descendants by halving, or adding pi then halving.

A pure incentre rule also leaves permanent vertex holes. In a triangle with vertex A, incident lengths at least ell and angle theta, the isosceles wedge of length ell fits in the triangle. Its incenter gives a lower radial bound ell cos(theta/2)/(1+sin(theta/2)) by maximality along the angle bisector. Children retaining A halve theta. The corresponding product of factors stays positive, because the angular sequence is summable and every initial factor is positive. After dropping A, the descendant triangle lies in the convex hull of vertices past a positive bisector projection since theta<pi. With finitely many original fan triangles, take the smallest such gap for a chosen corner A (the nonincident triangles have positive distance from A). A point a sufficiently small positive distance inside the original corner wedge is separated from every mesh vertex. This proves a positive covering floor at fixed seed. It does not give the observed finite-depth radius.

### 1.5 Three conductance models

Unit bars assign one conductance per physical graph edge. Eliminating one triangle star adds 1/3 to each old edge. In a disk, after k reverse levels, spokes weigh S=(5/3)^k and rim edges b=(1+S)/2. Wiring corners 0,1 against 2,3 gives G=2b+S=1+2S. The adjacent resistance is 1/(2b+S)+1/(4b+S) and the opposite resistance is 2/(2b+S). Their ratio is (6S+4)/(5S+3). These identities are exact and geometry-independent, including for ray moves.

Metric-length bars assign 1/length to each distinct edge. The exact increment recurrence on a simplex is given in section 2.3. On the disk add its four seed triangles' increments to the unique original bars. The algebraic circuits in JSON compute k=0..3 exactly for every shape, with rational arithmetic, square roots and exact algebraic trigonometric constants. The same recurrence defines every larger depth. The deep evaluations and the following comparisons are NUMERICAL. Cotangent stiffness has a third behavior: its old-terminal stiffness is exactly invariant under all strictly interior stellar splits (section 2.2). For instance the orthodiagonal square has zero original rim cotangent weights, while the metric-length and unit-bar models have positive original rim weights.

| Shape | k=8 count mean min (deg, approx) | k=8 area mean min (deg) | k=8 global min (deg) | metric wire k=0 | metric wire k=8 | seed cot delta (approx) |
|---|---:|---:|---:|---:|---:|---:|
| square | 12.00004 | 1.091 | .1758 | 4.828 | 1020.359 | 0 |
| rhombus60 | 12.00003 | .989 | .1172 | 6.196 | 1357.372 | 0 |
| rhombus_2pi7 | 12.00003 | .920 | .1004 | 6.680 | 1501.618 | 0 |
| kite | 12.00003 | 1.019 | .0936 | 3.928 | 850.899 | 0 |
| orthodiagonal_generic | 12.00003 | 1.004 | .0794 | 3.831 | 826.849 | 0 |
| rectangle2 | 12.00003 | .972 | .1038 | 4.236 | 868.092 | .300 |
| parallelogram2_60 | 12.00002 | .875 | .0746 | 5.173 | 1083.216 | .247436 |
| trapezoid | 12.00002 | .899 | .0489 | 3.436 | 717.925 | .233333 |
| cyclic | 12.00001 | .811 | .0668 | 5.257 | 1096.896 | .390 |
| tangential | 12.00002 | .865 | .0403 | 6.438 | 1408.518 | .142308 |
| bicentric | 12.00002 | .878 | .0565 | 4.561 | 982.236 | .274390 |
| heptagon_0124 | 12.00003 | .909 | .1004 | 4.692 | 995.376 | .203156 |
| generic | 12.00002 | .909 | .0532 | 3.440 | 721.680 | .242667 |

All 13 k=8 mean maxima round to 120 deg. The smallest leaf angle in the pure rule is exactly the smallest seed angle divided by 2^k, attained by repeatedly retaining another side and the small angle. The square wins this global-minimum statistic and area mean at k=8 among the tested shapes. The largest vertex-to-nearest-new-point gap is smallest for rectangle2 (.1969 times diameter at k=8), followed by the sheared parallelogram (.2413), whereas rectangle2 also has the lowest sampled covering radius (.1266). These are finite-shape model comparisons. Seed coordinates are normalized to first diagonal length 1, so inverse-length conductances use that unit.

## 2. Periodic tessellation and exact Bloch-Fourier symbols

### 2.1 Tiling theorem, including concave simple quads

Let p=V2-V0, q=V3-V1 and H_i(x)=Vi+V(i+1)-x. The differences of H_i shifts from H_0 are p, p+q and q in cyclic order. The translated copies of Q and H_0(Q) by Zp+Zq pair every directed boundary edge with its oppositely directed mate. The signed shoelace area of a CCW simple Q is det(p,q)/2, which is positive. This also makes p,q independent. The sum of indicators of all periodic translates is locally finite and has zero distributional derivative because the paired boundary contributions cancel. It is constant almost everywhere, and its average is 2 area(Q)/det(p,q)=1. This proves a tiling with disjoint interiors, including concave simple Q. A parallelogram can use its adjacent edge lattice and a single tile. A translation cannot map a non-centrally-symmetric Q to its half-turn mate. The two-tile lattice is therefore the indicated tile-preserving motif. Concave Q requires a valid interior triangulation; the diagonal-intersection fan used in this study requires convexity.

For any A in GL_d(R), images of the standard unit-cube translates give the parallelotope tiling with translation lattice A Z^d. A Kuhn triangulation has d! simplices ordered by coordinate permutation. Each full-dimensional simplex lies within one cell. A strictly interior stellar insertion stays within that cell, including for arbitrarily sheared cells.

### 2.2 Exact local Schur and complexity

Let T be a nondegenerate d-simplex with fixed positive definite constant diffusion tensor. With prescribed old vertex data, its affine interpolant agrees with the old boundary trace. For any piecewise-linear bubble v vanishing on that boundary, integral grad(v)=0 by the divergence theorem. Hence the energy cross term between v and the affine minimizer is zero. The remaining bubble energy is positive unless v is zero. This proves the exact coarse FEM stiffness after eliminating every interior child degree of freedom for every interior split point. The verifier independently assembles simplicial gradients and performs Schur elimination on the tetrahedron controls. Negative scalar edge weights preserve this stiffness identity.

For a stellar spoke with edge coefficients w_i, its diagonal pivot S=sum_i w_i is positive in FEM (the bubble basis has positive energy), or positive for ordinary positive bars. Elimination adds w_i w_j/S to boundary edge ij, and changes a load f_i by f_center w_i/S. Reconstruction is the corresponding weighted interpolation plus f_center/S. At the moment of eliminating the newest generation its vertices form an independent set and each parent is already a clique. Different cells share only retained boundary degrees of freedom. Reverse generation order therefore costs O(d^2 N) arithmetic and O(d N) reconstruction data at fixed d, plus the coarse Bloch solve. The whole multilevel L_II is generally coupled. Only the current last-generation block is diagonal. Bit complexity of exact radicals and Fractions is separate.

### 2.3 Exact symbol, including inverse-length weights

Use z_j=exp(i k_j), where k_j is the phase relative to lattice translation. For a retained vertex i represented by orbit a_i and integer offset t_i, define the row B_i=e_(a_i)^T z^t_i. A condensed edge of weight w contributes the Hermitian Laurent symbol

```
w (B_i-B_j)^* (B_i-B_j).
```

The full symbol is their sum across one fundamental domain. All phases cancel at zero wave number on constant data. The convention uses algebraic Laurent polynomials, with conjugation z -> z^-1 on the unit torus.

For a parallelogram the four boundary embeddings are the single orbit with offsets (0,0),(1,0),(1,1),(0,1). For a general Q use two orbits A=V0, B=V1 and lattice (p,q). Q has embeddings A0,B0,A(1,0),B(0,1). H0(Q) has B0,A0,B(-1,0),A(0,-1). The off-diagonal acoustic/optical coupling is retained exactly. The JSON records the Laurent matrices for every control, the four exact depth-specific unit symbols, and the common embedding for inverse-length symbols. To condense the hub, replace w_ij by w_ij+g_i g_j/sum(g) in the seed FEM. For periodic unit bars start from rim S/2, spokes S, and apply the same hub elimination. Each original physical rim bar is allocated half to each tile.

For inverse length define the exact recursive function E(T,k) returning only the increments on the old pair edges:

- E(T,0)=0. Compute the incenter P by weighting vertices by opposite (d-1)-face volumes. Form one new simplex T_i by replacing vertex i by P.
- For each child add E(T_i,k-1) to the corresponding old pair or spoke. Start all old pairs at zero and each spoke at 1/|P-V_i|.
- Eliminate the spoke star. The old pair increment equals its accumulated increments plus w_i w_j/sum(w).
- Add old-edge increments to the original inverse length once per physical edge, combining adjacent cells by the indicated Bloch embeddings.

The JSON stores exact compressed arithmetic circuits for quad and 3D Kuhn metric-length symbols at k=0,1,2,3, with integer node IDs. Node opcodes const,+,-,*,/,sqrt are exact operations; const is a SymPy rational or exact algebraic trigonometric expression, never a rounded decimal. Root lists are in pair order 01,02,03,12,13,23 for quad condensed symbols and translation-offset order for 3D. The exact expression for each matrix entry is the Laurent sum above with these root weights. The disk roots use full original rim conductance. An exact 3-4-5 triangle with I=(1,1) independently tests the radical star weights 1/sqrt(2),1/sqrt(5),1/sqrt(10). Numerical evaluation of the quad circuits is cross-checked against the reverse-layer solver.

In lattice coordinates P=A x, the physical affine FEM quadratic long-wave coefficient is |det A| (A^T A)^(-1) per cell. Dividing by cell volume gives g^-1. For any periodic piecewise-linear trace with bounded cell oscillations the affine patch is the minimizer at leading order, by the same zero-cross-term argument over a period. In the two-orbit quad the optical variable must follow the affine offset at first order when taking the acoustic coefficient. A unit vector normalization on orbit amplitudes introduces an orbit-count factor. The exact Bloch stiffness matrices, rather than generalized mass-matrix eigenvalues, are the specified dispersion. A dynamic FEM dispersion including eliminated mass or frequency-dependent Schur would be a different spectral problem.

The 2D unit symbol is exactly S times its k=0 symbol, isotropic in lattice phase coordinates for the parallelogram motif by equal weights on the symmetry-related axis directions. Physical coordinate isotropy changes under shear. For a generic two-tile motif the topology still fixes its symbol in the diagonal translation basis. Metric-length weights depend on lengths and ray placements; their symbol is not a single topological or cotangent multiplier. Numerical phase samples in the ledger use (pi/3,pi/5) in 2D and (pi/3,pi/5,pi/7) in 3D.

## 3. Parallelotopes, rhombohedra and simplices in dimension d

### 3.1 Affine lift and periodic conductance

All requested dimensions d=2,3,4,7,8,15,63 are treated by the same Gram-coordinate equations. The hypercube has G=I, an orthotope has G=diag(a_i^2), an equal-edge equicorrelation rhombohedron has G=(1-c)I+c 11^T with -1/(d-1)<c<1, and a general parallelotope has G=A^T A positive definite. The equicorrelation inverse is

```
G^-1 = I/(1-c) - c 11^T / [(1-c)(1+(d-1)c)].
```

Its eigenvalues are 1/(1-c) with multiplicity d-1 and 1/(1+(d-1)c) with multiplicity 1. The exact d-dimensional controls include c=1/2 and orthotope a_i=i. A positive-definite arbitrary shear example is G=diag(i^2)+11^T, with inverse D^-1-D^-1 11^T D^-1/(1+1^T D^-1 1). More general equal-edge cells can have different off-diagonal Gram entries. The formulas apply to every SPD G. Higher-dimensional non-parallelotope convex cells can be tetrahedralized or simplicially triangulated with no guarantee of a lattice tiling. For each nondegenerate simplex B is the matrix of its edge columns in reference coordinates, D0 consists of a first row -1^T followed by I, and its exact scalar FEM matrix is

```
K_T = sqrt(det G) |det B|/d! * D0 B^-1 G^-1 B^-T D0^T.
```

This formula and the interior-bubble elimination proof hold regardless of opposite facet parallelism. The verifier adds an explicitly perturbed tetrahedron and a regular tetrahedron to the 3D sample. It also computes all six tetrahedra of each of the six tested 3D parallelotopes.

The exact periodic Kuhn symbol for arbitrary d is the finite permutation sum of the local matrix above. For permutation sigma, set n_0=0 and n_j=sum_{ell<=j} e_(sigma(ell)). Use B_i=z^n_i in the formula of section 2.3, or directly sum b_sigma^* K_T b_sigma with b_sigma=(z^n_0,...,z^n_d). This is an exact expression even at d=63; materializing 63! chambers is unnecessary to define it. The small-k metric-length symbol uses the same permutation sum with the recursive edge increments. For the six d=3 metrics the ledger gives actual Laurent polynomials for FEM and unit models and exact circuit roots for inverse length, k=0..3. The coefficient of the quadratic phase term is checked exactly against sqrt(det G) G^-1 in all six cases.

The all-d unit increment on each old simplex edge obeys

```
A_0=0, A_(k+1)=(d-1)A_k+(1+d A_k)/(d+1),
B=d-1/(d+1)=(d^2+d-1)/(d+1),
A_k=(B^k-1)/(d^2-2).
```

An old edge belongs to d-1 child simplices and a new spoke belongs to d. Eliminate the latter as a K_{1,d+1} star. Every coarse edge of multiplicity m_e therefore has conductance 1+m_e A_k. In a Kuhn torus an edge offset with m distinct positive coordinate steps occurs in m!(d-m+1)! chambers per period: order its m elements as a consecutive block among the other d-m elements, and choose the block's internal order. Summing over subsets gives d! choose(d+1,2) edge incidences. Thus in 3D the axis, face-diagonal and body-diagonal multiplicities are 6,4,6 respectively, giving conductances 1+6A_k,1+4A_k,1+6A_k. They do not all scale by (11/4)^k. In 2D all incidences are 2, so the common (5/3)^k factor is exact. General d has exponent B, shape-independent but edge-dependent prefactors.

### 3.2 Why the 2D tree collapse breaks

For equal-length 2D edges a,b, (a+b) dot (a-b)=|a|^2-|b|^2=0. In dimension 3 there are four unoriented body diagonal directions s in {(+1,+1,+1),(+1,+1,-1),(+1,-1,+1),(+1,-1,-1)}. Their squared lengths and cross dots in a rhombohedron are

```
|A s|^2=(1-c)*3+c(sum s)^2,
(A s) dot (A t)=(1-c)(s dot t)+c(sum s)(sum t).
```

Four independent nonzero pairwise orthogonal directions cannot exist in R^3. For the cube off-diagonal pair cosines are +1/3 or -1/3. At c=1/2 some pairs become perpendicular while three pairs still have cosines ±1/sqrt(3). At c=1/3 the six cosines in the ledger's lexicographic order are 1/7,1/7,-sqrt(105)/21,-1/7,sqrt(105)/21,sqrt(105)/21. At c=-1/3 the values are 5/11,5/11,-sqrt(33)/33,-5/11,sqrt(33)/33,sqrt(33)/33.

Nonorthogonality alone does not compute the FEM graph. The oracle independently cones the 12 triangles of a consistently face-triangulated parallelotope to its centre and assembles the 9x9 stiffness. Every tested G has 18 nonzero corner-corner and 8 nonzero hub-corner edges, giving cycle rank 18. In the cube, the corner edge 000--001 weighs 1/6 and the face diagonal 000--011 weighs -1/6. In the 60-degree rhombohedron those two coefficients are sqrt(2)/6 and -sqrt(2)/6. This is an exact direct failure of the K_{1,8} collapse even for the most symmetric cube, in this specified tetrahedral central fan. A different face triangulation changes individual coefficients.

In a tetrahedron let H_ij=grad(lambda_i) dot grad(lambda_j). Its stiffness is volume times H. For opposite edge kl to pair ij, let theta_kl be the internal dihedral between the faces opposite i and j. Normals give cot(theta_kl)=-H_ij/sqrt(H_ii H_jj-H_ij^2). The triple-product identity volume*sqrt(H_ii H_jj-H_ij^2)=|e_kl|/6 proves

```
w_ij = -volume H_ij = |e_kl| cot(theta_kl)/6.
```

The algorithm checks all 216 weights of the 36 tetrahedra exactly, along with the standalone tetrahedra. For the reference ordered cube orthoscheme its matrix is (1/6) tridiagonal with diagonal (1,2,2,1) and immediate off-diagonal -1. For c=1/3 the first row is (2sqrt(15)/45,-sqrt(15)/18,0,sqrt(15)/90) and the full rational-radical matrix is in JSON. These are scalar FEM matrices; central-force elasticity uses a vector compatibility map and relaxes internal displacements.

Maraldi linkage is concrete. The public `incentre-lattices/studies/maraldi-rhombic-dodecahedron-exact/README.md` certifies rhombic dodecahedron face edge squares 3, diagonal squares 8 and 4, obtuse edge angle cos=-1/3 and adjacent normal cosine 1/2. Reversing one edge gives the acute angle cos=1/3. The equicorrelation Gram controls use these two signs and the 60-degree case. Each rhombic face in isolation has the exact 2D collapse; the full solid has different facet normals and nonorthogonal body diagonals. The dodecahedron is a 12-face polyhedron with 14 vertices, whereas the trigonal rhombohedron is a 6-face parallelotope. Its cube fan FEM and its pyramid insphere Farkas certificate are different computations.

### 3.3 Gen-1 exact Niven sieve

Write N for the Gram matrix of unit outward normals. In child i retain its old outward normal n_i and use (n_j-n_i)/sqrt(2-2N_ij) for every other outward normal. This is the equal-slack characterization of the incentre: the child is the region where the i-th inward distance is smallest. The new dihedral along inherited faces has squared doubled cosine 2(1-N_ij). For two new faces j,l the squared doubled cosine is

```
(1+N_jl-N_ij-N_il)^2 / ((1-N_ij)(1-N_il)).
```

If the angle were pi-rational then this value would be an algebraic integer. A rational noninteger value or nonmonic primitive minimal polynomial proves impossibility. Every tested instance has such a witness. Examples (x denotes the squared doubled cosine):

| Seed family | Child angle type | Value or primitive irreducible polynomial |
|---|---|---|
| cube Kuhn orthoscheme | new/new | 8x^2-8x+1 |
| orthotope (1,2,3) | inherited half | 5x^2-20x+4 |
| rhombohedron c=1/3 | inherited half | 2x^2-8x+3 |
| rhombohedron c=1/2 | inherited half | 3x^2-12x+4 |
| rhombohedron c=-1/3 | new/new | 2/3 |
| sheared | inherited half | 643531x^2-2574124x+664200 |
| regular tetrahedron | inherited half | 8/3 |
| perturbed tetrahedron | inherited half | 1261x^2-5044x+2450 |
| T24 cube chamber | new/new | 8x^2-8x+1 |

The extra exact scan covers equiedge increment Gram parameters -2/5,-1/3,-1/5,0,1/5,1/3,1/2,3/4 (Hill-type chains) and four simple-shear Gram parameters ±1/3,±2/3. These are nonrigid shape families sampled at exact rational controls. No point escapes in this scan. The universal statement over all nondegenerate tetrahedra, including all rational-dihedral Hill families or specially tuned real Gram matrices, is **FALSE_BEDROCK_SUSPECT**. The integrality test is a sufficient obstruction when it fails. Passing it would still require proving that the doubled cosine is a root-of-unity trace. The finite scan proves no exhaustiveness claim for the continuum of metrics.

### 3.4 K_{1,d+1} gauge and affine ray-walk IFS

The scalar gauge is a star with d+1 spokes c_i, positive pivot S, and reduced pair weights c_i c_j/S. Its degree and topology are affine-invariant, as are barycentric addresses. Unit bars preserve the gauge numerically under an invertible affine map. Inverse length and Euclidean FEM coefficients transform with the metric. For a ray-walk map F_i(x)=(1-lambda)x+lambda V_i on a d-simplex, 0<lambda<1, the barycentric image consists exactly of points with coordinate i at least lambda. The union covers the simplex iff lambda<=1/(d+1). The barycentre is an explicit hole for larger lambda. Pairwise overlaps have positive volume iff lambda<1/2. For lambda=1/2 two pieces meet at their shared edge midpoint, and for lambda>1/2 all first-level pieces are separated.

| Regime | Geometry / exact invariant |
|---|---|
| 0<lambda<=1/(d+1) | full cover, dim_H=d |
| 1/(d+1)<lambda<1/2 | central hole with pair overlaps; similarity dimension is an upper bound, exact Hausdorff dimension in this entire overlap regime is open here |
| lambda=1/2 | simplex gasket with open set condition, dim_H=log2(d+1) |
| 1/2<lambda<1 | separated Cantor dust, dim_H=log(d+1)/[-log(1-lambda)] |

The extra volume threshold lambda_vol=1-(d+1)^(-1/d) is when the sum of first-level volumes equals parent volume. Above it the first-level total is smaller. Below it overlaps can already leave a central hole, so the threshold does not certify cover. At lambda=1/2 the depth-k union has volume fraction ((d+1)/2^d)^k. At the cover threshold the union has full volume at every k. Both results are exact in every requested dimension. The JSON contains rational address paths and the exact volume fractions for all depths, used as a factor shared by all shapes and ray moves. The IFS acts on each simplex in its barycentric coordinates.

| d | cover threshold | B | dim_H at lambda=1/2 |
|---:|---|---|---|
|2|1/3|5/3|log2(3)|
|3|1/4|11/4|2|
|4|1/5|19/5|log2(5)|
|7|1/8|55/8|3|
|8|1/9|71/9|log2(9)|
|15|1/16|239/16|4|
|63|1/64|4031/64|6|

The integer resonance is exactly d+1=2^m. Affine conjugacy F_i^A=A F_i A^-1 (with translations included as appropriate) and the bi-Lipschitz invariance of Hausdorff dimension make these thresholds, overlaps, address counts and dimensions invariant under GL_d(R), including strong shear.

The singular values bound every Euclidean distance: sigma_min |x-y|<=|A(x-y)|<=sigma_max |x-y|. Taking infimum over a vertex set followed by supremum over the cell proves the same bounds for covering radius. For inradius, an inscribed ball maps to an ellipsoid containing a sigma_min-scaled ball, and application of the inverse map yields the upper bound. For a parallelotope the exact inradius is 1/(2 max_i sqrt((G^-1)_ii)) by the centre-to-facet distances. Ratios of radii or distance-to-diameter can distort by up to kappa(A). Transformed face normals are proportional to A^-T n. The normalized direction map on the sphere has differential norm at most kappa, by projecting the derivative orthogonally to the transformed direction and dividing by its length. Applying the inverse direction map yields theta/kappa<=theta'<=kappa theta for angles between normals, or for interior dihedrals by reversing one normal. Taking the minimum preserves these bounds. These are distortion inequalities, not exact equality of all Euclidean measures to one universal condition-number factor.

## 4. Factorial ray-slide and periodic experiments

### 4.1 Protocol and matched metrics

For every quad use its four seed fan triangles. For all 13 shapes enumerate pure k=0..8, and each shifted rule k=0..6. For the four primary 3D periodic controls use all six Kuhn tetrahedra, five rules k=0..6. At depth six this is 2916 leaves per quad and 24576 per 3D cell. Preserve all old vertices. The IFS lambda factor is represented exactly by its common barycentric address maps and volume/membership certificates in section 3.4; it is a separate sampling mechanism defined on each simplex. It is not a second vertex insertion rule. Its Cartesian product with shape, rule and depth is factorized in JSON. Tessellation reuses the periodic embeddings for every rule, with cotangent and unit symbols exact for any interior placement, and metric-length Bloch phase samples computed for every enumerated depth.

Incenter barycentric coordinates b_i are proportional to opposite facet measures. For normalized negative tau select vertex j opposite the largest facet (largest angle in 2D). Set

```
t = tau b_j/(1-b_j)
P = I + t(V_j-I).
```

This is the explorer's negative-tau ray convention. It makes the new coordinate at j exactly (1+tau)b_j, and multiplies the other coordinates by 1-t. The normalized endpoint tau=-1 is the opposite-facet intersection of that ray. For 3D the largest-opposite-facet choice is the defined generalization, since a tetrahedron has six dihedrals and four vertices. The separate toward-C rule moves 95% from I to the vertex nearest the original C (3D cell centre); if C itself is retained it moves along that spoke toward C. This defines the rule even after dropping C. All moves preserve strict interior points for the finite tau values.

The geometry results are NUMERICAL with extended-precision coordinate/angle calculation, floating linear solves and deterministic enumeration, without Monte Carlo. At each level the metric-length reverse solve retains exact graph structure; the presented values are numerical evaluations. Angle means are degrees. In 2D measure weighting is area, in 3D volume weighting of minimum internal dihedral. Corner gap is the maximum over original corners of distance to the nearest generated centre, normalized by original diameter. Cover radius is a grid-sampled lower estimate of the true covering radius, using all original vertices plus generated centres (20 divisions in barycentric coordinates in 2D, 8 in 3D). The corner-distance statistic is distinct from cover radius, and is undefined at k=0 with no generated points. The quad centre nearest-point gap is also recorded.

### 4.2 Matched-depth result for tau=-0.95

| Quad | mean min weighted, pure k6 | shifted k6 | corner gap improvement | sampled cover improvement |
|---|---:|---:|---:|---:|
| square | 2.362 | 38.304 | 4.3948x | 4.4501x |
| rhombus60 | 2.139 | 36.579 | 3.0173x | 3.0721x |
| rhombus_2pi7 | 1.989 | 35.487 | 2.6617x | 2.6165x |
| kite | 2.206 | 37.122 | 4.0709x | 3.4813x |
| orthodiagonal_generic | 2.173 | 36.871 | 3.5945x | 3.1784x |
| rectangle2 | 2.106 | 35.690 | 1.8391x | 2.3264x |
| parallelogram2_60 | 1.892 | 35.639 | 4.0007x | 2.4850x |
| trapezoid | 1.946 | 35.254 | 4.0988x | 2.5185x |
| cyclic | 1.753 | 34.649 | 2.9699x | 2.6180x |
| tangential | 1.870 | 34.407 | 2.7079x | 2.8614x |
| bicentric | 1.901 | 35.455 | 3.7347x | 3.7885x |
| heptagon_0124 | 1.966 | 35.579 | 2.7121x | 2.7494x |
| generic | 1.967 | 35.505 | 3.7434x | 2.1015x |

The selected parallelogram and generic Q have nonzero cotangent rim cycles and their nonzero four-point deltas are exactly unchanged by the shifts. Their k6 area-weighted minima pass a finite-depth positive-angle improvement. Both satisfy the exact cell-decoupled elimination criterion. The parallelogram reaches 4x on the corner-distance metric by a thin 0.0007 margin; generic Q fails. Neither reaches 4x on sampled covering radius. Both have extremely small individual leaf angles, about 4.8e-9 and 3.4e-9 degrees at k6. For the generic Q the minimum area mass falls from 7.44e-6 to 4.85e-15. Thus a large area-weighted average can coexist with severe starvation of selected tiny triangles. The requested all-shape conjunction fails. At tau=-0.99 the area-weighted means are about 38.8 to 43.5 deg across tested quads, with even thinner cells. The toward-C rule has count mean min about .22 to .25 deg at k6, often with a much larger corner gap. Full depth trajectories and all five rules appear in JSON.

| Tetrahedral cell | volume mean min pure k6 | shifted k6 | corner gap improvement | sampled cover improvement |
|---|---:|---:|---:|---:|
| cube | 3.057 | 36.228 | 1.279x | 1.357x |
| orthotope | 2.669 | 35.448 | 1.420x | 1.549x |
| rhombo_60 | 2.870 | 34.489 | 1.325x | 1.262x |
| sheared | 2.858 | 35.960 | 1.303x | 1.288x |

These numerical 3D improvements do not follow from the two-dimensional angle map, which does not act on tetrahedral dihedrals.

### 4.3 Endpoint mechanism and exact prior-art classification

At tau=-1 the j-th child loses all its volume. The surviving planar children use the intersection of the angle bisector from V_j with the opposite side. If that side has endpoints V_l,V_m, adjacent lengths opposite l,m are a_l,a_m, and the intersection is (a_l V_l+a_m V_m)/(a_l+a_m). The largest-angle rule selects the longest side, but splits it at the angle-bisector ratio. For the right triangle (0,0),(3,0),(0,4), this point is (12/7,12/7); midpoint bisection gives (3/2,2). They agree iff incident sides have equal length. At the endpoint the positive-volume hierarchy is binary, whereas every interior tau>-1 retains three children with a very small mass at j. The volume-starvation mitigation at fixed finite depth is explained by suppressing that small-mass child and redistributing mass to the other two. An all-depth uniform positive mean bound for a fixed interior tau has yet to be established.

N0 prior art: Rosenberg and Stenger, *A Lower Bound on the Angles of Triangles Constructed by Bisecting the Longest Side*, Math. Comp. 29 (1975), 390-395, prove a lower angle bound for midpoint longest-edge bisection. [DOI](https://doi.org/10.1090/S0025-5718-1975-0375068-5). Adler, *On the Bisection Method for Triangles*, Math. Comp. 40 (1983), 571-574, proves finite similarity-class behavior of midpoint longest-edge bisection and estimates long edges. [DOI](https://doi.org/10.1090/S0025-5718-1983-0689473-5), [public text](https://paperzz.com/doc/7623737/on-the-bisection-method-for-triangles). This literature certifies the actual midpoint rule. N1 candidate is extension to the ray-angle-bisector near-boundary rule and its measure, curvature and hole objectives. The explicit unequal-side counterexample blocks importing the midpoint theorem along this ray. The finite numerical recovery is evidence for that N1 question. Uniform all-shape anti-starvation or finite similarity of fixed-tau descendants is FALSE_BEDROCK_SUSPECT. Actual midpoint subdivision also inserts points on coarse shared edges and requires conforming coordination across cell boundaries, which invalidates the simple independent interior-only elimination architecture at that layer.

## 5. Embedded SOP-25 x SOP-27 recursive why-peel and Law-5

| Surprise | T1 prototype and measurement | T2 metric / representation | T3 inversion / counterexample | T4 bedrock |
|---|---|---|---|---|
| Orthodiagonal collapse | Seed fan, full cot assembly | Normalize diagonal moduli | Rim coefficients t,-t,t,-t | Exact iff cos omega=0, positive spokes, tree |
| Signed PSD | Separate signed rim from total stiffness | Ground C and normalize by D | Rank-two signed cycle has +/-c/h eigenvalues, while total eigenvalues 1±c after normalization | Exact gradient energy and inverse |
| Resistance curvature | Use three pair sums, sort | Compare R and sqrt(R) | Nonorthogonal zero-gap control; average ratio bounded while gap diverges | Exact six resistances and phi limit |
| Same gasket, area starvation | count and area sample different addresses | Dyadic affine angle map vs sine child transition | Contraction of min under area; permanent gap despite angle mixing | Exact count distribution and area expectation |
| 3D collapse fails | distinguish body diagonal from facet diagonal | Gram body-diagonal rank and tetrahedral gradient FEM | Cube centre fan has 18 nonzero corner edges | Exact finite fan witnesses; dimensional orthogonality obstruction |
| Niven rationality | inherited ridge halving survives | normals and squared doubled cosine | all tested minimal polynomials nonmonic | FINITE EXACT obstruction; universal wall open |
| Periodic gain | eliminate current generation first | graph versus metric vs physical phase | compare Kuhn incidence counts, optical mode | exact fixed-d linear elimination and stiffness invariance |
| IFS resonance | interior cover test on barycentre | barycentric affine conjugacy | overlapping vs touching image interiors | exact thresholds and dimension at half/dust |
| Shift anti-starvation | compare depth-six minimum, mean, true/coarse radius proxy | volume-small child is downweighted | angle-bisector foot vs midpoint, thin child survives | exact endpoint and finite data; uniform cure FALSE_BEDROCK_SUSPECT |
| Law-5 transfer | remove names | instantiate recipient operator | counterexample or applicability hypotheses | conditional transfer only, see below |

### 5.1 Deep mechanical peel

The loss of the rim is linear in the cross-angle cosine because every old side opposite C sees exactly one triangle. The star remains positive because the paired spoke cotangents sum to positive length ratios. Inverting the grounded operator exposes the rank-two cross-sign perturbation. The Schur resistance limits then isolate physical anisotropy from a metric diagnostic. A signed cycle with two negative edges has positive product of edge signs (balanced in the sign-switching sense), even though its bare Laplacian is indefinite. Calling it frustration is meaningful as an indefinite quadratic contribution competing with positive spokes, with the stated operator. The condition h>0 and |c|<1 supplies the precise positivity margin. Euclidean flat curvature is zero throughout all nondegenerate planar seeds.

The next layer replaces angle data by facets and inverse metric in dimension 3. Four unoriented body directions cannot have a diagonal four-by-four positive Gram in dimension three. More decisively the assembled cube fan has signed corner weights, so no 2D tree argument yields a volume FEM tree. Niven failure operates on normals of bisected slack walls; inherited half dihedrals and new/new dihedrals have different formulae. The finite exact scan is the stopping point for a global real-parameter classification.

The final layer tests what ray motion actually changes. New-point barycentric mass gives the exact small-child factor 1+tau, while finite geometric cover can improve. Moving interior vertices leaves flat FEM boundary Schur data unchanged. Measure improvement and scalar resistance gap can therefore coexist without implying angle regularity, a midpoint theorem, or a uniform hole collapse. The direct comparison controls are the unusually small global angles and the generic-Q matched-depth gap below 4x.

### 5.2 Law-5 bare-operator cross-pollination, zero smuggling

| Raw operator | Public recipient / exact transfer or obstruction |
|---|---|
| rank-two indefinite contribution stabilized by positive diagonal | `continuum` curvature-triad study gives the positive unweighted C4 shortest-path delta=1 and tripod Gram det=-4. Our signed rim has spectrum {0,0,±cot omega}; adjoining the spokes restores PSD. This is an explicit algebraic comparison. An exact named SignedDefect normalization was not located in the permitted public continuum tree, so identity with that named quantity is FALSE_BEDROCK_SUSPECT. |
| grounded inverse and squared-distance kernel | For any grounded positive-definite K, R_ij=(e_i-e_j)^T K^-1(e_i-e_j). The Gram for distances sqrt(R) is PSD. The unit-arm tripod with R used as distance has Gram diagonals 1, off-diagonals -1, determinant -4 and sum -3, reproducing the public tripod convention. R-based four-point gaps and shortest-path Gromov quantities must retain their individual definitions. |
| Schur / Krein | Ordinary Hermitian Schur preserves boundary energy and has positive interior pivot here. The public `continuum/packages/kahler-schur-ptkrein/` exact complex-rational Schur/inertia framework shares the elimination identity. A signed rim alone has negative inertia and cannot inherit the full SPD solver. Mapping this graph to a specific indefinite Krein metric needs an explicit metric and compatible blocks. |
| inverse Gram modulus | Maraldi face orthodiagonality and the explicit trigonal Gram values transfer exactly as metric identities. `incentre-lattices/results/radius-ratio/PROOF.md` requires mirror-wall or common-adjacent-normal hypotheses for kissing inspheres. Arbitrary GL_d shear can break these, as Euclidean balls become ellipsoids. `results/rigidity-nd/PROOF.md` uses the vector bar compatibility operator with unit-axis relaxed strain and C11/C12=(d-1)^2. The scalar FEM energy cannot prove that elasticity ratio or preserve contact rigidity. |
| affine covering threshold and binary addresses | At d=63 an IFS address has six bits per step at lambda=1/2 and 64^k words. This integer identity is exact. S^63 is a curved sphere, and 63-simplex IFS pieces live in an affine hull. An arbitrary sphere partition or tangent chart need not have equal-area cells, the same adjacency or the same metric distortion. |
| independent scalar pivots | A recipient with a fixed simplex boundary, independent newest interiors and positive pivots admits the reverse Schur routine and the stated fixed-d operation count. General attention, codec or diffusion stencils need not have parent-clique fill or independent layers. The LPI-239 Stage-3B v1.1 peel in `SOP27_WHY_PEEL_LPI239_STAGE3B_V11_SURPRISE.md` explicitly gives pressure (I+lambda X X^T)^-1 X and nonlinear tangent updates. Woodbury and positive shifted-Gram solves are common raw identities. A sparse 64-dimensional pressure factorization is a concrete conditional operator test; the actual pressure matrix is not verified to have the stellar graph. |
| anti-starvation opposite-face split | A numerical interp test could compare area-weighted error and worst-cell angle using the same points and basis under midpoint, pure and shifted rules. The exact FEM trace identity transfers to piecewise-linear interpolation on fixed parent boundaries. No error guarantee for arbitrary data or nonlinear stencils follows from angle means. A quantization test could use the same simplex addresses and distortion metrics under affine transforms; it needs an actual codebook, data and distortion rate comparison. No ML weight or deployment change is made. |

The public LPI-239 Stage-3B evidence has five locked failed gates and the W4 shell pass with qualifications. Pressure's singular-value response s -> s/(1+lambda s^2) is a shifted-resolvent spectral transform, whereas our star elimination preserves boundary quadratic forms. Its learned gate rank, cosine logit constraints, calibration, actual packed bytes and error measures are independent of the geometric address identity. A matched frozen-data operator comparison would need sparsity, pivots, residual, conditioning and runtime controls before any claimed speedup or quality transfer. These application-level outcomes remain FALSE_BEDROCK_SUSPECT. No model weights were loaded or written.

## 6. Reproduction and audit boundaries

Run the single script using the public study's Python environment:

```sh
[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B verify_lpi247_quad_moduli_nd.py
[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -O -B verify_lpi247_quad_moduli_nd.py
[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B -W error verify_lpi247_quad_moduli_nd.py
```

Redirect stdout separately and compare bytes; the retained canonical JSON is `lpi247_results.json`. `checks_passed` counts fail-closed algebraic and explicitly numerical checks. The verifier checks its own AST for bare assert statements. Exact symbolic proofs in sections 1-3 and circuit expression identities are distinguished from floating evaluations. Depth k>3 inverse-length coefficients and geometric/angle-mass measurements are numerical evaluations of the stated recurrence. Large-d formulas and dimension thresholds are proven without enumerating factorial cells or exponential address trees. The full real moduli Niven classification, fixed-tau all-depth mean regularity, exact finite covering radii, and model-level transfer remain open. The dedicated SOP-27 artifact and compact receipt record the peel and parity.
