The chromatic number of
the Euclidean plane is seven
OpenAI
Abstract
We prove that every six-coloring of the Euclidean plane contains a monochromatic pair
at distance one. Together with Isbell’s seven-color tiling this resolves the Hadwiger–Nelson
problem. The proof works in ZFC for arbitrary color classes. A transfer theorem reduces
the problem to measurable colorings that separate almost every unit pair. From such a
coloring we construct a closed cover and use a computer-assisted classification of its boundary
configurations to build a plane map. We obtain a contradiction in each of two cases, using
winding numbers in one and positive curvature in the other.
1 The unit-distance problem
Join two points of the Euclidean plane when their distance is one. The Hadwiger–Nelson problem
asks for the chromatic number of this graph, the least number of colors in a coloring that assigns
distinct colors to the endpoints of every edge. The color classes can be arbitrary sets. We work
in ZFC.
Isbell’s tiling gives an upper bound of seven. The exclusion of five colors in [34, Theorem 1.1]
left just two possibilities, six and seven. We rule out six.
Theorem 1.1. The chromatic number of the Euclidean plane is seven. There is a proper Borel
seven-coloring. In every Lebesgue measurable six-coloring c, the set
{(x, u) ∈ R
2 
× S
1 
: c(x) = c(x + u)}
has positive measure for the completed product of area and normalized arc length.
Thus seven is also the answer for Borel and Lebesgue measurable colorings, and even for weak
measurable colorings. In the last problem the color classes are Lebesgue measurable and the
endpoints need have distinct colors only for almost every edge in the product measure above.
The main work is to exclude a weak measurable six-coloring. This suffices because the transfer
theorem of [34, Theorem 1.3] produces such a coloring whenever an arbitrary proper six-coloring
exists. Once we know the unrestricted lower bound, a short argument in the opposite direction
gives more. There is a finite set of points requiring seven colors. Averaging over copies of this
set gives a uniform positive lower bound on the frequency of monochromatic unit pairs in large
squares for every measurable six-coloring (Section 4).
1.1 History and earlier approaches
Edward Nelson posed the problem in 1950. He found the lower bound four, and John Isbell
found the seven-color hexagonal tiling. Soifer [40, pp. 15–19] traces these observations through
correspondence with both mathematicians. Hadwiger’s published formulation [17] asks how many
1

2 The chromatic number of the plane
sets, each avoiding unit distance, suffice to cover the plane. The sets may overlap, since one can
assign each point to the first set containing it. Isbell’s tiling leaves an entire interval of distances
absent within each color. The lower bound asks for a coincidence at a single prescribed distance,
however the colors are distributed.
Finite obstructions. The seven-point spindle of Leo and William Moser [29] shows how to
force such a coincidence with three colors. Glue two equilateral unit triangles along an edge, with
their third vertices on opposite sides. In any proper three-coloring, these two tips have the same
color. Two copies of this rhombus can share one tip and have their other tips a unit apart, since
each long diagonal has length 
√
3. The two forced equalities contradict the last edge constraint.
The compactness theorem of de Bruijn and Erdős [4, Theorem 1] makes the search for finite
obstructions conclusive in principle. For any fixed finite palette, if every finite subgraph can
be colored, so can the whole graph. Yet the lower bound stayed at four until 2018, when de
Grey [6] constructed a finite graph excluding four colors. He used two competing constraints on
a regular unit hexagon with its center. In any proper four-coloring of his first configuration, at
least one such hexagon has three vertices of the same color. They must alternate around the rim,
since consecutive vertices are a unit apart. A second configuration attached at each hexagon
rules out such a triple. His paper also gives a graph on 1,581 vertices. Heule [20] used proofs of
unsatisfiability to extract smaller obstructions on 553 vertices, and Parts [35] obtained one on
509. See also the alternative argument of Exoo and Ismailescu [12] and the hand-checkable proof
of Parts [37].
How large must a graph be to exclude six colors? A partial coloring of the plane gives
a lower bound on its size. Suppose a proper partial six-coloring is measurable and periodic,
leaving a fraction q of the plane uncolored. Translate any n points uniformly modulo the lattice
of periods. The expected number left uncolored is nq, so if nq < 1 some translate is entirely
colored. Pritikin [39] proved six-colorability up to 6,197 vertices. Parts [36] reported a tiling
covering more than 99.985698% of the plane with six colors, raising the six-colorability bound
to 6,992 vertices. One can also count monochromatic edges under random rigid motions, as
in the probabilistic formulation of Bourgeat, Heinrich, Melotti and Robert [2] and the finite
graph bounds of Gwyn and Stavrianos [16]. De Grey and Parts [7] estimated this edge count
for specific tilings. By combining random placement with repairs, O’Neill, Kirkby, Astra and
Fable [32, Theorems 1 and 2] obtain lower bounds of 10,690 vertices and 245,511 edges for any
seven-chromatic unit-distance graph in the plane.
Measurability and density. Falconer [13] had already proved in 1981 that four measurable
colors cannot suffice. The distinction matters even for graphs built from a dense set of unit
directions. Payne [38] considered the graph on the whole plane in which a unit pair is joined
only when both coordinates of its displacement are rational. Payne showed that this graph is
bipartite and that every measurable proper coloring requires at least five colors. Density points
make small perturbations of displacements available in the measurable problem. We return to
this example in Corollary 4.2.
How much area can one color occupy? Take upper density to mean the limit superior of the
fraction covered in expanding squares centered at the origin. By averaging translates, Larman
and Rogers [24] bounded the upper density of a measurable set avoiding unit distance by the
independence ratio of any finite unit-distance graph, the largest fraction of its vertices forming
an independent set. Ambrus, Csiszárik, Matolcsi, Varga and Zsámboki [1] bounded the density
by 0.2470. Dúcz and Varga [10] found a finite graph with independence ratio below 1/4. In fact,
the supremum of the densities equals the infimum of the ratios.

2 How the proof works 3
Proofs using spectral rigidity [34, Theorem 2.3] were given by Dúcz [9, Theorem 1.1], by
Galán [14, Corollary 3] and by Li and Su [25, Theorem 1.1]. The companion paper Finite tests
for Euclidean distance colorings [33, Theorem 1.1] extends the identity to several colors and
arbitrary forbidden distances. The one-color bound cannot rule out six colors. The union of the
open disks of radius 1/2 centered on 2Z
2 
avoids unit distance and has density π/16 > 1/6.
Intervals and maps. A way to force geometric structure is to forbid an interval of distances.
Exoo [11] studied the interval [1 − ε, 1 + ε] and conjectured a lower bound of seven for arbitrarily
small positive ε. Voronov [45, Theorem 1.1] proved this bound for every norm on the plane. The
positive width permits a decisive reduction. Choose one representative in each small hexagonal
cell and give the cell its representative’s color. If the diameter is at most h, distances change by
at most 2h, so a smaller forbidden interval survives when 2h < ε. At a single forbidden distance
this argument loses the constraint altogether.
One can instead assume a decomposition into regions. Woodall [48] studied closed covers and
planar maps. Townsend [42, 43] corrected the argument giving a lower bound of six for maps.
Sokolov and Voronov [41, Theorems 1 and 2] reached seven for locally finite polygonal maps
and for certain maps with curved boundaries. Two ideas from this work are important here. If
the distances from a point to a monochromatic path take values on both sides of one, the point
cannot have the path’s color. Also, along two curves parametrized at unit distance from one
another, the changes of color can be compared through an integer index when only three colors
are available [41, Section 6.1 of the preprint]. Our global argument will compare two walks by
allowing their parameters to vary independently.
From five colors to six. The proof excluding five colors [34, Theorem 1.1] brought the
measurable and geometric approaches together. For every finite palette the transfer theorem
of that paper produces a weak measurable coloring from the existence of an arbitrary proper
coloring. The new coloring need bear no pointwise relation to the original. The five-color
argument studies limiting color distributions on circles as their centers tend to a given point and
their radii tend to one. It extracts a cycle of labels and a family of connected sets, one for each
successive pair, all meeting at a common point. The resulting exclusions on the unit circle and
its two sides rule out every possible cycle [34, Sections 5–8].
The extra color already matters in an idealized cover by closed sets that individually avoid
unit distance. Regard each set as a color. At a point belonging to three sets, all three colors are
excluded on its unit circle. With five colors in total this leaves two closed sets to cover the circle.
Both are needed, since a chord can have length one. They must meet by connectedness, leaving
no color for the other endpoint of a unit chord drawn from a meeting point. With six colors
there are three sets left, and a meeting of two still leaves a choice. We must understand how
these choices fit together at different centers. In the actual cover constructed below even the
exclusion at boundary points needs care. That is why the classification of local configurations
precedes the construction of a plane map.
2 How the proof works
Two pieces of a color can be close together or far apart. If both touch pieces of a second color,
can we carry this comparison across the two contacts? In a simple model the answer is yes. We
first show how to use this fact to confine an entire connected family of tiles near a single loop.
We then explain what can go wrong at a point where four colors meet.

4 The chromatic number of the plane
Agreement
+1
−1
−1
+1
1 0
0 1
i → j, i → j
One common color
+1
0
0
−1
1 0
0 0
i → j, i → k
Conflict
+1
0
0
+1
1 0
0 0
i → j, i → j
Figure 1: A product square for the cyclic order i, j, k. The two changes under each panel run rightward
and upward, respectively. Vertices show comparisons and arrows carry the increments for a circuit. In the
middle panel the tiles of the common color are near. The first two circuits have sum zero. The last has
sum 2 and illustrates the failure of (1) discussed below.
2.1 A comparison on pairs of regions
Imagine a locally finite tiling by connected closed regions, where even the union of the closed
tiles of any one color avoids unit distance. For two tiles P, Q of the same color put b(P, Q) = 1 if
they are near and b(P, Q) = 0 if they are far. This is unambiguous. The distances on P × Q
form an interval missing one, so either all are less than one (near) or all are greater than one
(far). For different colors set b(P, Q) = 0.
Suppose that P touches P 
′ 
and Q touches Q
′
, with both transitions going from color i to color
j. At contact points x ∈ P ∩ P 
′ 
and y ∈ Q ∩ Q
′ 
the same distance |x − y| tests both comparisons.
Consequently
b(P, Q) = b(P 
′
, Q
′
). (1)
This equality will let us compare two walks whose parameters vary independently.
Choose three colors in cyclic order and consider the contact graph on their tiles, joining
touching tiles of different colors. On the product of two copies of this graph, move one coordinate
at a time. A step that does not change b has increment zero. When b changes, a step in the first
coordinate has increment +1 for a forward change in the cyclic order and −1 for a backward
change. Reverse these signs for the second coordinate.
The sum around a product square in this ideal tiling is zero. For two transitions using the
same pair of colors, orient them alike. The matching corners agree by (1), so opposite sides
cancel. For different pairs, only the corner of the common color can carry a one. The steps
away from this corner have equal increments (Figure 1). Thus for a closed walk W in the first
coordinate the integral
I
W 
(Q) = 
∑
P →P 
′ 
in W
increment 
(
(P, Q), (P 
′
, Q)
)
is constant as Q moves in a component. Indeed, sum the square identities along W against a
single step of Q. Contributions at successive vertices telescope. It follows that if I
W 
is nonzero
at one tile, the entire component of that tile must stay close to the walk. A remote tile would
give only zeros.
For example, take three mutually touching tiles of colors i, j, k in cyclic order. Walk from i to
j to k and back to i, testing against the initial tile. The first and last steps each contribute +1
and the middle step contributes zero. Thus the integral is 2. In Part VI we will detect a nonzero
integral for much longer walks by their winding around a hole.

2 How the proof works 5
2.2 How a comparison can fail
Return to the actual problem. Suppose we have a weak measurable six-coloring. We produce a
cover by six closed sets, each the closure of its interior. The interiors are disjoint. At a boundary
point x we retain the whole palette M (x) of colors whose closed sets contain x. If a closed color
contains a unit pair, both endpoints must lie on its boundary (Lemma 6.1). Precisely at such a
pair the distance alone no longer tells us which comparison to use.
For example, imagine colors a, b, c, d meeting in this order around x. Suppose an arc of the
unit circle about x has palette {a, c}, with a thin strip of a just inside and a thin strip of c just
outside. The distance from x to each point on the arc is exactly one. But the strips witness
distances strictly below one for a and strictly above one for c. By the Straddle Rule (Lemma 6.1),
the corresponding components can have only distances at most one for a and at least one for
c. Thus the two comparisons are near and far, respectively. Pairing the transition a → c at x
with a → c across the arc gives the conflict in the right panel of Figure 1. One could resolve the
fourfold meeting by joining b to d instead. The difficult case is when both diagonals have such an
obstruction. In the actual cover we must first justify even the picture of four colors arranged
cyclically around a point.
This suggests testing which transitions are available at a point. Call a subset P of M (x) live
if the colors outside P cover the entire unit circle about x. Failure has a geometric witness, a
point on that circle whose whole palette is contained in P . In the example, an arc with palette
{a, c} prevents {a, c} from being live. Since every subset of a live set is live, the live subsets form
a simplicial complex. When the live pairs form a four-cycle we shall have to choose a diagonal to
add and account for the conflicts this creates.
2.3 From the measurable coloring to a plane map
A regular cover. The first task in Part I is to replace the measurable classes by the closed
sets just described. Taking closures directly could put every point in several colors. Instead
we minimize the supports of the colors in a translation-invariant probability law, using integer
translations. Compactness comes from a property of two independent uniform unit steps. Their
sum has a density, which gives local L
2 
compactness for a single circular average of uniformly
bounded fields. The almost-everywhere edge exclusion then passes to limits (Theorem 5.3). A
second selection among invariant laws gives recurrence and persistence (Proposition 5.7). For a
prescribed countable list of closed local events, each event that occurs survives sufficiently small
changes of the cover supported in a fixed bounded set.
Finite observations on entire circles. We use the local geometry of the cover to write
Boolean constraints on the palettes and on the directions from which colors approach a point.
The first application excludes a point common to all six colors (Theorem 10.1). In Part II we
recover a cyclic order and sectors at the points we call crowns. These are the fivefold points and
those fourfold points where the live pairs form a four-cycle. Crowns form a locally finite set.
Their sectors constrain the directions of every unit contact (Theorem 12.4).
Palettes may change infinitely often around a unit circle. To describe them by finite data we
first choose left and right samples at every angle on every unit circle (Lemma 13.1). Each sample
is a palette occurring arbitrarily close on the indicated side. Now prescribe finitely many centers
and angles. We can insert finitely many intermediate angles so that the right sample at each
angle equals the left sample at the next. The same insertions work for all the chosen centers and
for shifts by multiples of 60
◦
. Thus we can follow a finite sequence of changes while retaining

6 The chromatic number of the plane
every prescribed observation, even if the sequence omits infinitely many intervening changes. We
can also repeat the interpolation with more centers while keeping the old observations.
Part III propagates constraints on such sequences between centers a unit apart and around
rhombi of unit sides. Its tables may include spurious records. What matters is that every realized
configuration retains mutually compatible records through all the reductions (Theorem 27.1). No
fivefold point could be represented in the final tables, so there is no such point (Corollary 27.2).
In Section 28 the records belonging to the cover distinguish one diagonal at each remaining
crown. We prove that the choice can be recovered from the cover alone.
Chains of arcs. In Part IV we follow this diagonal around the unit circle of its crown. The
points where the palette is locally constant along the circle and equals the distinguished pair have
as their closure one or two arcs shorter than 60
◦
. The two endpoints of each arc are themselves
crowns. At each endpoint there is a corresponding arc with the original crown as an endpoint.
Taking one vertex per arc and joining these reciprocal pairs gives a graph of degree two.
Along each chain in this graph we record whether the comparison in the color common to
two successive distinguished pairs is near or far. The sign can change only on cycles of length
six (Theorem 29.1). This is the last use of computation. Constant signs give convex bodies of
constant width one, the wheels. The other possibility gives pairs of shapes called pods. Each wheel
has a center color and a cyclic pattern of three or five other colors on its boundary (Theorem 30.3).
We call it a wheel-3 or a wheel-5 according to the number of distinct boundary labels.
Restoring the comparison. In Part V we change how the colors meet inside the shapes.
Surgery at a pod can bring two pieces of the same color together while preserving their different
comparisons with a third piece. At a wheel we make a central region whose contacts with its
neighbors alternate between arcs and vertices of the wheel boundary. We call these contacts
spokes. Each arc is paired with the vertex at the center of its unit circle, giving two opposite
spokes.
This construction gives a surface called the carrier, with a projection to the original plane.
Sampling the carrier gives a locally finite map. From the map we extract a connected infinite
plane graph called the skeleton. Its vertices carry color labels. For two edges with matching
labels the comparison in (1) holds except for opposite spokes of a wheel (Lemma 36.4). Any one
specified wheel survives sufficiently fine sampling (Lemma 36.6).
2.4 The two obstructions
Winding around two holes. Suppose there is no wheel-5. In Part VI we find two widely
separated Jordan disks, called holes, for the same triple of colors (Theorem 39.7). Pieces of these
colors meeting a closed hole can be isolated in small groups from the rest of the triple. A wheel
gives a round hole. In the absence of wheels we can use any crown carrying two distinguished
arcs. When both kinds of configuration are absent we use a face of the skeleton whose boundary
winds nontrivially through three labels. It gives three nearby sample points, possibly repeated.
Draw disks of a suitable common radius about them. The region covered by at least two of the
disks is the required hole.
The triple and its complement give two closed sides covering the exterior of the holes on
the carrier, after we reassign some pieces between the sides. We start with a loop around each
hole, both in one side. We confine each loop to a compact, relatively open part of its side in the
exterior on which the angle about the other hole lifts to the real line.

2 How the proof works 7
When the confinement does not follow directly from the local geometry, we keep all real
lifts of this other angle. Even a near comparison is set to zero if the lifted angles differ by at
least half a turn. We follow a loop by a walk of odd winding around its own hole, choosing the
comparisons so that only opposite spokes can produce a nonzero square sum. If every square
formed by two steps of the walk has sum zero, the integral tested at any vertex of the walk is 2
modulo 4 (Lemma 41.3). As in the three-tile example, a nonzero integral forces confinement,
now also in the lift. Winding repeatedly around the other hole would lead to arbitrarily distant
lifts. When opposite spokes give nonzero square sums, integrals along paths between successive
centers take the place of the closed-walk integral.
Confinement lets us enclose each loop by a new loop in the opposite side. All these loops cross
a fixed compact path joining the two holes, so they accumulate. Near a limit point we obtain a
nontrivial connected piece of one color. Changes in the comparisons across the loops force this
same piece onto two unit circles. Their centers must therefore coincide in the physical plane. On
a subarc the palette is exactly a pair known to be live at this common center, a contradiction
(Section 42).
A surface of positive curvature. Suppose there is a wheel-5. In Part VII we use the skeleton
to build a triangulated surface. The infinite skeleton will force the surface to be infinite, while
its curvature will force it to be compact.
Label antipodal vertices of an icosahedron alike. Give one pole the label of the wheel center
and arrange its five neighbors in the cyclic order of the labels on the spokes, reading vertices and
arcs alternately. Use the directed edges ij of the icosahedron as vertices of a new graph. We
can cross from ij to ji or turn from ij to iℓ around a triangle ijℓ. The resulting graph is the
truncated icosahedron. Its pentagons correspond to vertices of the icosahedron and its hexagons
to triangles.
We prove that the neighbor labels around every skeleton vertex of label i follow a walk,
possibly with pauses, around the five neighbors of i in the icosahedron. This compatibility is
itself a consequence of the transport argument. At ij take a finitely supported array X indexed
by skeleton vertices of label i, with a separate entry at a wheel center for each spoke toward
label j. Away from the centers the matrix B records the near comparisons. Each center has its
own block, with ones except for zeros between opposite spokes. We call BX the amplitude of X.
For λ > 0 we transport solutions of
λX(p) = m(p)(BX)(p)
along the new graph. For each entry p, the weight m(p) counts the signed winding of the
corresponding walk. At a center we take only the sign of the winding since the spokes are already
separated. The maps on solutions are invertible, preserve the amplitude across matching skeleton
edges and act trivially around hexagons (Theorem 43.3).
At a center the cyclic pattern of neighboring labels repeats 2k times. With λ = 2k − 1 and
the appropriate choice of pole, evaluation of the amplitude at one of its entries is a nonzero
linear functional on solutions. Transport this functional along all paths. Its orbit reaches an
evaluation at every skeleton vertex. Each nonzero functional at a fixed directed edge can be
represented by only finitely many entries, since a solution on which it is nonzero has finitely
supported amplitude. Hence the orbit is infinite. If k > 1, the equation would force the array
to be constant on the entries of each center. Transport around pentagons would then also be
trivial, making transport path independent on the sphere. This would give a finite orbit. Thus
k = 1 at every center (Lemma 44.2).

8 The chromatic number of the plane
A conserved signed count now shows that every orbit element is represented by an evaluation.
Successive turns return it after five or ten steps. These cycles give the vertices of a surface over
the icosahedron, with valences five and ten. No two vertices of valence ten are adjacent. We can
therefore use small spherical triangles with angles below 36
◦ 
at the ten-valent vertices while still
keeping the angle sum below 360
◦ 
at each of their neighbors. This gives positive curvature and
forces the surface to be finite (Lemma 44.4), the desired contradiction.
The two cases exhaust the possibilities. Appendix A specifies the finite checks and how to
reproduce them with the computational supplement. Before beginning the lower bound, we give
the tiling in Section 3 and derive consequences of the theorem in Section 4.
3 The seven-color tiling
Isbell’s hexagonal tiling gives the upper bound in Theorem 1.1. We give the construction in the
lattice notation of [34], keeping track of a closed interval of distances that it avoids. For the
interval problem posed by Exoo [11], Voronov proved that every positive-length interval about
one requires at least seven colors. Together with the tiling this gives equality for [1, b] whenever
1 < b ≤ 
√
7/2 [45, Figure 1 and Corollary 1.1]. We spell out how to assign the boundaries of the
hexagons so that both endpoints are excluded.
Proposition 3.1. For every a > 0 there is a Borel seven-coloring of the Euclidean plane in
which no two points of the same color are at a distance in [a, a
√
7/2].
Proof. By scaling it suffices to take a = 1. Identify the plane with C and set
ω = e
2πi/3
, s = 
√
3/2, Λ = sZ[ω], L = (2 − ω)Λ.
Color a point by the coset in Λ/L of its nearest lattice point in Λ. Break ties by lexicographic
order of the real and imaginary coordinates. This is a Borel rule, and the index is |2 − ω|
2 
= 7.
The closed Voronoi cell H of zero is a regular hexagon of inradius s/2 and circumradius 1/2.
The points assigned to zero form a set H
∗ 
⊂ H, and translation gives the same rule at every
lattice point. No two antipodal boundary points u, −u of H both belong to H
∗
. Indeed, a tie at u
between zero and w̸ = 0 gives a tie at −u between zero and −w, and one of w, −w precedes zero.
Equality in the diameter bound of one would require two antipodal vertices. Hence distances
within one assigned cell are strictly less than one.
For two distinct cells of the same color the center displacement is a nonzero vector v ∈ L. The
distance between points with offsets u, u
′ 
from their respective centers is |v − (u − u
′
)|. Thus the
two closed hexagons are separated by the distance from v to H − H = 2H (Figure 2). Writing
v = s(2 − ω)(m + nω) with m, n ∈ Z gives |v|
2 
= 7s
2
(m
2 
− mn + n
2
). The form in parentheses is
congruent to (m + n)
2 
modulo three. Thus the shortest displacements have length 
√
7 s and all
others have length at least 
√
21 s. In the latter case the separation is at least 
√
21 s − 1 > 
√
7/2.
The six shortest displacements are rotations of s(2 − ω) through multiples of 60
◦
. Rotating
the closed hexagons, we may therefore take
v = (5
√
3/4, −3/4), p = (
√
3/2, −1/2).
The vertex p of 2H is closest to v. Indeed, v − p = (3
√
3/4, −1/4) has negative scalar product
with both edge vectors out of p, namely (0, 1) and (−
√
3/2, −1/2). The entire hexagon therefore
lies in the half-plane (v − p) · (z − p) ≤ 0. Hence the separation is |v − p| = 
√
7/2. Equality would
require two offsets in H
∗ 
whose difference is p in these coordinates. Since p/2 is an extreme point
of H, the offsets would have to be p/2 and −p/2. The tie rule excludes such a pair in every
orientation.

4 A finite obstruction and density bounds 9
0
v
√
7
/
2
2H
0
p 
v
Figure 2: At left, two nearest closed hexagons of the same color. The segment joining p/2 and v − p/2
translates to the segment from p to v at right. The dashed supporting line of 2H is perpendicular to v − p.
For the cells after tie breaking, the length 
√
7/2 is an unattained infimum.
By scaling Theorem 1.1, a single forbidden distance already requires seven colors. The
interval avoided by the tiling also gives an exact result on products. Kanel-Belov, Voronov and
Cherkashin [22] used planar colorings to give seven-color upper bounds for thin Euclidean layers.
Corollary 3.2. Let 0 < a ≤ b, let F be a nonempty subset of [a, b], and let (Y, d
Y 
) be a nonempty
metric space of diameter h. Equip R
2 
× Y with the distance
d
(
(x, y), (x
′
, y
′
)
) 
=
√
|x − x
′
|
2 
+ d
Y 
(y, y
′
)
2
.
If h
2 
+ 4b
2
/7 ≤ a
2
, the graph joining pairs at distances in F has chromatic number seven. In
particular, this holds for every nonempty subset of [a, a
√
7/2] in the plane, and for unit distance
in the closed Euclidean slab R
2 
× [0, 
√
3/7].
Proof. Fix a point of Y and a distance in F . On the corresponding horizontal plane, Theorem 1.1
after rescaling gives the lower bound. Every edge projects to a pair at planar distance in
[
√
a
2 
− h
2
, b] ⊆ [2b/
√
7, b]. Pull back the coloring of Proposition 3.1 for this last interval.
4 A finite obstruction and density bounds
The unrestricted lower bound in Theorem 1.1 has a finite witness. Averaging its copies gives
uniform bounds on how much of a large square can be properly colored with six colors and how
frequently a full six-coloring must produce monochromatic unit edges. The area and frequency
bounds concern measurable colorings.
Corollary 4.1. Some finite set of points in the plane has a unit-distance graph of chromatic
number seven.
Proof. Apply the de Bruijn–Erdős Compactness Theorem [4]. Indeed, in the compact product
{1, . . . , 6}
R
2
each unit edge imposes the closed condition that its endpoints differ in color. By
Theorem 1.1 the intersection is empty, so finitely many conditions already have empty intersection.
Their endpoints require at least seven colors, and the tiling of Section 3 supplies seven.
This argument gives no explicit witness or upper bound on its size. Fix any such set F in a
disk of radius R about the origin. Write n and m for its numbers of vertices and unit edges. Let
a be the minimum number of vertices whose deletion permits a proper six-coloring, and b the

10 The chromatic number of the plane
minimum number of monochromatic edges in a full six-coloring of F . Both are positive. The
resulting density bounds are uniform but depend on the unknown witness F .
We use the method of averaging over copies of a finite graph [2, 16], as in the five-color
bound of [34, Corollary 1.5]. Let c be a measurable partial six-coloring of the plane, using 0 for
uncolored points. In a square Q of side L > 2R, let h
Q 
be the uncolored area fraction. Choose x
uniformly in Q and u independently with normalized arc length on the unit circle. Put
p
Q 
= P
(
x + u ∈ Q, c(x) = c(x + u)̸ = 0
)
.
We may use Borel representatives since each endpoint has an absolutely continuous distribution.
For every such square,
nh
Q 
+ mp
Q 
≥ a
(
1 − 
2R
L
)
2
for every partial coloring,
mp
Q 
≥ b
(
1 − 
2R
L
)
2
for every full coloring.
(2)
To see this, rotate F uniformly about the origin and then translate by an independent uniform
vector in the concentric square parallel to Q of side L − 2R. The copy lies in Q. Count each
uncolored vertex and each edge whose endpoints have the same nonzero label. The total is at
least a, since deleting the counted vertices and one endpoint of each counted edge leaves a proper
six-coloring. The minimum count on F is exactly a, attained by leaving a smallest deletion set
uncolored and properly coloring the remainder. For a full coloring the edge count alone is at
least b.
For a fixed rotation, each vertex is uniform on a subsquare of Q of area (L − 2R)
2
. Enlarging
the domain of integration to Q bounds its probability of being uncolored by L
2
h
Q
/(L − 2R)
2
.
Orient each edge once and make the same enlargement for its initial point, retaining the condition
that the other endpoint lie in Q. Averaging over the rotation now gives a uniform direction, so
the probability that this edge is counted is at most L
2
p
Q
/(L − 2R)
2
. Summing proves (2).
Consequently p
Q 
≥ b/m − o(1) for full six-colorings, while h
Q 
≥ a/n − o(1) for proper partial
six-colorings. As L → ∞ the errors tend to zero uniformly in the coloring and in the location and
orientation of Q. The total measure of monochromatic unit edges in Theorem 1.1 is therefore
infinite, since pairs with both endpoints in Q alone contribute L
2
p
Q
.
In every weak measurable seven-coloring each color occupies at least the fraction (a/n)(1 −
2R/L)
2 
of every such square. Indeed, erasing that color gives p
Q 
= 0 since almost every unit edge
originally had distinct endpoint colors. Even without measurability, in every proper seven-coloring
each color occurs at least a times on every congruent copy of F , by the same deletion argument.
For a measurable coloring we can pass from the average over directions to a statement about
a whole arc of directions. This gives the exact measurable answer in Payne’s example from
Section 1.1.
Corollary 4.2. Let D be any dense subset of the unit circle. The graph on R
2 
with edges
{x, x + u} for u ∈ D has measurable chromatic number seven. For D = S
1 
∩ Q
2 
its unrestricted
chromatic number is two.
Proof. Fix a square Q of side L > 2R. Given a full measurable six-coloring, let f
i 
be the indicator
of color i inside Q, extended by zero off Q. The function
u 7 −→ 
1
L
2
6
∑
i=1
∫
R
2
f
i
(x)f
i
(x + u) dx

4 A finite obstruction and density bounds 11
is continuous since the f
i 
are bounded and translations are continuous in L
1
. Its average on the
unit circle is p
Q 
> 0 by (2). It is therefore positive throughout some open arc, which meets D.
The Borel tiling supplies the upper bound.
For Payne’s rational example [38, Propositions 1 and 2], density follows by taking rational
z in the parametrization ((1 − z
2
)/(1 + z
2
), 2z/(1 + z
2
)). Let A be the ring of rationals with
odd denominator. Write a rational unit vector as (r/s, t/s) in lowest common terms. Since
r
2 
+ t
2 
= s
2
, reduction modulo four shows that s is odd and exactly one of r, t is odd. Thus
every edge stays in a coset of A
2
. Choose an origin in each coset and color by the sum of the
two coordinates relative to that origin, reduced modulo two. This reduction is well defined since
every odd denominator reduces to one. Every edge changes the sum by one modulo two.

12 The chromatic number of the plane
Contents
1 The unit-distance problem 1
2 How the proof works 3
3 The seven-color tiling 8
4 A finite obstruction and density bounds 9
I A closed cover and its local geometry 14
5 From measurable colorings to regular covers 14
6 Local geometry of a six-color cover 19
7 Opposite beams and the geometry of interfaces 26
8 Certifying exclusions by monadic SAT 33
9 The Fan encoding of local geometry 36
10 Excluding multiplicity six by angular propagation 46
II Cyclic junctions and angular observations 57
11 Parity and the blocker graphs at multiplicities four and five 57
12 Crowns and their sectors 64
13 Pipes and simultaneous angular interpolation 72
14 Squares and the static reduction 77
15 Unit neighbors and complementary live triples 85
III Simultaneous refinement of the angular data 89
16 The Book of square, pair and ray tables 89
17 Trajectories and bounded occurrences at a crown 94
18 Worlds and the enumeration of crown profiles 101
19 Rhythm and reachability along cyclic walks 105
20 Sheets for the angular data of a crown 108
21 The Band invariant for nodes and active edges 113
22 Consistency tests on a single active edge 118
23 Combining performances in a Sweep 121
24 Squares as paths and cycles of constraints 125
25 A common sweep at the four corners of a square 129
26 Visibility and distances between crowns 133
27 The Band Theorem and exclusion of fivefold points 139

Contents 13
IV Chains and bodies of constant width 141
28 Narrow arcs and chains of knots 141
29 The signs along a chain 150
30 Wheels and their label cycles 157
31 Paired triangles and the arrangement of shapes 160
V From the cover to a plane map 168
32 Surgery on color components 168
33 Synchronizing comparisons outside a sanctuary 175
34 A plane carrying the post-surgery palettes 181
35 Sampling the carrier and comparing tiles 187
36 The skeleton of the sampled map 193
VI The obstruction from two holes 199
37 Pockets and holes at wheels and double roots 199
38 Circulation on the skeleton and the sea of one label 202
39 Response modes and the construction of two holes 207
40 Alternating contours around two holes 212
41 Lifting the other angle and integrating along an observer 216
42 The limiting frontier and the contradiction without a wheel-5 223
VII The obstruction from icosahedral transport 227
43 Voices on the truncated icosahedron 227
44 The orbit of an evaluation and positive curvature 233
A Reproducing the finite checks 240
B Index of terminology 243
References 246
Reading the proof. Parts I–V lead to a plane map. Parts VI and VII treat the absence
and presence of a wheel-5, respectively, and can be read independently of one another. The
computation ends in Section 29. Appendix A gives the dependencies of the finite checks. The
index in Appendix B links geometric terms and program names to their definitions.

14 The chromatic number of the plane
Part I
A closed cover and its local geometry
We pass from a coloring to a cover by closed sets. A set of the cover may contain a pair at
distance one, but we arrange that both endpoints of every such pair lie on its boundary. This
gives a test for excluding a color near a point x. If a connected piece of the color meets both
sides of the unit circle about x, the color is absent throughout a neighborhood of x. We combine
the topology of these crossings with the cyclic order of the colors along the circle. Expressing
the resulting rules as constraints on finite diagrams will let us exclude a point common to all six
closed sets.
5 From measurable colorings to regular covers
Our first goal is a closed cover of the plane on which we can use the geometry of every unit
circle. To reach it we start with a condition on almost every unit edge. Write σ for normalized
arc length on the unit circle S
1
. A weak measurable k-coloring is a Lebesgue measurable map
c : R
2 
→ {1, . . . , k} for which
c(x)̸ = c(x + u) for almost every (x, u) with respect to dx dσ(u).
We use the completed product measure. Changing the map on a plane null set affects only a null
set of edge parameters, by translation invariance and Fubini’s theorem.
Theorem 5.1 (Transfer of colorability [34, Definition 1.2 and Theorem 1.3]). For every positive
integer k, in ZFC, the existence of a proper k-coloring of the Euclidean plane with arbitrary color
classes is equivalent to the existence of a weak measurable k-coloring.
Definition 5.2. A regular cover with k colors is a closed cover (H
1
, . . . , H
k
) of R
2 
such that
H
i 
= int H
i
, int H
i 
∩ int H
j 
= ∅ (i̸ = j),
and no int H
i 
contains a pair at distance one. A probability law on covers or on fields on the
plane is stationary if it is invariant under translation by every vector in Z
2
.
Theorem 5.3 (Regular covers). For every positive integer k, the two conditions of Theorem 5.1
are also equivalent to the existence of a regular cover with k colors. Whenever they hold, there is
a stationary probability law on such covers.
One implication is immediate. The interiors in a regular cover have dense open union. Given
a finite set of points, a dense open set of translations puts all of them in this union, since each
point imposes one dense open condition. Reading the interior colors gives a proper coloring of
the finite set. The de Bruijn–Erdős compactness theorem [4] gives a proper coloring of the plane.
For the other implication we start from a weak measurable coloring. If we take the closed
supports of its classes, we still have to rule out overlaps of their interiors and unit pairs in any
one interior. The edge condition gives information only almost everywhere.
For each ball in a fixed basis, count how many supports meet it. We choose a stationary law
minimizing the expectation of a weighted sum of these counts. For each color we measure the
obstruction to reassigning a point to another color without enlarging any support. Minimality
forces this obstruction to be positive on a set of positive measure in every open ball meeting the
support of the color. Its circular average will be continuous in the center, allowing us to pass
from almost every circle to every circle.

5 From measurable colorings to regular covers 15
5.1 A compact space of fields
Assume a weak measurable coloring exists, so k ≥ 2. For a bounded Borel function g put
(Sg)(x) =
∫
S
1
g(x + u) dσ(u).
This operator respects almost-everywhere equality by Fubini’s theorem. Weak-star limits of
indicator functions need not be indicators. To obtain a compact space we allow the color at
each point to be a probability vector. Let F consist of the fields f = (f
1
, . . . , f
k
) in L
∞
(R
2
)
k
satisfying, almost everywhere,
f
i 
≥ 0,
k
∑
i=1
f
i 
= 1, f
i 
Sf
i 
= 0 (1 ≤ i ≤ k). (3)
The indicators of the measurable classes give such a field. For any field in F, almost every edge
has no coordinate positive at both endpoints, by nonnegativity and Tonelli’s theorem.
Lemma 5.4. The space F in the weak-star topology is compact and metrizable. It carries a
stationary probability law.
Proof. 
The simplex constraints are weak-star closed in a bounded ball, which is compact and
metrizable by Banach–Alaoglu and separability of L
1
(R
2
). To pass the product equations to
a limit we will prove strong local convergence of the averaged factor. The key is that S
2 
is
convolution with an L
1 
density. Indeed, the sum of two independent uniform unit vectors has
this distribution, and the map from the two angles to the sum has nonzero Jacobian except when
the vectors are parallel or antiparallel.
Suppose g
n 
are uniformly bounded real functions supported on a fixed ball and g
n 
→ 0
weak-star. Then S
2
g
n
(x) → 0 at every x by testing against the translated density. By symmetry
of σ and bounded convergence on the fixed ball,
∫
R
2
|Sg
n
|
2 
=
∫
R
2
g
n
S
2
g
n 
−→ 0.
On any given ball this applies to a weak-star convergent sequence minus its limit, cut off on the
ball enlarged by one. Hence the circular averages converge strongly in local L
2
. In each product
in (3) we may therefore pass to the limit against bounded compactly supported test functions,
first replacing the averaged factor by its limit and then using weak-star convergence.
Integer translations act continuously on F. Translate one fixed field by a uniformly chosen
lattice point of [−n, n]
2
. Any weak subsequential limit of the resulting probability laws is
stationary, since the relative size of the symmetric difference of these boxes with any fixed integer
translate tends to zero.
Closed sets and representatives. On closed subsets of the plane we use the compact
metrizable topology obtained by adjoining the point at infinity to every set and taking Hausdorff
distance in the one-point compactification. Thus K
n 
→ K exactly when every finite limit of
points from a subsequence belongs to K and each point of K is the limit of points x
n 
∈ K
n
chosen for all sufficiently large n. We use the product topology for tuples.
The Borel structure is generated by tests for meeting open sets. In particular the closed
essential support of a nonnegative field coordinate,
K
i 
=
{
x :
∫
B(x,δ)
f
i 
> 0 for all δ > 0
}
,

16 The chromatic number of the plane
depends measurably on the field, as we can test on rational open balls. Here and below rational
balls have rational center coordinates and rational radius. The operation K 7 → int K is Borel as
well. Its output meets an open set precisely when K contains a rational open ball in that set,
and containment can be tested on a countable dense subset of the ball.
To apply a single reassignment rule to random fields, we choose representatives jointly
measurable in the field and the point. Take limits of averages on balls of radii 1/n where these
give a simplex vector, using a fixed simplex vector otherwise. Differentiation gives representatives,
and at each radius the averages are Borel by L
1 
continuity of translated ball indicators. This
choice commutes with translations.
5.2 Minimizing the supports
The stationary laws on F form a compact set in the weak topology. Enumerate the rational
open balls of diameter less than one as B
1
, B
2
, . . .. Choose a stationary law minimizing the
expectation of
C(f ) =
k
∑
i=1
∑
n≥1
2
−n
1
{
∫
Bn
 
f
i
>0}
. (4)
Such a law exists because each test is open and the cost is bounded and lower semicontinuous. If
the supports decrease by inclusion and at least one inclusion is strict, the cost strictly decreases.
Indeed a ball from our basis detects a lost point of the old support.
To reassign a point to j we will require that the point already lie in the support of j and that
the mass of j average to zero on its unit circle. We measure the obstruction to using j by b
j 
,
and the least obstruction among the alternatives to i by e
i
. For a sample field put
b
j 
(x) = Sf
j 
(x) + min{1, dist(x, K
j 
)}, e
i
(x) = min
j̸ =i 
b
j 
(x). (5)
The distance to the empty set is +∞. Thus b
j 
= 0 exactly when both requirements hold. Almost
everywhere f
j 
> 0 implies b
j 
= 0 by (3). Thus e
i 
> 0 implies f
i 
= 1 almost everywhere, and in
particular 0 ≤ e
i 
≤ 2f
i 
almost everywhere.
Lemma 5.5. Under the minimizing law, almost surely the essential support of e
i 
is K
i 
for every
i.
Proof. The inclusion in K
i 
follows from the bound by 2f
i
. If equality fails with positive probability,
fix i and B = B
n 
for which
B ∩ K
i
̸
 
= ∅, e
i 
= 0 almost everywhere on B
hold together with positive probability. On this event reassign almost every point of B to the
least j̸ = i with b
j 
= 0, putting the entire mass there on j. Leave the field unchanged on the
null set where there is no such j. No support grows, and K
i 
loses its intersection with B. No
unit edge has both endpoints in B. For almost every edge with one changed endpoint, the
other endpoint has zero mass in the newly assigned coordinate. This follows by integrating the
condition Sf
j 
= 0 over the region assigned to j.
To preserve stationarity choose independently a uniform coset of 3Z
2 
in Z
2
. At each site z of
that coset test the original field in the frame translated to z, applying the rule in z + B whenever
its event holds. The balls are mutually farther than one, so the edge verification still applies.
These simultaneous changes are measurable by the preceding choices of representatives and tests.
The output law is stationary, since translation acts on the input field and permutes the cosets.
With positive probability the coset contains zero and the event holds there. The cost can only
decrease, and the decrease is strict on this event. This contradicts minimality.

5 From measurable colorings to regular covers 17
5.3 Continuous averages and the closed cover
The field equation gives Sf
i 
= 0 almost everywhere on {f
i 
> 0}. Replacing f
i 
by e
i 
preserves
the essential support and brings in a circular average of each competing field. Averaging once
more will give a continuous function vanishing throughout K
i
.
Lemma 5.6. With the chosen Borel representatives in (5), Se
i 
is continuous on the plane and
vanishes on K
i
.
Proof. For every x the L
1
(dσ(u)) distance between Sf
j 
(x + h + u) and Sf
j 
(x + u) is bounded by
S
2
∣
∣
f
j 
( · + h) − f
j
∣
∣
(x).
This tends to zero with h. Truncate the two-step density at a large height. The bounded part
gives convergence by local L
1 
translation continuity on the ball of radius two about x, and the
remaining error is uniformly bounded by the tail mass times a fixed constant. The truncated
distance functions in (5) are Lipschitz, and the change of a finite minimum is at most the largest
change of its entries. This proves continuity of Se
i
. Finally 0 ≤ Se
i 
≤ 2Sf
i 
almost everywhere,
so f
i
Se
i 
= 0 almost everywhere. A continuous nonnegative function with this property vanishes
on the essential support of f
i
.
Completion of the proof of Theorem 5.3. Take a field with the support equalities of Lemma 5.5.
Put U
i 
= int K
i
. There is no unit pair between U
i 
and K
i
. Indeed, if y ∈ K
i 
and y + u ∈ U
i
with |u| = 1, then S1
U
i 
is bounded below by a positive constant near y, since a whole interval of
directions still enters U
i 
from all sufficiently close centers. By the support equality, symmetry
and Tonelli’s theorem this gives
0 <
∫
R
2
e
i 
S1
U
i 
=
∫
U
i
Se
i 
= 0,
where the last equality is Lemma 5.6.
By Fubini, b
i 
= 0 almost everywhere in U
i
, since f
i 
vanishes almost everywhere off K
i 
and
every unit circle centered in U
i 
misses K
i
. Hence e
j 
= 0 almost everywhere there for j̸ = i, and
the support equality excludes K
j 
from U
i
. The sets K
i 
cover the plane by the simplex constraint,
so the U
i 
have dense union. Thus
H
i 
= 
U
i
give a closed cover, and int H
i 
= U
i 
since H
i 
⊆ K
i
. All required properties follow. The
construction is measurable and commutes with translations, giving the stationary law.
5.4 Persistence and recurrence
The minimizing law has given us a regular cover. We now choose a new law so that we can
rule out a configuration by showing how to erase it with arbitrarily small changes in a bounded
region. A closed event in the space of regular covers is local if it is determined by the restrictions
of the closed sets to a fixed compact set. A change supported in a set B means agreement of the
old and new covers off B.
Proposition 5.7 (Persistence Principle). Suppose regular covers with k colors exist. For any
countable list of local closed events there is a stationary law on regular covers with the following
property almost surely. For each listed event holding at the sampled cover and each bounded set
B, there is a neighborhood of the cover in which the event continues to hold for every regular
cover obtained by a change supported in B.

18 The chromatic number of the plane
Proof. Choosing a law. The space of regular covers is Polish in the indicated subspace topology.
Covering is closed. Among covers put V
i 
= R
2 
\ 
⋃
j̸ =i 
H
j 
. Requiring H
i 
= V
i 
says that every
rational open ball hit by H
i 
is hit by V
i
. Both hitting tests are open, the second because any
fixed witness stays outside the other closed sets. The countable list of implications therefore
defines a G
δ
. These conditions are equivalent to regular closedness and disjoint interiors. Indeed
V
i 
⊆ int H
i
, and if H
j 
= V
j 
for all j, no point of int H
i 
can belong to another H
j 
. Conversely,
disjoint interiors and regular closedness give the same exclusion. Thus V
i 
= int H
i
. Finally the
condition that V
i 
contain no unit pair is closed, since a pair of witnesses to failure remains in V
i
under small changes.
The space of probability laws on a Polish space is Polish in the weak topology [23, Theo-
rem 17.23]. Stationarity is closed, and Theorem 5.3 gives nonemptiness. For a closed event its
probability is an upper semicontinuous function of the law. By the Baire category theorem there
is a stationary law μ at which all the listed probabilities are continuous on the space of stationary
laws.
Removing an event while preserving stationarity. If small local changes could erase one of
these events on a set of positive probability, we could approximate μ by stationary laws under
which its probability drops by a fixed amount. Fix one listed event A and a closed ball B about
zero of integer radius. Suppose with positive probability the sampled cover H lies in A and
admits a sequence of regular covers H
n 
/∈ A converging to H and agreeing with H off B. We may
select such a sequence measurably for the completed law. Indeed the relation on (H, (H
n
)
n≥1
) is
Borel, since agreement on the open exterior can be tested by hits on a countable basis there.
Its projection is universally measurable and the Jankov–von Neumann Selection Theorem gives
a universally measurable selector [23, Theorems 18.1 and 21.10]. Off the projection take the
constant sequence H
n 
= H.
As in Lemma 5.5, choose an independent uniform coset of LZ
2 
in Z
2 
for a sufficiently large
integer L. At each site z of this coset apply the selector to the original cover H − z and translate
the selected covers back by z. Choose L so that the translated balls are mutually farther than
one, and every ball indexed by a nonzero vector of LZ
2 
misses the compact set determining A.
For each n patch the selected nth changes into the original cover. The result 
˜
H
n 
is locally a
regular cover, including at the boundaries of the balls, because each selected cover agrees with
the original one on its open exterior. If an endpoint of a unit edge belongs to one ball, both
endpoints have neighborhoods disjoint from all the other balls. On both neighborhoods the
patch agrees with that one selected cover. If neither endpoint belongs to any ball, both have
unchanged neighborhoods by local finiteness. Thus interior properness holds globally.
The patching is measurable and 
˜
H
n 
→ H 
almost surely. Indeed every point has a fixed open
neighborhood meeting at most one ball, on which we use a single convergent sequence of covers.
A countable basis of such neighborhoods suffices for the hitting tests and the two criteria for
closed-set convergence. The laws of 
˜
H
n 
are stationary by the uniform coset choice.
Closedness gives lim sup
n 
1
A
( 
˜
H
n
) ≤ 1
A
(H). The inequality is strict on the positive-probability
event that the coset contains zero and the indicated sequence exists there, since changes in
the other balls do not affect A. Reverse Fatou gives lim sup
n 
P( 
˜
H
n 
∈ A) < μ(A), contradicting
continuity at μ. Taking the countably many events and integer radii simultaneously proves the
proposition.
For each closed rational ball and each subset of the colors we include two kinds of events in
the list. The first requires a point in the ball in all the specified colors. The second requires a
closed circular arc in the ball in all those colors, of prescribed positive integer radius and angular
length at least q radians for a prescribed rational 0 < q < 2π. We can trim a witnessing arc to

6 Local geometry of a six-color cover 19
length exactly q. Its initial direction ranges over the unit circle and its center over a bounded
closed disk determined by the ball and radius. Both kinds of events are therefore closed by
compactness of the witness parameters. We include also the countable local closed tests specified
in Sections 12 and 33.
Finally, we may ask for recurrence under each integer vector v. For almost every H there are
integers n
j 
→ ∞ such that H − n
j 
v → H, with translation understood coordinatewise. Apply
Poincaré recurrence [46, Section 1.4] to a countable basis and every v ∈ Z
2
. With this law
fixed, specify any countable family of events measurable for its completion, including those of
Section 31. Applying recurrence also to this family, we may restrict to a set of full probability
where persistence and the stated topological recurrence hold and each cover returns infinitely
often to every specified event containing it, under each integer translation.
6 Local geometry of a six-color cover
Suppose from now on that six colors suffice. Fix a regular cover (H
a
)
6
a=1 
with the persistence
and recurrence properties of Section 5. Unless we explicitly perturb the cover, all our arguments
take place in this one cover.
We compare two graphs on the colors meeting at a point x. The interface graph joins colors
that share nontrivial connected compact sets arbitrarily near x. The graph of live pairs joins
colors when all the other colors together cover the unit circle about x. We will show that the first
graph is a connected spanning subgraph of the second and that the second has no cut vertex.
This lets us constrain interfaces by the geometry of the circle without assuming any smoothness
of the interfaces.
6.1 Palettes and straddling
Write
M (x) = M
x 
= {a : x ∈ H
a
}, m(x) = |M (x)|, S(x) = {y : |x − y| = 1}.
We call M (x) the palette at x and m(x) its multiplicity. A color in the palette is present at x.
Palettes are upper semicontinuous in the following sense. All points y sufficiently near x have
M (y) ⊆ M (x), by closedness and finiteness of the colors. We will use this frequently. A point is
in the interior of color a precisely when its palette is {a}. These interiors have dense open union.
A color can contain a unit pair on its boundary. Connected sets limit the ways this can
happen, as in the connected-set exclusion of Sokolov and Voronov [41] and its use in [34].
Lemma 6.1 (Straddle Rule). An interior point of a has no point of H
a 
at unit distance. If
the distances from a point y to a connected subset of H
a 
straddle one, meaning that they take
values strictly above and strictly below one, then y /∈ H
a
. In particular this exclusion holds if
S(y) crosses an arc of color a transversely in its relative interior.
Every component of H
a 
is compact of diameter at most one. Between two components the
distances are either all at most one or all at least one.
Proof. Given a unit pair in H
a 
with one endpoint interior, translate both endpoints by a common
small vector that puts the second in the interior while keeping the first there. This contradicts
regularity. When the strict inequalities for a straddle hold, they persist in a neighborhood of
y. By connectedness every point of the neighborhood has distance one to some point of the
connected set. Thus the neighborhood misses the interior of a, and y misses its closure.

20 The chromatic number of the plane
Distances within a component are at most one, since zero is attained from each of its points.
Components are closed, hence compact. Suppose two components contain respective points p, p
′
and q, q
′ 
with |p − q| < 1 < |p
′ 
− q
′
|. Straddling from p would be impossible, so |p − q
′
| ≤ 1. The
same reasoning from q
′ 
gives |p − q
′
| ≥ 1. Thus |p − q
′
| = 1 and likewise |p
′ 
− q| = 1. The same
argument applies when the four points are varied independently in small relative neighborhoods.
Neither component is a singleton, again by straddling. Every nonempty relatively open subset
of either component is then infinite. We would have two infinite sets at all cross distances one,
although two distinct centers have at most two common unit neighbors.
6.2 Dust and live subsets
To prove connectivity of the interface graph, we need to know that intersections too small to
give edges cannot separate an open ball. A relatively closed set in an open region is dust there if
it contains no nontrivial continuum, that is, no compact connected set of positive diameter. We
will use two facts about dust. The condition is local and is preserved by finite unions. Also, dust
cannot disconnect a connected open region of the plane.
For the first fact, every nonempty relatively open piece of a nontrivial continuum contains
a nontrivial continuum. Indeed take a point in the piece and intersect the continuum with a
small closed ball about that point, chosen inside the piece in the relative topology and missing
some point of the continuum. The component containing the center meets the sphere by the
Boundary Bumping Theorem [31, Theorem 5.6]. This proves locality, and the Baire category
theorem applied on the continuum gives the finite union assertion.
For the second fact, it suffices to treat an open disk, since any two points of the open region
can be joined by a chain of overlapping open disks and every overlap meets the complement
of the dust. Identify an open disk with the plane and adjoin infinity to its closed dust. This
compact set is still dust, since a nontrivial continuum in it would have a nontrivial subcontinuum
away from infinity. Its components are points. Components in a compact Hausdorff space equal
quasicomponents, so this compact set has a basis of sets both closed and open, called clopen
sets. Hence every finite open cover has a disjoint clopen refinement, and its positive-degree Čech
cohomology vanishes. Alexander duality for compact subsets of the sphere [18, pp. 256–257]
gives connected complement.
Connected regions. It follows that the colors used in any connected open region form a
connected graph if we join two whenever their common locus in the region is not dust. Indeed, if
a partition into two nonempty groups had only dust intersections across it, the union of those
intersections would be dust. Its removal would separate the region into two nonempty relatively
closed parts. Each part contains interior points, by regular closedness.
Definition 6.2. At x call P ⊆ M (x) live if the colors outside P cover S(x). Equivalently, there
is no y ∈ S(x) with M (y) ⊆ P . The graph of live pairs on M (x) joins a and b when {a, b} is live.
For a fixed set of colors P , liveness is closed as a condition on x. Indeed membership of x in
every color of P is closed, and for each fixed unit vector u the condition that x + u have a color
outside P is closed. At a fixed point the live sets form a simplicial complex since subsets of live
sets are live. The next observation relates this complex to the common loci of the colors.
Lemma 6.3 (Dust Rule). If P ⊆ M (x) is not live, then 
⋂
a∈P 
H
a 
is dust in some neighborhood
of x.

6 Local geometry of a six-color cover 21
Proof. A witness y ∈ S(x) with M (y) ⊆ P has an open neighborhood using only colors of P . For
every p close enough to x, the circle S(p) meets this neighborhood in an open arc. If a continuum
in the common locus near x contains distinct p, q, choose a point of that arc off S(q). Perturb it
within the neighborhood across S(p) to make its distances to p, q straddle one. Lemma 6.1 then
excludes every color of P there.
Write E = E
x 
for the interface graph on M (x). Its edges are the pairs ab for which H
a 
∩ H
b
is not dust in any neighborhood of x. Here and below we often write ab for the unordered pair
{a, b}.
Lemma 6.4. The interface graph is a connected spanning subgraph of the graph of live pairs. In
particular a palette of multiplicity two is live.
Proof. Take a ball about x so small that only colors of M (x) occur and every nonedge intersection
is dust there. This is possible since there are finitely many pairs. The connected-region observation
gives connectedness, and the Dust Rule gives liveness.
Lemma 6.5 (Fourfold dust). The set of points of multiplicity at least four is dust.
Proof. 
Otherwise, by the finite union property, some nontrivial continuum lies in four fixed colors.
Take two close distinct points of this continuum and put them at (±d/2, 0) by an isometry,
with 0 < d < 1. From (cos θ, sin θ) their distances straddle one whenever cos θ > d/4. This
gives an arc of angular length greater than 120
◦ 
on which only the two remaining colors can
occur. Each point on the arc has another point of the arc at unit distance, by moving 60
◦ 
in a
suitable direction. A two-color palette would therefore fail to be live, contrary to Lemma 6.4.
The arc has singleton palettes throughout. They are locally constant, hence constant on the arc,
contradicting interior properness.
6.3 Perturbations, strokes and contacts
A stroke of color c is a circle S(y) with y interior to c. It misses H
c 
by the Straddle Rule, so a
sufficiently small open tube about it also misses H
c
. A point in the interior of another color can
be reassigned to c without conflicting with the old c-interior precisely when it lies on no such
stroke.
Here is the convention for making these changes on open patches. Any locally constant proper
coloring of a dense open set gives a regular cover by taking the closures of its color classes.
Indeed the classes are open, and no point of the dense open set lies in the closure of a different
class. Thus the new interiors are disjoint. If two points of a new interior were at unit distance,
a common small translation into the dense open set, staying in that interior, would contradict
properness there.
In particular we can work on the old union of interiors with the boundary of an open patch
removed. If the patch has diameter less than one, no pair of changed points can conflict. If
the changes are all to c and the patches shrink into arbitrarily small neighborhoods of a fixed
compact subset of H
c
, the new covers converge to the old one. The old H
c 
is retained by density,
and every limit of added points belongs to H
c
. The other colors can only shrink, and each of
their old interior points survives eventually. These interior points are dense in their closed colors.
We first use such a change to try to remove a common point of several colors. If all but one of
the colors meet only in dust, we can place the patch boundary so that the common point cannot
reappear there. Persistence will then force a stroke obstructing the change.

22 The chromatic number of the plane
Lemma 6.6 (Stroke Rule). Suppose c ∈ M (x) and the common locus of all colors in M (x) \ {c}
is dust near x. For each d ∈ M (x) \ {c} there are d-interior points arbitrarily near x lying on
strokes of c.
Proof. Fix d for which the conclusion fails. Take a closed rational ball B with x in its interior,
inside an open ball of diameter less than one where the dust hypothesis holds and no stroke of c
meets the d-interior. Write
D = B ∩ 
⋂
a∈M (x)\{c}
H
a
, F = D ∩ H
c
.
Choose an arbitrarily thin open neighborhood U of F in the larger ball with ∂U ∩ D = ∅.
Indeed D is compact dust, so a finite union of relatively clopen pieces of D can enclose F in any
prescribed neighborhood. Thicken this union slightly, staying away from the remaining compact
part of D.
Recolor the d-interior in U by c under the convention above. The absence of a stroke ensures
properness. Now U has no d, and off U the cover is unchanged. On ∂U ∩ B at least one color
of M (x) \ {c} was already absent, and none of those colors grew. Thus B no longer contains a
point in all the original colors of M (x). The changes converge to the original cover and have
bounded support, contradicting Proposition 5.7.
A color c has a contact at x with y if c ∈ M (x) ∩ M (y) and |x − y| = 1. The point x is hard
if every color at x has a contact there.
Lemma 6.7. If M (x) is not live, then x is hard.
Proof. Singleton palettes are live by the Straddle Rule. If c ∈ M (x) has no contact at x, any
witness to failure of liveness of M (x) also witnesses that M (x) \ {c} is not live. By the Dust
Rule and the Stroke Rule, strokes of c then pass arbitrarily near x. A convergent subsequence of
their centers gives a contact of c at x, a contradiction.
6.4 Regular arcs and radial contacts
On any circle call a point regular if the palette is locally constant along the circle there. The
regular points form a dense open set, since the relative boundaries of the finitely many closed
colors on the circle are nowhere dense. We call the constant palette on such an open arc a regular
reading.
An arc shared by several colors gives a second way to force contacts. Here we can let the
colors meet on the patch boundary, provided that the boundary itself contains no circular arc.
Lemma 6.8. On a circle of positive integer radius, each regular point of multiplicity at least two
is hard. Every contact at such a point is radial with respect to the circle.
Proof. 
If c at a regular point y has no contact there, compactness of S(y) and closedness of H
c
imply that S(z) misses H
c 
for all z near y. Choose a closed rational ball B around y in such a
neighborhood of diameter less than one. Inside B there is a closed subarc of positive length in c
and a second color d. Fix a positive rational lower bound for its angular length.
Fill an arbitrarily thin polygonal neighborhood of B ∩ H
c 
by c, within the chosen safe
neighborhood. We may use a finite union of open squares, omitting its boundary and then taking
closures as above. The changes are proper and tend to the original cover. Within B the overlap
of c with d is now confined to finitely many line segments, which contain no nontrivial circular

6 Local geometry of a six-color cover 23
arc. This destroys the corresponding closed arc event in Proposition 5.7. Thus the point is hard.
For radiality, a nonradial contact would put the unit circle about the other endpoint transversely
across the regular arc, violating the Straddle Rule.
On a unit circle centered at x, radial contact at x + u can be with x or with x + 2u. An open
arc of outward contacts would propagate to circles of arbitrarily large integer radius. Recurrence
would then bring the expanding arcs back as whole lines through x.
Lemma 6.9 (No Burst). There is no open interval I of unit directions such that, for every
u ∈ I, the points x + u and x + 2u share a color.
Proof. Suppose such an interval exists. We prove by induction that x + nu and x + (n − 1)u
share a color for every n ≥ 2 and u ∈ I. At stage n the outer point has multiplicity at least
two, by the Straddle Rule. On a dense open set of directions in I the points on both circles are
regular. Fix such a direction u.
Some color at x + nu is absent at x + (n − 1)u. Indeed, take a short regular arc about the
latter point. The point x + (n − ϵ)u is at distance less than one from the middle of the arc, and
at distance greater than one from a fixed other point of the arc for all small ϵ > 0. Thus all
colors of the inner reading are excluded at x + (n − ϵ)u by straddling. The nonempty palette at
this point is contained in that of x + nu for small ϵ, which proves the assertion.
By Lemma 6.8 the color absent from the inner reading must have a radial contact, necessarily
at x + (n + 1)u. The condition of sharing some color is closed in u, so this gives the induction
step on all of I.
Take a rational unit vector u ∈ I and q ∈ N with qu ∈ Z
2
. By recurrence there are positive
multiples n of q tending to infinity along which the cover translated by −nu converges to the
original cover. For a fixed real t, let R
α 
denote rotation by α radians. In these translated covers
the points
x + nR
t/n
u − nu −→ x + tR
π/2
u
have multiplicity at least two for all sufficiently large n. Closed-set convergence and finiteness of
the colors give multiplicity at least two on the limiting line. Rational unit directions are dense
in I, so the closed locus of multiplicity at least two contains an open sector. This contradicts
density of the singleton palettes.
Lemma 6.10 (Clean Arc Rule). Every regular reading on S(x) is either a singleton outside
M (x) or a pair or triple contained in M (x). We call a reading of the second kind a blocker at x.
Proof. A singleton is outside M (x) by the Straddle Rule. Lemma 6.5 bounds the size of a regular
reading by three. For a reading of size at least two, each color must have a radial contact at
every point of the regular arc by Lemma 6.8. A color absent at the center would give outward
contacts throughout the arc, contrary to Lemma 6.9.
Write G = G
x 
for the family of regular readings on S(x). A subset of M (x) is live exactly
when it contains no blocker. Indeed, if some palette on the circle is contained in the subset, so
are all palettes sufficiently near it on the circle. One can therefore take a regular witness and
apply the Clean Arc Rule. In particular, the missing edges of the graph of live pairs are exactly
the pair blockers.
At two points on S(x) separated by 60
◦
, the palettes are disjoint if even one point is regular,
since the unit circle about the other crosses its regular arc transversely. Thus m(x) ≥ 5 forces a
blocker. Otherwise two regular readings 60
◦ 
apart, which exist by density and openness, would
need two distinct colors outside M (x).

24 The chromatic number of the plane
A beam at x is a narrow open sector of positive radius with vertex x omitted. We specify its
direction by its bisector.
Lemma 6.11 (Exclusion by beams). For a regular reading at x + u on S(x), two sufficiently
short and narrow beams at x in the directions perpendicular to u exclude all colors of the reading.
At a hard point, two opposite beams together use at least two colors.
Proof. Choose directions u
−
, u
+ 
on either side of u in the regular arc. For unit v close to either
perpendicular, the two inner products v · u
± 
have opposite signs and are bounded away from
zero. Since
|tv − u
±
|
2 
= 1 − 2t v · u
± 
+ t
2
,
the arc straddles one from x + tv for all sufficiently small t > 0. This proves the exclusion. If two
opposite beams at a hard point used only c, then c would be present at the vertex by closedness.
Take a contact of c there and choose opposite rays in the beams not perpendicular to the contact
direction. The two rays, with the vertex, give a connected set in c whose distances to the contact
point straddle one, a contradiction.
Corollary 6.12. Every blocker at x leaves at least two other colors in M (x). In particular, if
m(x) ≤ 3, the full palette is live.
Proof. A blocker makes M (x) nonlive and hence x hard by Lemma 6.7. Apply Lemma 6.11
inside a neighborhood using only M (x).
6.5 Cut vertices and the graph of live pairs
A cut vertex of the interface graph separates colors whose common loci may still meet at x.
Strokes of the separating color force two circular arcs through x and determine their common
tangent. We then use the restrictions from blockers to show that such a separation cannot survive
in the larger graph of live pairs.
Lemma 6.13 (Articulation Lemma). If c is a cut vertex of E
x
, deleting c gives exactly two
components, called branches. There are exactly two contacts of c at x, antipodal on S(x). The
branches can be matched to the contacts so that the union of the colors of each branch covers an
open unit circular arc through x centered at its contact.
Proof. Take an open ball about x of radius less than one using only M (x) and in which all
nonedge intersections of E
x 
are dust. Since the radius is less than one, the portion of any stroke
of c in the ball, when nonempty, is a single open arc. It lies in a connected open subset of the
ball avoiding c, for instance the component of the complement of H
c 
there containing the portion.
By the connected-region observation in Section 6.2, the colors of this open subset are connected
in E
x 
and thus belong to one branch. This holds for the whole palette at every point of the
stroke portion.
The common locus of all colors in M (x) \ {c} is dust near x, since it is contained in the
intersection of colors from two different branches. By the Stroke Rule each branch therefore
occurs on strokes passing arbitrarily near x. For each branch take such a sequence and pass to a
limit of its centers. The limit is a contact of c at x. An open arc through x on its unit circle,
taken inside the ball, is covered by the branch. Indeed each point of the arc is approximated by
points of the strokes in the ball and the union of the colors in a branch is closed. Conversely
every contact of c arises with some branch, by approximating the contact point by c-interior
centers and passing to a subsequence with fixed branch.

6 Local geometry of a six-color cover 25
Distinct branches cannot give the same center, since an entire arc would lie in their intersection,
a finite union of dust sets. If their centers were not antipodal the two circles would cross
transversely at x. The approximating strokes would then intersect in the ball, impossible since
their palettes lie in disjoint branches. Thus the contact centers of any two different branches
are antipodal. There are at least two branches, so this forces exactly two, each with a unique
center.
Corollary 6.14. Suppose m(x) ≥ 3. A color with contacts in nonparallel directions at x, in
particular any color in a blocker there, is neither a cut vertex nor a leaf of E
x
.
Proof. The Articulation Lemma excludes a cut vertex. The neighbor of a leaf would be a cut
vertex, and the leaf alone would form a branch. Hence the leaf color would cover an arc through
x, allowing contacts only normal to it by straddling. A blocker supplies a whole arc of contact
directions for each of its colors.
Lemma 6.15 (Pair Separation). Suppose the blocker ab at x is read on a regular arc of S(x).
There is an open interval of unoriented line directions about the tangent direction at the arc
midpoint such that no two distinct points sufficiently close to x, one in H
a 
and one in H
b
, have
their joining line in this interval.
Proof. 
A neighborhood of the midpoint uses only a, b. For distinct points p, q near x the
intersections of their unit circles are
p + q
2 
±
√
1 − 
|p − q|
2
4 
v, v ⊥ (p − q), |v| = 1.
If the joining line is sufficiently close to the indicated tangent direction, one intersection is in
that neighborhood. For fixed distinct p ∈ H
a
, q ∈ H
b
, approximate the centers by interior points
of their respective colors, keeping the intersection in the neighborhood. The resulting two strokes
exclude both a and b at the intersection, a contradiction.
Lemma 6.16 (Live Graph Lemma). The graph on M (x) joining the live pairs is connected and
has no cut vertex.
Proof. This graph contains the connected graph E
x
. A cut vertex c would also be one for E
x
.
Let P, Q be the two branches from Lemma 6.13, with P the smaller, so that |P | ≤ 2 since there
are at most six colors. Every pair across the branches must be nonlive, since even one live cross
pair would connect the branches after deletion of c. Thus every cross pair is a blocker by the
characterization of liveness following the Clean Arc Rule.
Take the common tangent of the two branch arcs as horizontal, with x the origin. For each
cross pair choose a nonempty open subinterval of the forbidden joining directions of Lemma 6.15
whose closure avoids the horizontal. This is possible even if the original interval is centered on
the horizontal. As there are finitely many pairs, the exclusions all hold in a single neighborhood
of the origin.
There are points z
j 
on the vertical axis, distinct from the origin and tending to it, whose
palettes lie in Q. Indeed take the approximating strokes for the Q arc in the Articulation
Lemma. They cross the vertical axis near the origin by transversality, and none contains the
origin since c is present there. After taking a subsequence and choosing the vertical orientation,
write z
j 
= (0, δ
j 
) with δ
j 
> 0 and fix a color q ∈ Q at all z
j 
.
Dilate by 1/δ
j 
. In these coordinates z
j 
becomes (0, 1) and the two branch arcs become graphs
converging in C
1 
on each bounded horizontal interval to the horizontal axis. Indeed the two

26 The chromatic number of the plane
x
(0, 1) in q
Q
P
p excluded
x
w
p
′ 
throughout
Q
P
Figure 3: The two projections in the Live Graph Lemma, with the gap between the branch arcs
exaggerated. The argument is independent of which branch is uppermost. On the left the forbidden
directions for pq exclude p from the bold subarc of the P arc. The right panel shows the case P = {p, p
′
},
|Q| = 3. Color p
′ 
covers the bold subarc. Each arrow uses a forbidden direction for p
′
q
′ 
to exclude one
q
′ 
∈ Q at w.
graph functions near zero before dilation are ±(1 − 
√
1 − t
2
). For each fixed bounded part of the
new coordinates we may use the pair exclusions for all large j. We first project from (0, 1) to
force one color of P to cover a subarc of fixed horizontal extent. As the gap between the arcs
shrinks, we can then project from a point of the Q arc into this subarc in any fixed nonhorizontal
direction (Figure 3).
Fix p ∈ P . The lines through (0, 1) in the forbidden interval for pq meet the horizontal axis in
an open interval. Choose a nondegenerate compact subinterval I of it avoiding zero. For all large
j, every point of the P arc with horizontal coordinate in I joins (0, 1) in one of these forbidden
directions, by uniform convergence. Hence p is absent throughout that subarc. It follows that P
must have a second color p
′ 
and this color covers the whole subarc.
Fix a horizontal coordinate interior to I and let w be the point of the rescaled Q arc there.
For each q
′ 
∈ Q choose a fixed nonhorizontal forbidden direction for p
′
q
′
. The line through w in
this direction meets the P arc at a coordinate in I for all large j. Indeed the limiting intersection
with the horizontal axis is transverse and its coordinate is interior to I. The two points are
distinct, since the arcs have only the origin in common and 0 /∈ I. Thus q
′ 
cannot occur at w.
These exclusions hold simultaneously since Q is finite, contradicting coverage of the Q arc by its
branch.
7 Opposite beams and the geometry of interfaces
A blocker on the unit circle about x excludes all its colors from two opposite beams at x. Suppose
these beams together use just two colors. We will see that any interface between those colors
near S(x) must follow the circle itself. At a point of multiplicity six this constrains which pairs
can occupy opposite beams, since the other interfaces must still connect the colors on either
side of the circle. These restrictions enter the local model of Section 9 and the exclusion of
multiplicity six in Section 10.
7.1 Tangent directions and binary beams
For a ∈ M
x
, a tangent of a at x is a limit of (z − x)/|z − x| as z ∈ H
a 
\ {x} tends to x. These
directions form a nonempty closed subset of the unit circle, since H
a 
is the closure of its interior.
We call a tame at x if they lie in a closed semicircle.

7 Opposite beams and the geometry of interfaces 27
The points z here may come from many different components. Restricting z to the component
of H
a 
through x gives the closed set of through tangents. We call a through at x if it has a
through tangent, equivalently if this component is nontrivial. We call it solid there if it has two
noncollinear through tangents. If a has a contact with y at x, then its through tangents at x lie
in a closed semicircle. Indeed, the distances from the component to y all lie weakly on one side
of 1 by Lemma 6.1. Taking first-order terms gives the same weak sign for the projections of all
through tangents on x − y.
Lemma 7.1 (One-sided taming). Let y ∈ S(x) and a ∈ M
x 
∩ M
y
. If a through tangent of a at y
is transverse to S(x), then a is tame at x.
Proof. 
There is a point p in the component of H
a 
through y such that |p − x| − 1 has a strict sign.
For every z ∈ H
a 
sufficiently near x, the quantity |p − z| − 1 retains that sign. By straddling,
|y − z| − 1 has the same weak sign. This places all tangents of a at x in a closed semicircle.
Confinement to two colors on opposite beams does not by itself exhibit an interface. One
beam could be entirely in one color and the opposite beam entirely in the other. We record this
information in two graphs on M
x
, according to where the beams occur. For distinct a, b ∈ M
x
write
• ab ∈ R
x 
if some opposite beams at x use only a, b, with both colors occurring arbitrarily
near x in their union,
• ab ∈ O
x 
if ab ∈ R
y 
for some y ∈ S(x).
At a hard point, opposite beams using only a, b already give ab ∈ R
x
, since they still need two
colors after any shortening. Thus if a blocker leaves precisely a, b in the palette at x, the beams
perpendicular to a radius displaying it give ab ∈ R
x
.
Lemma 7.2 (Binary beam implications). At any x, the following implications hold.
1. If ab ∈ R
x 
and a is tame, then b is solid. If ab ∈ R
x 
\ E
x
, both colors are solid.
2. If ab ∈ O
x 
and a is solid, then b is tame.
3. Every pair blocker ab ∈ G
x 
belongs to O
x
. In this case, if a is through, then b is tame.
Proof. 
For the first implication choose a closed angular subinterval of positive length inside one
of the beams and outside the semicircle containing the tangents of a. At sufficiently small radii
this subinterval uses only b, by compactness. Together with x it gives a connected subset of H
b
with noncollinear tangents. If ab /∈ E
x
, shorten the two beams until the common locus is dust
there. Each beam then uses only one color by dust nonseparation, and the colors must differ.
For the second implication take y ∈ S(x) with ab ∈ R
y
. Solidity at x supplies a through
tangent of a transverse to S(y). By Lemma 7.1, a is tame at y. The first implication makes b
solid at y, so applying Lemma 7.1 in the other direction gives tameness of b at x.
For a pair blocker, every point y of an open arc of regular palette ab on S(x) is hard and
of multiplicity two by Section 6. Thus ab ∈ R
y 
throughout the arc. Given even one through
tangent of a at x, we can choose y on the arc so that this tangent is transverse to S(y). The
same argument applies.
The next result locates interfaces of a pair in R
x
. It will also allow us to recover x from an
interface and the pair.

28 The chromatic number of the plane
Lemma 7.3 (Probe Lemma). If ab ∈ R
x
, there is an open neighborhood U of S(x) in which
H
a 
∩ H
b 
is dust off S(x). If also v ∈ S(x) and ab ∈ E
v
, there are nontrivial arcs of S(x) in
both colors arbitrarily close to v. In particular, for ab ∈ E
v 
there is at most one x ∈ S(v) with
ab ∈ R
x
.
Proof. For each y ∈ S(x), choose a line through x running into the two beams and transverse to
S(y) at x. For z sufficiently near y, the circle S(z) still meets the line near x. If z /∈ S(x), the
intersection is distinct from x and lies in one of the beams. Thus if a, b occur at z, the pair is
not live there. Lemma 6.3 and locality of dust give the first assertion.
A nontrivial continuum in H
a 
∩ H
b 
contained in U must lie entirely on S(x). Otherwise its
relatively open part off the circle would contain a nontrivial continuum. When ab ∈ E
v
, we can
choose such continua arbitrarily close to v, giving the stated arcs. For two candidate centers,
witnesses sufficiently close to v would have to lie on both circles. Two distinct circles cannot
share an arc.
7.2 Alternating walks
The implications of Lemma 7.2 carry solidity along a step in O
x 
followed by a step in R
x
. On a
closed walk this still leaves open the possibility that none of the colors is solid. We will use unit
steps to transport an interior point from one color to the next and back to a line through the
starting vertex. Varying the intermediate lines gives an interval of possible return displacements.
This turns scattered interior points accumulating at the vertex into a whole segment ending
there.
Lemma 7.4 (Alternating Lemma). On every closed walk of positive even length alternating
between O
x 
and R
x
, all the colors visited are solid and tame at x.
Proof. Consider arrows between pairs of a point and a color, defined by
(v, a) −→ (w, b) ⇐⇒ w ∈ S(v), a ∈ M
v
, ab ∈ R
w
.
We will prove that on any closed directed walk of positive length, each visited (v, a) has a solid
at v. To see why this suffices, observe that each pair of steps a O
x 
b R
x 
c lifts to
(x, a) −→ (w, b) −→ (x, c)
for a witness w to ab ∈ O
x
. Indeed ab ∈ R
w 
gives the first arrow and puts b in M
w
, as required
for the second arrow. Starting at any desired color and traversing the alternating walk in the
direction that starts with an O
x
-edge gives solidity of that color. Tameness then follows across
the O
x
-edges by Lemma 7.2.
Transport along a step. Write the directed walk as (v
i
, a
i
), starting and ending at (v
0
, a
0
),
with steps d
i 
= v
i+1 
− v
i
. At each occurrence choose a line through v
i 
with unit direction u
i
running into the two beams for the incoming arrow. Require it to be perpendicular to neither
incident step. These are open choices. Use the same line and direction at the start and finish.
For a displacement tu
i 
at the source, a displacement su
i+1 
at the target keeps distance one
precisely when
2d
i 
· (su
i+1 
− tu
i
) + |su
i+1 
− tu
i
|
2 
= 0.
The implicit function theorem gives a smooth map near zero with s(0) = 0 and
s
′
(0) = 
d
i 
· u
i
d
i 
· u
i+1
̸
 
= 0.

7 Opposite beams and the geometry of interfaces 29
Small nonzero inputs give nonzero outputs. If the source point is interior to a
i
, the target point
cannot have color a
i
. Its beam allows only a
i
, a
i+1
, so it is interior to a
i+1
.
There are a
0
-interior points on the starting line arbitrarily close to v
0
. Approximate the
predecessor of v
0 
by interior points of its designated color off S(v
0
). They need not lie on the
predecessor line. Their unit circles meet the starting line transversely near v
0
, away from v
0
itself, and the same exclusion gives the assertion.
Variation of the return map. Traverse the walk twice, initially repeating the line choices. The
return map F on the starting line now has positive derivative at zero, and the doubled walk has
at least four steps. Vary all the intermediate lines independently in small closed angular intervals,
even at repeated visits to the same point. Since the composition is finite, we can take the intervals
and the initial displacement small enough that all intermediate nonzero displacements stay in
their prescribed beams. The maps remain smooth on common small domains, with uniform
Taylor estimates and F 
′
(0) > 0.
If two successive steps are nonparallel, there is an intermediate occurrence of such a bend in
the doubled walk. Varying u
i 
there changes F 
′
(0), since the only factor depending on u
i 
in the
product of derivatives is 
d
i 
· u
i
d
i−1 
· u
i
.
If all steps are parallel to one line, take that line as horizontal. The chosen lines are then
nonvertical, so we can use signed horizontal displacements t, s as coordinates. A step of horizontal
sign ϵ ∈ {−1, 1} from slope α to slope β satisfies
2ϵ(s − t) + (s − t)
2 
+ (βs − αt)
2 
= 0, s = t − 
ϵ
2 
(β − α)
2
t
2 
+ O(t
3
).
The quadratic coefficients add under composition, giving F (t) = t + At
2 
+ O(t
3
). The mixed
term between two consecutive intermediate slopes occurs in just their shared step, so A varies
nontrivially.
Filling a ray. Take a ray of the starting line on which the specified interior accumulates at v
0
.
The return maps preserve the ray near zero. In the case of a bend put z = − log |t|, and in the
collinear case put z = 1/|t|. Thus z → +∞ at the vertex. The limiting increment z(F (t)) − z(t)
is respectively − log F 
′
(0) or − sgn(t)A. In each case two parameter choices give different limits.
Choose a closed interval [r, s] of positive length strictly between these limits and entirely on
one side of zero. By continuity along a path between the choices, every increment in [r, s] is
attainable from each sufficiently large z.
These moves preserve membership in the specified interior. The intervals [nr, ns], n ≥ 1,
cover a tail in the direction of their common sign, since consecutive intervals eventually overlap.
For positive increments we start once at a sufficiently large interior coordinate and reach every
sufficiently large target. For negative increments, given any target above the threshold, start at
an interior coordinate sufficiently far above it. In either case a total increment in [nr, ns] can be
realized in n equal steps, all intermediate coordinates staying above the threshold.
Consequently a whole initial segment of the ray, excluding its vertex, is interior to a
0
.
Adjoining v
0 
gives a through tangent. Since the starting line could be chosen in an open interval
of directions, we obtain noncollinear through tangents, as required.
7.3 Exclusions at distance at most two
For noncollinear unit vectors p, q, the point x + p + q misses every color of a regular reading
at x + p on S(x). Indeed, its unit circle crosses the arc of that reading transversely. The same

30 The chromatic number of the plane
exclusion applies to a regular reading at x + q. In particular G
x 
cannot contain complementary
triples, since we could choose noncollinear radii displaying them.
Lemma 7.5 (Transversal Lemma). If a set of colors P meets every member of G
x
, then 
⋂
a∈P 
H
a
contains no nontrivial continuum in the closed ball of radius two about x.
Proof. For 0 < |z − x| < 2 write z = x + p + q with p, q unit vectors. We can choose them
continuously by rotating (z − x)/|z − x| through the angles ± arccos(|z − x|/2). If z belongs to
all the indicated colors, both readings at x + p, x + q must be irregular by the preceding exclusion.
The irregular directions form a nowhere dense set on the circle. Thus on any connected subset of
this common locus in the punctured open ball both p and q are constant, and so is z.
A nontrivial continuum in the common locus in the closed ball cannot meet the punctured
open ball. Otherwise its relatively open part there would contain a nontrivial continuum by
Section 6.2. The remaining set consists of the center and the boundary circle, separated by
positive distance. The continuum must therefore lie on the circle and contain a nontrivial arc
of points x + 2u with |u| = 1. On the dense set of directions of this arc where x + u is regular
on S(x), the two points x + u, x + 2u have a common color. The contact condition is closed, so
these outward contacts hold throughout the arc, contradicting Lemma 6.9.
In particular, if P is an edge of E
v 
or a blocker in G
v
, then for every x ∈ {v} ∪ S(v) some
member of G
x 
is disjoint from P . In the first case we have nontrivial continua in the common
locus arbitrarily near v. In the second case we have a whole arc on S(v). Either gives a witness
in the ball of Lemma 7.5.
7.4 Bands and crossings
An interface near y gives a continuum of centers near y. Straddling then excludes both interface
colors in an open region near S(y) meeting every ray from y with at most one exception. We
describe this region precisely to see when two such exclusions can coexist.
For a nontrivial continuum K in the open unit disk about y, define its band by
∆(K) = {z : min
k∈K 
|z − k| < 1 < max
k∈K 
|z − k|}.
For k ∈ K, the circle S(k) meets each ray y + tu, t ≥ 0, |u| = 1, at the unique positive radius
t
k
(u) = u · (k − y) +
√
1 − |k − y|
2 
+ 
(
u · (k − y)
)
2
.
Let l(u) and h(u) be the minimum and maximum of these radii over K. Both are continuous
by compactness. Since y is inside every disk, the band on this ray is exactly the open interval
l(u) < t < h(u). Its median is the curve of radius (l(u) + h(u))/2. As K shrinks to y, both
extreme radii tend uniformly to 1.
A zero-width section gives a point at unit distance from every k ∈ K, called a pinch. There
is at most one such point, since otherwise K would lie on two distinct unit circles. Figure 4
illustrates the case of a pinch. The directions of positive width form a connected set, so the
band is connected by its radial intervals and their midpoints. Its closure contains the median
and every S(k), including any pinch by continuity of the extremes.
Lemma 7.6 (Crossing Lemma). Let y, z ∈ S(x) be distinct and nonantipodal. Suppose P ∈ E
y
and Q is either an edge of E
z 
or a singleton {c} with c ∈ M
z 
. If M
x 
⊆ P ∪ Q, then M
x 
= P ∪ Q
has size four. Moreover P, Q are blockers at x occurring as regular palettes on S(x) arbitrarily
near y, z, respectively.

7 Opposite beams and the geometry of interfaces 31
y 
x
l(u)
h(u)
K
∆(K)
S(y)
u
Figure 4: A band with a pinch at x. Here K is an arc of S(x) through y, so every unit circle centered
on K passes through x. The marked radial section of the shaded band has its midpoint on the median.
The dashed circle is one of the circles S(k), since y ∈ K. By straddling, every color covering K is absent
throughout the shaded open band.
Proof. Choose nontrivial continua K
i 
tending to y in all the colors of P , and D
j 
tending to z in
all the colors of Q. For a singleton take closed disks in the color interior, using regular closedness.
Choose an open ball U about x using only colors of M
x
, with closure missing y, z and the other
intersection of S(y) and S(z). The bands ∆(K
i
) and ∆(D
j 
) cannot overlap in U , since straddling
there would exclude all colors of P ∪ Q.
Nevertheless, for all sufficiently large i, j their medians intersect in U . Indeed, take a short
closed arc of S(z) in U crossing S(y) transversely at x. Its endpoints have radii about y strictly
below and strictly above 1. On the same interval of directions about z, the median for D
j 
is
uniformly close to this arc. At its endpoints the radii about y are still strictly below and strictly
above the corresponding median radii for K
i
. Continuity gives the intersection.
Every intersection in U is a pinch of both bands. Indeed, each median lies in the closure of its
own band, so cannot enter the other open band in U , and only at a pinch does a median leave
its own open band. Fixing i and varying j, and then fixing j and varying i, shows by uniqueness
that all sufficiently late bands have the very same pinch. By convergence it belongs to both
limiting circles and hence equals x.
It follows that all sufficiently late continua lie on S(x), ruling out the singleton case. Their
arcs give regular readings containing P and Q, respectively. These are blockers by Lemma 6.10.
Since a blocker requires two further colors at the center, 4 ≤ m(x) ≤ |P ∪ Q| ≤ 4. Thus the
readings have size two and equal P, Q as claimed.
7.5 Connectivity at a sixfold point
Suppose now that m(x) = 6. By the Live Graph Lemma the complement of the pair blockers on
M
x 
remains connected after deleting any one color. We will prove the same conclusion for the
complement L of R
x 
on the six colors. We also need a restriction on L after deleting both colors

32 The chromatic number of the plane
of an interface edge. Two observations reduce these questions to finding paths near S(x) that
avoid the deleted colors.
First, by the Probe Lemma there is a common open neighborhood U of S(x) in which all
pairs of R
x 
have dust intersection off the circle. In any connected open subset of U \ S(x), the
colors used induce a connected subgraph of L. Indeed, the connected graph on those colors given
by dust nonseparation in Section 6 is a subgraph of L.
Second, any path uniformly close enough to a parametrized 140
◦ 
arc of S(x) uses at least
three colors. For each point of the arc one endpoint is at angular separation at least 70
◦
, hence
at distance strictly greater than one with a uniform margin. On the nearby path, continuity
therefore gives a unit partner for every point. If the path used only two colors, a point with both
would violate liveness at multiplicity two. Singleton palettes everywhere on a connected path
would give one constant color, also impossible.
Thus a connected open region in U \ S(x) containing such a path gives a connected subgraph
of L on at least three colors. To exclude one color from the region we use a stroke. To exclude
two together we use the band of a continuum they share.
Lemma 7.7 (Annulus Lemma). At a sixfold point x, the graph L is connected and has no cut
vertex.
Proof. If deleting d leaves a disconnected graph, some component on the five remaining vertices
has size at most two. Choose c in it. The common locus of the other five colors besides c is dust
by Lemma 6.5. The Stroke Rule (Lemma 6.6) gives d-interior points p arbitrarily close to x hit
by strokes of c. Equivalently, the d-stroke S(p) meets the interior of c.
Since p̸ = x, deleting S(x) from S(p) leaves two open arcs, each of angular length tending to
180
◦ 
as p → x. For p close enough each contains a path of the kind just considered. Each arc lies
in a connected open region off S(x) in the chosen neighborhood avoiding d, by stroke avoidance.
Hence its region uses at least three colors, all in one component of L − d. Neither arc can meet
the interior of c, a contradiction since the stroke meets that open set and only two points were
removed. Thus every vertex deletion leaves a connected graph, which gives both assertions.
Lemma 7.8 (Band Lemma). At a sixfold point x, for every ab ∈ E
x
, the graph L − {a, b} has a
component of size at least three. If c is isolated in this graph and ac is a blocker at x, then c is
tame at x.
Proof. 
Choose a nontrivial continuum K in H
a 
∩ H
b 
sufficiently near x. Its band lies in the
chosen neighborhood of S(x) and excludes both a and b. We first find a long path in the band
off S(x).
Take k ∈ K \ {x}. The circle S(k) lies in the closure of the band. The directions from x to
the two intersections with S(x) make angles ± arccos(|k − x|/2) with k − x. Thus both open
arcs off S(x) span nearly 180
◦ 
about x, and at least one avoids the possible pinch direction. On
that arc take a compact subarc parametrized by 140
◦ 
of directions about x. Interpolate the
radii a small positive fraction of the way toward the median. Every section used has positive
width, so the resulting path lies in the open band and by compactness stays off S(x) for a small
enough fraction. It is uniformly close to the corresponding arc of S(x). The open component of
∆(K) \ S(x) containing it thus gives at least three colors in one component of L − {a, b}.
Now suppose c is isolated and ac ∈ G
x
. A neighborhood of a regular reading of ac on S(x)
uses only a, c. For K sufficiently near x, the band meets this neighborhood, since its radii
converge uniformly to 1 and at most one direction is pinched. There it must use c. It also
uses other colors by the first part, so connectedness gives a point v of the open band having c
and another color. Such a point must lie on S(x). Otherwise a small open ball in the band off

8 Certifying exclusions by monadic SAT 33
that circle would give a connected subgraph of L − {a, b} containing the isolated color c and a
second color. In a small ball about v contained in the band, the two open sides of the circle are
connected. At least one meets the interior of c, since v ∈ H
c
. By isolation that side uses only
c. This gives a through tangent of c at v transverse to S(x), and Lemma 7.1 gives tameness at
x.
8 Certifying exclusions by monadic SAT
To exclude a configuration, we show that it would give a model of a Boolean formula, then ask
for a refutation under the assumptions describing the configuration. Only a negative answer
certifies an exclusion. We can use other answers to suggest patterns to test.
Our formulas use a small extension of Boolean satisfiability (SAT). For instance, we may wish
to fix the colors present at a point and ask for several different observations on its unit circle.
Each observation can require its own choice of a direction. We describe how logic.py shares
the fixed data across these choices, then prove the guarantee for refutations by solver.rs.
8.1 Shared data and witnesses
The class Logic numbers variables by positive integers and denotes negation by a minus sign.
Variable 1 is forced true. In ordinary propositional mode all variables are global. In monadic
mode (mono) a model has a nonempty set I of slots. Each slot can represent a choice such as a
direction in the example above. A global variable has one truth value. A local variable is a unary
predicate on I, hence the term monadic. Write w(i) for the value of a literal at i, suppressing i
for a global literal. There are two kinds of constraints.
• A clause, entered by add, is a disjunction of literals that must hold at every slot.
• A goal (h, w), entered by goal, has a global literal h as antecedent. The goal is enabled
when h holds. It requires
h =⇒ ∃i ∈ I w(i).
For example, the goals (1, w) and (1, ¬w) can both hold for a local variable w. Their witnesses
must then be distinct. The initial goal (1, 1) in monadic mode is automatic.
One can always reduce a satisfiable instance to one witness slot per enabled goal, keeping
one arbitrary slot if none is enabled. Restricting the model to these slots preserves every clause.
Equivalently, for q goals one could make max(1, q) copies of the local variables, share the global
variables, and impose all clauses in each copy. In copy j impose also ¬h
j 
∨ w
j 
for the jth goal.
A disabled goal can use any slot, and the same slot can be copied several times. Conversely,
the copies of a satisfying assignment give the slots of a model. The monadic solver avoids this
replication of the clause set.
Building formulas. The operation new creates a fresh variable with the requested locality in
monadic mode. Its priority p affects only the search. The operation vec creates a dictionary
of membership variables indexed by the proposed elements of a set. The call imp makes its
first literal imply each remaining literal. The operations sub and apart assert inclusion and
disjointness, respectively, by testing each key of the first dictionary, conditional on all additional
arguments holding.
For a list of m literals, least requires at least n of them to hold, optionally under a guard.
For 1 ≤ n ≤ m this says that each selection of m − n + 1 positions contains a true literal. The

34 The chromatic number of the plane
code adds the corresponding disjunctions, each with the negated guard. For n ≤ 0 there are no
disjunctions to add, and for n > m the empty selection forces the guard false. Applying this
construction to the complementary literals with threshold m − n gives the upper bound n in
most.
The operations conj, dis and ge return literals defining a conjunction, a disjunction and a
lower bound of n true entries, respectively. For a conjunction, the defining literal implies each
factor, and the factors together imply the literal. The empty conjunction is 1, a singleton returns
its factor, and repeated lists can reuse a definition. Disjunction follows by negation. For ge,
the new literal guards the lower bound n and its negation guards the upper bound n − 1. Each
definition is local if any input literal is local and global otherwise. Thus every old model extends
by evaluating the definition at each slot, with agreement across all slots whenever required.
8.2 The solver guarantee
Within each session the permanent input grows only by appending variables, clauses and goals.
All literals refer to variables already allocated. An ask query takes a list of global literals
as temporary assumptions. Call a clause valid if it holds at every slot of every model of the
permanent input so far.
Proposition 8.1 (Solver guarantee). In a successfully completed run as specified in Section A,
suppose ask with global assumptions A returns False. Then the list core gives, up to repetitions,
a subset B ⊆ A such that the clause 
∨
b∈B
¬b
is valid. In particular no model satisfies all the assumptions. With no assumptions the answer
certifies inconsistency of the permanent input.
Proof. 
We check the part of solver.rs through the marker END CHECKER and its interface to
logic.py. Whatever steps the search proposes, the checker maintains two invariants. Every
stored clause is valid, and every literal flagged dead is false at every slot of every model. Both
properties persist when the permanent input grows, by restricting a new model to the old
variables.
We first verify the deductions on whole clauses. We then check that storage and communication
preserve this interpretation.
Permanent deductions. An input clause is valid by definition. The routine input can discard
it, remove duplicate literals and omit dead literals. In compact we may likewise discard clauses
and omit dead literals from any retained clause.
For a permanent unit deduction unit checks a stored clause in which every literal other than
p is dead. Thus p must hold everywhere, and the checker can flag ¬p dead. If p is absent, the
clause already contradicts the existence of a model, which also suffices.
Checking a proposed clause. The routine prove uses reverse unit propagation [44, Section 3]
with explicit hints, as in the propositional checking method of [3, Section 3]. Suppose a proposed
clause D is false at a slot i of some model. Mark all literals of D false, and count dead literals
as marked. Both prove and input use fresh timestamps for temporary marks, with checked
increment. Each hint gives a clause identifier and a literal p. The checker processes the hints in
reverse list order. It checks that every literal of the indicated clause other than p is marked, then
marks ¬p. If p occurs, validity of the clause forces p true at i, preserving the assertion that every

8 Certifying exclusions by monadic SAT 35
marked literal is false there. If p is absent, the entire clause is already marked, contradicting the
assumed model.
There are three ways to complete the proof. In Conflict every literal of a stored clause is
marked. In Both two complementary literals are marked. Either contradicts the choice of i.
The third case, Goal, requires that every literal of D be global. The denial of D then holds at
every slot. Applying the same induction to every slot shows that even the marked local literals
are false everywhere in this model. The checker requires a goal (h, w) for which ¬h and w are
both marked. Thus h holds and no slot witnesses w, a contradiction. Falsity of w at a single slot
would allow a witness elsewhere, as in the example with goals (1, w) and (1, ¬w). In all three
cases D is valid and may be stored.
Storage. The internal unsigned code of a literal on variable j is 2(j − 1) for the positive sign
and 2(j − 1) + 1 for the negative sign. Flipping the low bit negates it. The checker allows at most
2
30 
variables, so the high bit of a 32-bit literal is clear. Each clause in the storage array starts
with a word having the high bit set and the length in the other 31 bits, followed by its literals.
The checker bounds the length and starting offset by 2
31 
− 
1 on insertion. A clause identifier
is the offset of this header. The accessor checks the high bit, so even an arbitrary identifier, if
accepted, selects a whole stored clause. The only permutations allowed by swap are within such
a clause. In compact the checker bounds each new starting offset again, and each record has
length at most that of its source, so the length still fits the header.
Communication and scope of the check. The supplied search accesses the checker’s private
state only through the operations just described and read-only queries. In particular, a permanent
assignment in push goes through unit, learned clauses in derive go through prove, and deletion
in reduce goes through compact. A successful refutation returns an identifier. The checker itself
retrieves the corresponding clause for transmission.
The two programs use buffered blocking pipes and native-endian signed 32-bit integers.
Command 0 ends the session. Before a query, the client uses command 1 for any unsent suffix
of the input. It sends three length-prefixed lists, counting variable records (global flag and
priority), goal pairs and integers of the clause stream, respectively. A zero terminates each clause.
Command 2 sends length-prefixed lists of assumptions and options. The reply consists of a flag, a
byte count and that many bytes. Only the checker writes to the reply stream. The search sends
any progress messages to standard error. With the flag set, the bytes are the retrieved clause
converted back to signed literal numbers. The client negates them and checks inclusion in the
assumptions before returning False. The invariants therefore give the asserted conclusion.
Using one-sided answers. The search uses conflict-driven clause learning [27, Sections 2.5
and 3]. It can first assign global variables and then probe for witnesses. Conflicts during a probe
can supply universal clauses. If propagation under global decisions excludes every witness for
an enabled goal, the search can propose a clause on globals by the Goal rule. It can also stop
with a partial assignment, for instance by applying an activity threshold. Neither floating-point
priorities nor completeness of search enter Proposition 8.1.
A budget stop (None) and a reply of True carry no logical guarantee. In particular, values
read with val can serve as suggestions. We often use them to propose a pattern and add a clause
excluding that pattern. Suppose we add only such exclusions and definitions. If the resulting
enumeration ends with False under the given assumptions, every original model under those
assumptions, extended over the intervening definitions, must violate at least one added exclusion.

36 The chromatic number of the plane
To obtain a covering list it therefore suffices to show what each exclusion removes. We need
never assume that the suggestions themselves arise from the cover.
9 The Fan encoding of local geometry
Consider two points a unit apart. As we approach them, the distance between the approaching
points can fall on either side of one, depending on which point we approach faster. If one
approach lies in a connected set of a single color, such a change of sign can exclude that color on
the other approach by the Straddle Rule. To detect these changes we record both the limiting
direction of an approach and its side relative to each neighboring unit circle. The resulting
partition of approaches at a vertex is its fan.
We call the system of constraints in fan.py Fan. We will show that every configuration in
our cover gives a model of these constraints. Thus a refutation by Proposition 8.1 will exclude
the corresponding geometry. Sections 10, 11 and 14 use this implication. Here we use only the
hypotheses of Sections 6 and 7 and any bounds on multiplicity and blocker size imposed in the
call.
9.1 The mesh and its samples
Fix an origin and an orientation. For an integer h ≥ 1, set n = 6h and choose unit vectors
d
0
, . . . , d
n−1 
in strictly positive cyclic order, with d
i+h 
obtained from d
i 
by a positive rotation
through 60
◦
. We take direction indices modulo n, using representatives 0, . . . , n − 1 in the code.
A phase is a residue class modulo h, so each phase gives a regular hexagon of directions. Write
¯
i = i + n/2 for opp(i). For s ∈ {−1, 1}, turn(i,s) is the index of sd
i
.
A position of the mesh is a formal vector of 2h integers, representing a displacement
h−1
∑
j=0
(a
j 
d
j 
+ b
j 
d
j+h
)
from the origin. The operation step adds one of the d
i 
in these coordinates. For i = j + ph with
0 ≤ j < h, the increments of (a
j 
, b
j 
) in order of p = 0, . . . , 5 are
(1, 0), (0, 1), (−1, 1), (−1, 0), (0, −1), (1, −1).
A word of steps from the origin specifies a position by key. Different positions may represent the
same point. Neighbors in the mesh always refer to formal steps.
The routine build takes finite lists of words. It makes vertices at the specified positions and
also at all neighbors of those designated by stars. For each vertex v, each direction i and each
sense t ∈ {−1, 1}, let
A(v, i, t) = {v + Rot
tε 
d
i 
: 0 < ε ≪ 1},
where Rot
θ 
denotes rotation through angle θ. This one-sided germ of S(v) is a rail, represented
by an Arc. At its center v it is an outgoing rail (v.out[i,t]) on which we read palettes. At
its endpoint w = v + d
i 
it is an arriving rail along which we approach w. The endpoint itself is
excluded and need not be a vertex.
A sample assigns one palette to each rail. The readings must be simultaneous within each
phase and sense. More precisely, fix j modulo h and t ∈ {−1, 1}. For arbitrarily small ε > 0, the
points
v + Rot
tε 
d
i 
(v a vertex, i ≡ j (mod h))

9 The Fan encoding of local geometry 37
must all be regular on their respective circles and have the assigned palettes. Different phases or
senses can use different offsets.
To obtain a sample, intersect the finitely many dense open sets of regular offsets and take a
sequence tending to zero on which the tuple of palettes is constant. This also extends any partial
sample satisfying the same simultaneous recurrence condition. Indeed, at each realizing offset
the prescribed readings persist on an open interval, in which we can arrange regularity for the
other rails as well.
Proposition 9.1 (Fan guarantee). Fix the cover of Section 6. Let cap ∈ {4, 5, 6} bound its
multiplicities, and use the option no3 only if there are no triple blockers. For every mesh and
simultaneous sample as above, the formula built by Fan has a satisfying assignment with the
prescribed samples and the actual palettes, contacts, interface graphs, blocker families, tangents
and through tangents by direction bin, and regular rail observations of the cover.
In the monadic setting of Section 8, take the same formal mesh in each of a nonempty set of
slots. Keep the origin and orientation fixed, and allow the directions to vary only in the designated
phases moving. Call a vertex fixed if both its formal coefficients vanish in every moving phase.
If the samples agree across slots on all rails with fixed center and fixed phase, the assignments
can be made simultaneously in one model.
For the application in Section 11, first extend the simultaneous prescriptions on rails with
fixed center and fixed phase to all such rails. If the additional prescriptions in each slot concern
only moving phases and satisfy simultaneous recurrence there, the two sets of prescriptions use
independent offsets. We can then extend the sample over all remaining rails separately in each
slot.
We prove Proposition 9.1 in stages. We start with data intrinsic to vertices and readings
on their circles. We next prove that the fan accounts for every tangent, through tangent and
interface edge at a vertex. This will let us compare opposite directions, the two sides of a rail
and the two ends of a unit step.
9.2 Vertex and rail observations
A set of colors can be represented by a bit mask, with singleton masks in C, or by a vector of
membership variables. The function on selects the entries indexed by a mask, match gives the
literals asserting equality with a mask, and union takes coordinatewise disjunctions.
At a vertex v we use M
v
, hardness, contacts, E
v 
and G
v 
as in Section 6. We set m[j] to
indicate |M
v
| ≥ j and big to mark colors of degree at least two in E
v
. We assign thru, solid,
tame, R
v 
and O
v 
their meanings from Section 7. The candidate regular palettes in pal are
singletons and the sets in multi, namely pairs and, unless cap = 4 or no3 is set, triples.
The clauses of Vertex. The Clean Arc Rule (Lemma 6.10) gives the singleton and blocker
alternatives for G
v
. A blocker P forces hardness and at least |P | + 2 colors at v, justifying
in particular the omission of triples at cap four. Multiplicity at least five forces a blocker.
Connectivity of E
v 
gives an incident edge for every color when |M
v
| ≥ 2. A color in a blocker
has nonparallel contacts, so Corollary 6.14 gives the degree bound recorded by big.
For m = |M
v
| ≥ 4, the complement of the pair blockers on M
v 
is the graph of live pairs.
By the Live Graph Lemma 6.16 it is connected and remains connected after any one vertex is
deleted. Thus its minimum degree is at least two, so the graph of pair blockers has maximum
degree at most m − 3. The blocker graph also excludes every complete bipartite graph on at

38 The chromatic number of the plane
least m − 1 colors. Its two parts would be disconnected in the live graph, either at once or after
deletion of the one remaining color.
The code tests these bounds under the condition m ≤ N , for 4 ≤ N ≤ cap. The degree bound
N − 3 holds even for m < 4, when there are no blockers. For N = 5, 6 the forbidden K
2,N −3
would use N − 1 ≥ m − 1 colors, all necessarily in M
v
. At m = 6 the Annulus Lemma 7.7 gives
the same exclusions for R
v 
with N = 6.
The remaining clauses use the two-step exclusions of Section 7 and the binary beam im-
plications of Lemma 7.2. Complementary triples cannot both be blockers. If all colors of M
v
outside a blocker lie in a given pair disjoint from the blocker, both members of the pair must
occur by Corollary 6.12. They form an edge of R
v 
by the opposite beams perpendicular to a
radius displaying the blocker. A pair blocker is in O
v 
and outside E
v
. For distinct colors a, b,
the implications used are
ab ∈ R
v 
\ E
v 
=⇒ a, b are solid,
ab ∈ R
v
, a tame =⇒ b is solid,
ab ∈ O
v
, a solid =⇒ b is tame,
ab ∈ G
v
, a through =⇒ b is tame.
For r take the positive-length transitive closure of the relation a O
v 
b R
v 
c from a to c. Each
diagonal entry gives a closed alternating walk of positive even length. The Alternating Lemma 7.4
makes its starting color solid and tame.
The clauses of Arc. For each rail a centered at v, write A
a 
for its sample and B
a 
for the family
of regular palettes recurring arbitrarily near its end. Assign the three remaining observations by
Y
a 
= 
⋃
P ∈B
a
P, H
a 
= 
⋂
P ∈B
a
P, E
a 
= 
⋃
P ∈B
a
(
P
2
)
.
Thus A
a 
∈ B
a 
⊆ G
v 
and H
a 
⊆ A
a 
⊆ Y
a
. For each candidate P , applying match to A
a 
with the
complementary mask gives one disagreement literal per color. Their disjunction says A
a
̸
 
= P .
The clause adds P ∈ B
a 
to this disjunction, so the chosen sample must belong to B
a
.
Every color in the core H
a 
covers a whole sufficiently short rail. Indeed, by finiteness every
regular palette sufficiently near the end belongs to B
a
. Regular points are dense and the colors
are closed. The union Y
a 
need only record colors of regular readings.
For P in multi, assign a.ok[P] to mean that some member of B
a 
is disjoint from P . Its
clause requires only the implication from this flag to the existence of such a palette.
The helper row lists the six outgoing rails of a given phase and sense at one vertex in increasing
index order. For a list of rails, fix specifies all the sample masks by literals, and word reads
a proposed list of masks from a solver response. As in Section 8, such a proposal carries no
guarantee of consistency.
Comparisons between vertices. We first check the comparisons in cross and laws for
neighbors that are themselves vertices. The remaining rule, arc_law, will require information on
the two sides of a rail.
• 
Crossing. Fix a neighbor w of v and form the unions of M
z 
and of E
z 
over neighbors z
other than w and its antipode about v. Each entry of either union has a witness z to which
the Crossing Lemma 7.6 applies. If P ∈ E
w
, no singleton from the first union can cover

9 The Fan encoding of local geometry 39
M
v 
together with P . If a disjoint pair Q from the second union satisfies M
v 
⊆ P ∪ Q, then
P belongs to G
v 
and recurs on at least one rail from v to w. We use this last conjunction
for event.
• Transversals and contacts. If P is a blocker or an interface edge at v or a neighbor, some
member of G
v 
misses P , by the Transversal Lemma 7.5. A color shared with a neighbor
has a contact. Two nonparallel such contacts at multiplicity at least three force big by
Corollary 6.14.
• Probes and dust. A pair in R
w 
present at v belongs to O
v
. For P ∈ E
v 
there is at most
one neighbor w with P ∈ R
w
, by the Probe Lemma 7.3. In that case arcs in both colors
occur on S(w) arbitrarily near v, so P ∈ E
a 
on some rail a from w to v. Conversely, if
P ∈ E
a 
on such a rail and P ∈ O
v
, then P ∈ R
w
. Indeed, the witness to O
v 
must have its
circle containing the nearby common arcs, which determines the center uniquely. A triple
blocker at v cannot recur on an arriving rail, since the Dust Rule precludes nearby arcs in
all three colors.
• 
Simultaneous samples. At one center the samples in directions i, i + h with the same sense
are disjoint by straddling at angular separation 60
◦
. At neighboring centers the samples
with the same i, t are disjoint as well. Use a common realizing offset for which the rotated
radius is nonparallel to the unit translation between centers. The reading points differ by
that translation. A short regular subarc about one reading therefore straddles unit distance
from the other.
9.3 Approaches to a vertex
The vertex and rail observations do not yet distinguish approaches on different sides of a circle.
To do this, use polar coordinates at the receiving vertex v. Divide the limiting directions into
2n bins with indices modulo 2n. Bin 2i consists of the positive perpendicular d
⊥
i 
to d
i
, and bin
2i + 1 is the open angular gap from d
⊥
i 
to d
⊥
i+1
.
The atoms of a bin are its arriving rails and the open cells between and alongside them in
angular order. A bin without rails has a single cell. More precisely, a rail with outgoing indices
i, t has limiting direction td
⊥
i 
at its end, in bin 2i if t = 1 and 2i + n if t = −1. At distance r
from its end its polar angle differs from that limiting angle by
tα(r), α(r) = arcsin(r/2). (6)
Indeed the chord of length r turns from the tangent by half its central angle. In a given bin
there is at most one arriving rail of each sense, since reversing the prescribed step determines
the center. In positive angular order the rail of negative sense comes first, as in Figure 5.
To approach in a cell, a sequence of points distinct from v must tend to v with limiting
direction in the indicated bin. At each point’s radius, its angle must eventually occupy the
specified position among the rails of that bin. We compare these angles in a small interval about
the limiting direction. To approach on a rail, the sequence must eventually lie on it. Every
sequence tending to v off v has a subsequence approaching in an atom. First pass to a limiting
direction and then to a fixed position relative to the finitely many rails with that direction.
For an atom a, a.sign(i), when defined, is the eventual sign of the distance to v + d
i 
minus
one. In fact for a point v + ru with |u| = 1 the sign is that of
|ru − d
i
|
2 
− 1 = r
2 
− 2r⟨u, d
i
⟩. (7)

40 The chromatic number of the plane
d
⊥
i
t = −1
t = +1
r
v 
v + d
i
v − d
i
Angle from d
⊥
i 
at radius r
−α(r) +α(r)
cell
(−, +)
rail
(0, +)
cell
(+, +)
rail
(+, 0)
cell
(+, −)
Figure 5: The five atoms with limiting direction d
⊥
i 
when both rails arrive. In the direction of the
curved arrow we meet first the rail A(v + d
i
,
¯
i, −1) and then A(v − d
i
, i, +1). The right panel reads in
this order from left to right. Each pair gives the distance signs relative to v + d
i 
and v − d
i
, respectively.
The shaded cell lies outside both circles. The rail angles converge to the same direction as r → 0.
Thus bins strictly between 2i and 2i + n in positive order have sign +, and those strictly in the
other half have sign −. In either endpoint bin, a rail centered at v + d
i 
has sign zero. The only
other possible rail has sign + by external tangency. For a cell in an endpoint bin we set the
sign only if there is a rail there centered at v + d
i
. If its sense is t, the cells preceding it have
sign t and those following it have sign −t, by (6) and (7). In particular all signs relative to a
neighboring vertex are defined, and every cell then has a strict sign. At a mesh position that is
only a rail endpoint we retain just the arriving rails, for which the same sign formulas apply.
9.4 Cell data and completeness
A cell at v is represented by a Patch. We also use patches called beam tests, each prescribing
a single limiting direction in an odd bin. The following table defines the data of a patch a by
sequences approaching v in it. For comparison we include the criteria for a rail a arriving at v.
With an atom or a test as subscript, H
a 
is a set of colors. We continue to write H
c 
for the closed
subset of the plane of color c.
Datum Cell or beam test Arriving rail
c ∈ Y
a 
Some sequence lies in H
c
. Some palette in B
a 
contains c.
c ∈ H
a 
Some sequence lies in the component of H
c
through v.
Every palette in B
a 
contains c.
P ∈ E
a 
Some sequence consists of points x with
P ∈ E
x
.
Some palette in B
a 
contains the pair P .
In each row the rail criterion also gives a witnessing sequence. Every core color extends
along the rail to its endpoint, and a pair in a regular reading gives a common arc and hence an
interface edge there. Thus for both types of data H
a 
⊆ Y
a 
⊆ M
v
, the colors in H
a 
are through,
and E
a 
⊆ E
v 
consists of pairs in Y
a
. Here we use closedness of the condition P ∈ E
x
, which
follows from its definition by nontrivial continua in every neighborhood.
Lemma 9.2. For a cell or beam test a, the graph on Y
a 
with edges E
a 
is nonempty and connected.
If Y
a 
= {c}, then c ∈ H
a
. In a beam test such a color is solid at v.
Proof. First suppose we have a single limiting direction, as in an even bin or a beam test. Take a
small open angular interval about it whose closure avoids every other limiting rail direction, and
restrict to 0 < r < ρ. For a cell retain only the prescribed part between or alongside the cutting
rails. Once the interval is chosen we can take ρ small enough that all rails of that direction

9 The Fan encoding of local geometry 41
remain inside the interval and all others stay outside. The retained region is connected and open,
since the angular bounds are continuous in r and strictly ordered.
Once the region is sufficiently narrow and short, the colors and interface edges occurring in it
are exactly Y
a 
and E
a
. Indeed, every datum in these sets has witnesses in every such region. For
each other color or edge, some choice of aperture and height excludes it. Otherwise we could let
both parameters tend to zero and obtain a witnessing sequence for that datum. There are only
finitely many data, and shrinking the region preserves each exclusion.
Dust nonseparation in Section 6.2 now gives connectivity. Indeed a nontrivial continuum in
two colors gives an interface edge at every point of the continuum. If only c occurs, the region
together with v is connected in that color, giving a through tangent. For a beam test the region
contains an entire open beam, giving noncollinear through tangents.
In an odd bin take the union over its exact directions. For each color its set of such directions
is relatively closed, by a diagonal choice of witnesses. If the union graph were disconnected, the
directions using each component would form disjoint nonempty relatively closed sets covering
the bin. Disjointness follows from connectivity at every exact direction. This contradicts
connectedness of the open angular interval. The singleton conclusion follows at any one of its
directions.
This proves the Patch clauses, in which multi may be set to indicate |Y
a
| ≥ 2. In particular
every color in a multicolor patch has an incident edge.
The two banks of a rail. For a rail a arriving at a vertex v, call its adjacent cells its banks
b
+
, b
−
, indexed by distance sign relative to the rail’s center. For every fixed point sufficiently
near the end on the open rail, all sufficiently close points on side s use only colors in Y
b
s 
. Indeed,
choose the regions of Lemma 9.2 for both adjacent cells. After shortening the rail, at each of its
points these regions contain a neighborhood on their respective sides. Since each color is the
closure of its interior, the palette at the rail point lies in Y
b
+ 
∪ Y
b
− 
. This works even for irregular
points and gives the bound on Y
a 
in make_cells.
Suppose a pair P = {c, d} is a blocker at v, both colors belong to Y
a
, and no member of B
a
misses P . A sufficiently short open rail is covered by these two closed colors, by density of regular
readings. Both occur there, so they intersect by connectedness. Sufficiently close to v the pair
cannot be live where both occur, by closedness of liveness (Definition 6.2). At an intersection
point the multiplicity must therefore be at least four, by Corollary 6.12. The bank union then
has size at least four, as required by the clause involving four and ok.
Lemma 9.3 (Completeness of the fan). At each vertex v and in each bin k the sets
Y
v
(k) = 
⋃
cells a in k
Y
a
, H
v
(k) = 
⋃
atoms a in k
H
a
are exactly the colors with tangents and through tangents, respectively, in that bin. Moreover E
v
is the union of the E
a 
over all atoms at v. Auxiliary beam tests are excluded from these unions.
Proof. We already have witnesses for all the data in the unions. We show why the three unions
suffice, even though the rail data come only from regular readings.
Tangents. Approximate any witnessing sequence by interior points of the same color off the
finitely many arriving rails. The perturbations can be taken negligible compared with distance
to v, preserving the limiting direction. A subsequence then approaches in a cell.
Through tangents. Such perturbations can leave the component. We must account for a
through tangent witnessed along a rail even when that color has yet to be shown to cover a

42 The chromatic number of the plane
whole tail. Suppose a sequence in the component K through v approaches on a rail a, and
neither bank records the color in its H data. Then each point of a sufficiently short open rail
has a neighborhood in which K is confined to the rail. Otherwise, taking points of K off the
rail successively closer to rail points tending to v gives an approach in one of the banks. Here
we take the displacements small enough to stay between the adjacent rails on that side and to
preserve the limiting direction.
It follows that K contains a tail of the rail. Otherwise choose a point of the short rail outside
K, then a point of the sequence closer to v, then a point outside K still closer to v. The closed
subarc between the two missing points would cut out a nonempty relatively closed subset of K,
also relatively open by the local confinement and the missing endpoints. This subset omits v,
contrary to connectedness. Thus the color is in the core H
a
.
Interface edges. Let P ∈ E
v 
and take nontrivial continua in both colors of P arbitrarily close
to v. If P is absent from the cell data, all sufficiently close such continua lie in the arriving
rails together with v. Indeed points off those sets would give a subsequence in a cell with P an
interface edge at each term. Each continuum has a nonempty relatively open piece in a single
rail away from v, after shortening the rails to avoid other intersections. Such a piece contains a
nontrivial continuum by Section 6, hence contains a subarc. Some rail thus has common subarcs
arbitrarily near its end. Taking regular readings on them gives P ∈ E
a 
for that rail.
The bin unions therefore recover M
v 
and the through colors when we take all bins. This
verifies the remaining clauses of make_cells. Thus a through tangent witnessed only by irregular
points still contributes to the bin data.
9.5 Semicircles and opposite beam tests
For either sequence D(k) = Y
v
(k) or D(k) = H
v
(k) define
I
D
(k) =
n−1
⋃
q=1
D(k + q), F
D
(i, t) = I
D
(2i) ∪
{
D(2i) t = −1,
D(2i + n) t = 1.
These are inner and half in semicircles. The recursive function u takes a cyclic union by
start and length. The two inner sequences are stored together with their bin sequences in v.ins.
If a color has all the relevant directions in a closed semicircle, it is absent from I
D
(k) for some
k. Indeed take k containing the initial direction of the complementary open semicircle. The
antipodal direction belongs to k + n. Even when k is an open bin, every bin strictly between
these two bins lies entirely in that open semicircle. This applies to tangents of a tame color and
to through tangents of a color with a contact. A color with through tangents both in bin k and
in its inner range is solid, since these tangents are noncollinear.
The ranges defining F
D
(i, t) and F
D
(¯i, t) partition the bins. The two sets of colors may
overlap, since a color can have directions in both ranges. If a color of M
v 
misses one such range
for tangents, it is tame. We call these the fuzzy halves (v.fuzzy). For each fixed direction u in
the range for i, t we have
⟨u, Rot
tε 
d
i
⟩ < 0 for all sufficiently small ε > 0. (8)
Indeed the inner bins already have strictly negative projection at zero offset. The added endpoint
is precisely the perpendicular with negative projection after rotation. This assertion is pointwise
in u, which suffices because we will choose only finitely many witnesses at a time.

9 The Fan encoding of local geometry 43
Choosing the tests in beams. Fix i, j = ¯i and t. Choose the two opposite directions
Rot
tε 
d
⊥
i 
, Rot
tε 
d
⊥
j
in bins 2i + t and 2j + t, respectively. For arbitrarily small ε > 0 the samples on A(v, i, t) and
A(v, j, t) are realized simultaneously, and each such offset can be varied in an open interval while
keeping those regular readings. By perpendicular beam exclusion at both readings, both test
color sets Z
1
, Z
2 
avoid both samples. Here Z
1
, Z
2 
are the Y data of the two exact-direction beam
tests.
We can impose three more conditions at once.
1. Each test’s Y, H, E data lie in those of the cell of its odd bin and also in those of the extreme
cell of the original even bin on the side of the shift. The former inclusion is immediate. For
the latter, if a datum occurs at arbitrarily small offsets, take such offsets tending to zero.
For each offset choose a witness with angular error less than half the offset and at radius
less than the offset and so small that the deflection in (6) is less than half the offset. These
witnesses approach in the extreme cell on the indicated side. Finiteness of the data now
gives the inclusion for all sufficiently small offsets.
2. Neither test has an edge in O
v
. For each P ∈ O
v 
choose one x ∈ S(v) with P ∈ R
x
,
allowing x off the mesh. By the Probe Lemma, interface edges P approaching v must
eventually be on S(x). Their limiting directions are tangential to that circle. Avoid these
finitely many directions in both tests.
3. No tame color occurs in both Z
1 
and Z
2
. For each tame color choose a closed semicircle
containing its tangents and avoid the endpoints in the tests. Only those endpoints could
give antipodal directions in that semicircle.
It follows that
U = Z
1 
∪ Z
2 
⊆ left = M
v 
\ 
(
A
A(v,i,t) 
∪ A
A(v,j,t)
)
.
By the exact-direction argument of Lemma 9.2, sufficiently narrow and short opposite beams use
just the colors of U , each occurring arbitrarily close to v in their union. Thus |U | = 2 implies
U ∈ R
v
. At a hard point |U | ≥ 2, so left also has size at least two and if it lies in a pair, that
pair is U and belongs to R
v
.
9.6 The arc law
The center of a rail supplies the projection tests in (8). When the endpoint is a vertex, its fan
supplies the bank colors. We now combine these tests to verify arc_law.
Fix a = A(v, i, t) and a side s ∈ {−1, 1} of S(v), with + outside. Put j = turn(i, −s), so
d
j 
= −sd
i
. Let T
s 
= F
Y 
(j, t) and D
s 
= F
H 
(j, t), using the sequences at v. These are the colors
with a tangent or through tangent, respectively, whose projection on Rot
tε 
d
i 
has sign s for all
sufficiently small ε > 0. Indeed, (8) applies to each fixed direction, and the opposite fuzzy half
gives the other sign. Let L
s 
be Y of the bank on side s if present, and the full set of six colors
otherwise. The set free on this side is
W
s 
= L
s 
\ D
s
.
The arc law gives, for each P ∈ B
a 
and s = ±1,
P ∩ W
s
̸
 
= ∅, (P \ {c}) ∩ W
s
̸
 
= ∅ (c ∈ T
s
), Y
a 
⊆ W
+ 
∪ W
−
.

44 The chromatic number of the plane
The code uses the middle assertion for nonsingleton P and c ∈ P ∩ T
s
.
For both signs choose one tangent in the specified half for each color in T
s
, choosing a through
tangent for each color in D
s
. Fix P ∈ B
a
. Take a regular point p of palette P on a so near the
end that all the chosen tangents have their prescribed projection signs on p − v. This is possible
by (8) and finiteness. We can also take p close enough for the bank bounds on both sides.
Exclusion throughout one side. For each color in D
s
, some point of its component through v
has distance from p of sign −s relative to one. Indeed, apply (7) with p − v in place of d
i 
along
a sequence witnessing the through tangent. The limiting projection is nonzero, so the linear
term determines the sign. This strict sign persists as p varies slightly. On side s the distance
to v itself has the opposite sign. Straddling therefore excludes the color throughout that side
sufficiently near p. The bank bound restricts the colors there to L
s
, so all belong to W
s
.
Exclusion at points on that side. For c ∈ T
s
, take c-interior points x approaching v along the
chosen tangent, using closure of interiors. The point
x + (p − v) = p + (x − v)
belongs to the stroke centered at x, so it lacks c. It lies on side s for x sufficiently far along the
sequence, since the linear term 2⟨p − v, x − v⟩ in its squared distance from v minus one has sign
s and dominates |x − v|
2
.
All palettes near p are contained in P . Thus P ∩ W
s 
is nonempty on each side, and the stroke
construction gives a member different from any specified c ∈ T
s
. Finally, every color at p has
interior points tending to p off the circle, on one side along a subsequence. Thus P ⊆ W
+ 
∪ W
−
for each P ∈ B
a
, proving the assertion about Y
a
.
9.7 Twisting approaches and side constraints
It remains to check edge for a step from v to w = v + d
i 
between positions in arrive. These
positions include every vertex and every rail endpoint. At either end that is not a vertex we
use only the arriving rails as atoms. Say atoms a at v and b at w twist if for any two sequences
x
m
, y
ℓ 
approaching in them, the two iterated limits of
sgn(|x
m 
− y
ℓ
| − 1)
exist and are opposite strict signs. In other words, fixing a sufficiently late term on one side and
then choosing a sufficiently late term on the other gives a sign that reverses when we interchange
the order of choice.
The calls to twist compare two lists of atoms, with every pair across the lists twisting. There
are two cases.
1. If the strict signs relative to the other endpoint are opposite, continuity with the first term
fixed gives the assertion.
2. Let b = A(v, i, t) be the rail arriving at w from v. Take at v an atom of bin 2i with sign t
relative to i. Fixing its term first gives sign t. Fixing a rail point first gives sign −t, since
d
⊥
i 
has projection of sign t on the radius to this point, and (7) applies with that radius in
place of d
i
. In bin 2i + n one uses any atom with sign −t, and both signs reverse. The
code also uses this argument with the endpoints interchanged.
Lemma 9.4 (Twist rule). If a, b twist, then H
a 
∩ Y
b 
= H
b 
∩ Y
a 
= ∅. If both are rails, each
member of B
a 
has a disjoint member of B
b
, and conversely.

9 The Fan encoding of local geometry 45
Proof. Suppose a color belongs to H
a 
∩ Y
b
. Take a sequence x
m 
in its through component
approaching in a and a sequence y
ℓ 
of points of the same color approaching in b. Choose m
sufficiently large, then ℓ sufficiently large, then m
′ 
sufficiently large. The opposite iterated signs
give
|x
m 
− y
ℓ
| < 1 < |x
m
′ 
− y
ℓ
| or |x
m 
− y
ℓ
| > 1 > |x
m
′ 
− y
ℓ
|.
This contradicts the Straddle Rule of Lemma 6.1 for the component containing x
m 
and x
m
′ 
.
Interchanging a, b proves the other exclusion.
For rails, prescribe P ∈ B
a
. Shorten both rails arbitrarily, in particular so that b avoids the
center of a, even if that center is its excluded endpoint. Using regular readings of P on a, choose
successive terms on b, a, b as above. The middle reading lies in a small nontrivial closed subarc J
of constant palette P on which the two strict signs to the chosen points of b persist.
Along the intervening segment of b, some point must have distances to J straddling one.
Otherwise the closed conditions that all distances to J are at least one or that all are at most
one would cover this segment, and both occur. An intersection point would be at distance one
from every point of J, hence would be the excluded circle center. Straddling is open, so a regular
reading on b also straddles, and its palette misses P . Arbitrary shortening and finiteness give a
disjoint member of B
b
. Interchange the rails for the converse.
The first assertion passes to unions across the two lists. The second gives the bond clauses
via the flags ok for nonsingleton palettes.
Side constraints. When both endpoints are vertices, side_hints uses at v the three unions
Y 
∗
s 
= 
⋃
a: sign(i)=s
Y
a
, K
s 
= 
⋃
a: sign(i)=s
H
a
, C
s 
= 
⋃
a: sign(i)=s
E
a 
(s = ±1),
where the sign is taken on a. If a color in M
v 
misses Y 
∗
s 
, it has no tangent in the corresponding
open semicircle and is tame. Also Y 
∗
+ 
∪ Y 
∗
− 
= M
v
, since all cells have strict signs. The union
K
+ 
∪K
− 
contains every solid color, since the excluded atoms have directions on a single line. Both
assertions use Lemma 9.3. Assign ce to be C
s
. Its edges have witnesses off S(w) approaching v,
so the Probe Lemma gives C
s 
∩ R
w 
= ∅.
The last exclusion in side_hints says that if P ∈ C
s 
and z is a test at w of sign −s relative
to v, then Y
z
̸
 
⊆ P . The tests here include the thin cell between two rails of one bin as well as
the beam tests. In either case a continuous path of that sign approaches w using only colors in
Y
z 
. Take a ray for a beam test and the angle midway between the rails at each radius for a thin
cell. Shorten the path as in Lemma 9.2.
Fix a point y of this path. Since P ∈ C
s
, we can take x arbitrarily close to v with P ∈ E
x
and |x − w| − 1 of sign s. Take x close enough that |x − y| − 1 has sign −s, by continuity. With
x now fixed, the distance from x to path points sufficiently close to w has sign s relative to
one. By the intermediate value theorem S(x) meets the path before its excluded endpoint. If
Y
z 
⊆ P , this gives a palette contained in P on S(x), contradicting liveness of the interface edge
P (Lemma 6.4).
Completion of the proof of Proposition 9.1. 
The preceding assignments verify all clauses in a
single slot. In monadic mode, the primitive variables declared before the creation of outgoing rails
in Vertex are global at fixed vertices. Their assigned values, including the alternating reachability
relation, are intrinsic to the point in the cover. The other global primitive observations are
A
a
, B
a 
for rails with fixed center and phase. Their values agree by the sample hypothesis and
the fixed geometry of these rails. All patch variables and the auxiliary choices in ok, event

46 The chromatic number of the plane
and ce may be local. Definitions involving only global inputs have global values, as required by
Section 8. Thus the tests and witnessing offsets can be chosen separately in each slot, and the
assignments together form a model.
10 Excluding multiplicity six by angular propagation
Theorem 10.1 (Sixfold Theorem). In the recurrent regular cover with persistence of Section 5,
no point has all six colors.
Suppose to the contrary that M
x 
is the whole set C of six colors. By the Clean Arc Rule
of Section 6, every regular reading on S(x) is a blocker. We shall read six of them at a time,
at the vertices of a rotating regular hexagon. A turn through 60
◦ 
must take each word of six
letters to its cyclic shift. At the end of the turn we see the same six directions in a new order.
To exploit this identity we need to constrain what happens during the turn, even if the word
changes infinitely often near a single angle. All computations in this section are in sixfold.py.
10.1 Words on the circle
For each blocker A in G
x 
choose one inclusion-minimal blocker π(A) contained in it. We use this
same projection at every occurrence of A. A change of palette may disappear under projection,
but distinct projected letters are incomparable. Thus a change of letter always entails the loss of
some color. A system here consists of the cover and point x as above, a labeling of the colors,
an orientation for measuring angles, and a fixed choice of projection. We allow all such choices.
The word actual will refer to occurrences in a given system, as distinguished from possibilities
retained in a finite test.
Measure angles in units of 60
◦
. At phase θ ∈ R read the projected blockers at angles
θ + j, j = 0, . . . , 5,
whenever all six readings are regular. This gives a locally constant word w on a dense open set
of phases, with
w(θ + 1) = ρw(θ), (ρp)
j 
= p
(j+1) mod 6
.
At every phase θ let L
θ
, R
θ 
be the clusters of words occurring arbitrarily close to θ on the left
and on the right, respectively. Both are nonempty. By finiteness, sufficiently close to θ on either
side every reading belongs to the corresponding cluster. A jump p → q at θ means that p ∈ L
θ
,
q ∈ R
θ 
and p̸ = q. A word holds firmly on one side if the cluster on that side is its singleton.
A jump need not join two intervals of constancy. We first bound the jumps at both ends of a
maximal interval of one word. We then bound the clusters themselves. Finally, a jump u → v at
θ forces v to recur just after θ and ρu just before θ + 1. A propagation argument, called a flood,
will test whether ρu is reachable from v through the allowed jumps.
The generator candidates uses the alphabet P of all two- and three-element subsets of C,
storing a word as six bytes of color masks. It imposes the following necessary restrictions.
• Cyclic neighbors are disjoint by straddling, so ρp̸ = p.
• Opposite letters have union of size at most four. Indeed, the two unprojected readings
exclude their union from two opposite beams at x perpendicular to the common diameter,
taking a common subbeam at each perpendicular if necessary. The point x is hard, so the
beams together must use at least two colors.

10 Excluding multiplicity six by angular propagation 47
• Distinct letters are incomparable under inclusion by minimality. Complementary triples
are excluded by the two-step argument of Section 7.
The generator builds a word one letter at a time, checking the closing adjacency when the sixth
letter is added.
Every minimal blocker occurs as a letter. An open arc giving that blocker meets the dense
open set where all six readings are regular. Two graphs on C will record information common to
all phases. The graph g consists of all pair blockers at x, equivalently all two-color letters that
occur. Its complement is the live pair graph, so g has maximum degree at most three by the
Live Graph Lemma of Section 6. For any word p let
res(p) = 
{
C \ (p
j 
∪ p
j+3
) : 0 ≤ j < 3, |p
j 
∪ p
j+3
| = 4
}
.
The graph r consists of the residue pairs in res(p) for all actual words p. In the equality case of
the opposite-letter bound, the full readings have the same union as their projections. Thus the
two beams use just the residue pair, which gives r ⊆ R
x
. We reserve R
x 
for this beam graph at
the point x and use phase subscripts on right clusters.
10.2 Testing simultaneous observations
Choose h ≥ 1 phases
θ
0 
< · · · < θ
h−1 
< θ
0 
+ 1.
At each phase sample one word from each of its two clusters. We call this collection of samples
an observation. The routine wheel uses the Fan of Section 9 with center x and the 6h directions
θ
i 
+ j. Position j of phase index i uses direction d
i+hj 
, where 0 ≤ i < h and 0 ≤ j < 6. The
vertices are the center and all 6h neighbors on the rim, or just the center when rim is false. Here
the SAT formulas are propositional.
Lemma 10.2 (Wheel test). With jumps disabled, every observation admits a satisfying assign-
ment of wheel realizing its samples, the sets of possible letters at each position on each side, and
the graphs g, r. With jumps enabled, the same holds provided the samples on the two sides of
each phase are different.
Proof. 
For each phase and side, choose offsets tending to zero that realize the sampled word. Pass
to a subsequence fixing the six unprojected readings. Since these readings persist on open arcs,
the offsets can be perturbed to make all other required readings regular. A further subsequence
fixes those readings as well. This supplies the synchronized samples for Proposition 9.1. We
describe the extra clauses in turn.
Projection and sampling. In project, set eligible true on exactly the minimal blockers.
For pairs this is membership in G
x
. A triple must also contain no pair in G
x
. The entries to
select our one projection of each blocker, necessarily itself if minimal. The two row calls per
phase give its six outgoing rails at x on each side. For the rail a at position j on a side with
cluster K, set may by
{A : may
j 
(A)} = {p
j 
: p ∈ K} = {π(P ) : P ∈ B
a
}.
For the second equality, any regular palette accumulating on the rail can be read arbitrarily
near the endpoint on an open arc. Complete each reading to a simultaneous one and pass to a
constant subsequence of words. The converse follows by fixing the unprojected palette along a

48 The chromatic number of the plane
subsequence. Thus each possible letter has an accumulating superset and each accumulating
palette contributes its projection.
These six lists lose the correlations between positions. For pick we use the six letters of a
single sampled word, setting here at each position to the colors of its letter. The disjunction
formed from match on the complement of a mask is false precisely when the sample equals the
mask. This forces pick to be its projection. A color unanimous among possible letters belongs
to every accumulating palette, hence to the rail core. Finally, if two sampled words differ, some
left letter contains a color missing from the corresponding right letter, by incomparability. This
is the clause diff.
The rim. Every neighbor v is hard since all its colors have contact with x, and m(v) ≥ 2. For
consecutive neighbors v, w of the same hexagon, consider the two rails of S(v) ending at w. If
the direction from x to v has index i, then the step from v to w has index i ± 2h for w of index
i ± h, modulo 6h. The two cores are disjoint. A shared color would cover a short arc through
w crossed transversely by S(x), contradicting its presence at x. If no blocker accumulates on
either rail, only singletons outside M
v 
accumulate. There must be at least two distinct such
colors in M
w
, since otherwise the cores would meet. If a blocker accumulates, then m(v) ≥ 4 and
m(w) ≥ 3. Indeed, at multiplicity two the blocker would exhaust M
w 
and both its colors would
belong to M
v
. It would then be the only possible regular palette on either rail sufficiently near
w, again contradicting disjointness of the cores. In particular m(w) = 2 implies M
w 
∩ M
v 
= ∅.
These are the clauses of ring.
Interface and residue clauses. The first loop in extras applies the Band Lemma 7.8. For
ab ∈ E
x
, the graph complementary to R
x 
on the four remaining colors has a component of size
at least three. Hence no partition into two pairs has all four cross edges in R
x
. If a remaining
color c is isolated in the complementary graph and ac ∈ g, then c is tame, and likewise with a, b
exchanged. Set res to r. The clauses require r ⊆ R
x 
and include ab in r when the union of two
opposite sampled letters contains C \ {a, b}. Indeed, the union then equals C \ {a, b} by the size
bound.
Separation at a pair blocker. Write n = 6h. For opposite odd bins i, j = i + n (mod 2n),
let I[i] and J[i] be I
Y
x 
(i) and I
H
x 
(i) of Section 9.5. These are the colors with tangents and
through tangents, respectively, in bins strictly between i and j in positive order. The reverse
ranges are I[j], J[j]. In extras the selectors in list S choose opposite bins witnessing separation
for a pair in g. Those in list B choose opposite bins witnessing binary beams for a pair in R
x
.
For ab ∈ g, let e be the unit radius to an interior point y = x + e of an arc of regular palette
ab. Neither color has a tangent perpendicular to e, by beam exclusion. If a is through, its
through tangents all have the same strict projection sign on e, since two signs would straddle y.
Then every tangent of b has the other sign. To see this for positive sign, choose a point of the
a-component of x at distance strictly less than one from y. For all small t > 0 that point and x
give distances on opposite sides of one from y + te, so the component excludes a there. Hence
a short closed segment from y outward lies in b, by upper semicontinuity of the palette and
b ∈ M
y
. A sequence of b-points approaching x with positive limiting projection would eventually
be closer than one to y and farther than one from the other endpoint, a contradiction. For
negative sign take the inward segment and reverse the inequalities. The argument also applies
with a, b interchanged.
Choose e generically in the arc so its two perpendiculars lie in odd bins. Order these bins i, j
so that the half-turn from the first perpendicular to the second contains the through tangents

10 Excluding multiplicity six by angular propagation 49
of a, if any, and the reverse half-turn those of b, if any. The preceding separation makes the
requirements compatible. Every intervening bin lies entirely in the corresponding half-turn. Thus
a /∈ J[j], b /∈ J[i], a through ⇒ b /∈ I[i], b through ⇒ a /∈ I[j].
Set the selector s for this choice to true.
Opposite binary beams. For the list B, take ab ∈ R
x
. Choose opposite directions inside the
two beams using only a, b, in odd bins and avoiding the endpoints of a fixed containing semicircle
for each tame color. Each direction has at least one of the two tangent colors. Together they
have both, since otherwise sufficiently narrow opposite subbeams would be monochromatic in
the same color at a hard point. We can therefore assign the two colors to distinct directions as
tangents, say a to bin i and b to bin j. If a is tame, the direction assigned to b cannot be an a
tangent. A small subbeam there has only b, giving b a through tangent in j. The same holds
with the colors exchanged. Thus in the notation of Fan, the chosen selector t witnesses
a ∈ Y
x
(i), b ∈ Y
x
(j), a tame ⇒ b ∈ H
x
(j), b tame ⇒ a ∈ H
x
(i).
When ab ∈ r, use the perpendiculars to a radius witnessing this residue. The word giving the
residue occurs on an open interval, so the generic choices remain possible, and beam exclusion
gives the required binary beams. Every other color c has a contact along that diameter. Through
tangents in both strict halves would straddle this contact, so c cannot be in both J[i] and J[j].
These are exactly the additional requirements on the chosen selector t. All unchosen selectors in
the two lists may be false. The optional flag ordinary can for now be false as well.
10.3 Ordinary phases and queries
Call a phase ordinary if it has the following two properties at all six directions of its hexagon.
1. If a color at
 x has the positive perpendicular to the direction as a tangent, then it has
tangents in both open half-planes separated by the perpendicular line. If the given tangent
is a through tangent, then through tangents occur in both open half-planes as well.
2. At the neighbor y in the given direction, R
y 
∩ E
x 
= ∅.
Only finitely many phases modulo six are exceptional. For any of the finitely many closed sets
of tangent or through-tangent directions, failure of the first property requires an endpoint of a
complementary gap of length at least half a turn. For the second, each pair in E
x 
belongs to R
y
for at most one y ∈ S(x) by the Probe Lemma 7.3 and its consequence.
We can therefore choose a regular reading in any given open arc to be ordinary. We can also
take a short open interval on either side of any phase in which all phases are ordinary. The
endpoint itself may be exceptional, a distinction we will need when refining clusters.
Thus in Lemma 10.2 we may set ordinary true when the first phase is ordinary. For each
direction index i of that phase the code tests bin 2i against the two open halves starting at 2i
and 2i + n. It imposes the second property when the rim is present.
For subsequent queries sel specifies a sampled word by its six picks and target constrains
it to a given set of words by a disjunction, false for the empty set. Here sel is a function of
sixfold.py, distinct from the solver method of the same name. The condition firm imposes
that possible letters at each position are confined to the picked letter. If U contains a whole

50 The chromatic number of the plane
cluster, support may impose, for each position j and letter A, the implication
may
j 
(A) =⇒ 
∨
p∈U
p
j 
=A
5
∧
k=0
may
k
(p
k
).
Indeed, an actual cluster word witnessing the antecedent witnesses the consequent. The test
need not recover the cluster from the lists of possible letters. The weak version uses only the
implications whose right side is empty.
10.4 The two ends of a constant interval
For each candidate p we compute a set T (p) containing the targets of every jump from p with a
firm left side, in every system. A single phase suffices for this bound. The key computation will
exclude ρp from T (p), allowing us to test both ends of a constant interval together. To reuse a
test across many words, we apply symmetries to the entire observation. Color relabelings act on
all palettes, including the choice of projection. Applying ρ to every word amounts to adding
one to all phases, preserving both their spacing and ordinariness. Reversing the orientation and
choosing the phase origin accordingly reverses each word, p 7 → p
∗ 
= (p
5
, . . . , p
0
), and turns p → q
into q
∗ 
→ p
∗
.
The routine charts assigns each candidate p a representative w under relabeling and cyclic
shift. For each as yet unassigned candidate w, it enumerates all color permutations t and shifts
j, assigning to the preimage of w the chart
F (q) = ρ
j 
t(q), F 
−1
(q) = t
−1
(ρ
−j 
q).
These maps are there and here, respectively. Thus F (p) = w, stored as model, and F commutes
with ρ.
In catalog we fix the left sample to a representative w, impose firm on the left and require
a jump. Until the solver gives a certified negative answer, we read a suggested right word q,
record it and add the clause 
5
∨
j=0
¬pick
j 
(q
j 
)
on the right. The function read unpacks exactly one letter per position. Thus each ban excludes
only its recorded word. By the one-sided guarantee of Proposition 8.1, when the final answer is
negative every actual target has been recorded, irrespective of the accuracy of the suggestions.
Applying F 
−1 
to this list gives the bound T (p) returned by Book.targets. The computation
checks that ρw is absent from the list for each representative, hence
ρp /∈ T (p) (9)
for every candidate p.
Lemma 10.3 (Twin jumps). For every actual word p there are phases α < β < α + 1 such that
R
α 
= L
β 
= {p} and
∅̸ = L
α 
\ {p} ⊆ {q
∗ 
: q ∈ T (p
∗
)}, ∅̸ = R
β 
\ {p} ⊆ T (p).
Proof. 
Take a maximal open interval (α, β) through a reading of p on which every defined reading
gives p. Such an interval is obtained by taking the union of all such intervals through that

10 Excluding multiplicity six by angular propagation 51
reading. Its length is at most one, since a longer interval overlaps its unit translate in an open
interval and ρp̸ = p. At length one the translated interval would give the right cluster {ρp} at β,
contradicting (9). Maximality and finiteness give a different word in each exterior cluster. The
target bound at β and its reversed version at α give the inclusions.
10.5 Covering the cases by contexts
A test of one word can force a residue that a second word does not display. Yet observations in
one system must use the same graphs g, r. Splitting the possibilities for these graphs lets a test
of one word use information supplied by others.
A context k = (g, Y, N ) fixes the entire graph of pair blockers and specifies sets of required
and forbidden residues, Y ⊆ r and N ∩ r = ∅. They are yes and no in Context. We first work
up to rotation, representing a word p by its least cyclic shift [p] (rep). The bound maintained
for a context is a set U satisfying
For every system satisfying k and every actual word p in that system, [p] ∈ U. (10)
In particular the same bound is valid under every specialization of k. Separately, the list of
contexts must cover every hypothetical system up to symmetry. We verify both requirements.
Necessary tests and symmetry. For any set V of words write A(V ) for the set of all letters
in them. The test ok is
V̸ = ∅, g ⊆ A(V ), Y ⊆ 
⋃
p∈V
res(p).
It must pass whenever V contains, up to rotation, all actual words of some system satisfying
k. This follows from the occurrence of every pair blocker and the definition of residues. When
charting by a color permutation t and a shift, query fixes the pair blockers to t(g), requires
t(Y ) and forbids t(N ) among the residues, and excludes t(A) from the eligible letters for every
triple A /∈ A(U ). These assumptions are necessary by (10) and the occurrence of every minimal
blocker.
Let H
k 
be the group of color permutations preserving g, Y, N setwise, enumerated by perms.
Suppose a test necessary for p ∈ U to occur under k fails. The routine prune removes all [t(p)]
and [t(p)
∗
] for t ∈ H
k
. Indeed, any occurrence of a removed word could be taken back to an
occurrence of p by the inverse symmetry, including an integer phase shift. The resulting system
would still satisfy k, and (10) applies to that system as well. This argument needs no symmetry
assumption on U itself. One such failure is detected by dest when {[q] : q ∈ T (p)} ∩ U = ∅, by
Lemma 10.3. After deletions a failed ok eliminates the context. Skipping a test merely retains a
potentially larger bound.
Initial graphs and the regular reading test. The maximum degree bound gives |g| ≤ 9.
The generator graphs takes subsets of zero through nine of the fifteen pairs, checks degrees
and suppresses relabeled copies of graphs already taken. Thus all systems are covered up to
relabeling. For each graph start with Y = N = ∅ and all candidate representatives using only
pairs in g and triples containing no edge of g. Minimality proves (10) at initialization.
At each recursive call of split_cases, after checking ok, prune by testing a regular reading
of p. Since the reading holds on an open interval, the first phase can be chosen ordinary. All
six unprojected palettes can be held constant on a neighborhood of that phase. We use a single

52 The chromatic number of the plane
phase without the rim, allow equal samples and impose ordinariness, at most one accumulating
palette on each left rail, and inclusion of the accumulating palettes on the right in those on the
left, position by position. Fix the charted left sample and impose the context query. These
conditions are all necessary by Lemma 10.2 and Section 10.3.
Here and in the subsequent tests, library maintains a solver for each requested fixed sample.
The routine clone copies the variable, goal and clause arrays and the dictionary of definitions.
The shared objects supply existing literal identifiers. We append new definitions to the formula
of the particular solver being queried, so each session uses an independent, append-only formula.
Splitting on residues. Maintain also that no word of U displays a residue in N . This holds
at initialization and is preserved by shrinking U . After pruning, put
D =

 
⋃
p∈U
res(p)

 
\ Y, N 
′ 
=
(
C
2
)
\ (D ∪ Y ).
Then N ⊆ N 
′
. Replacing N by N 
′ 
loses no system, since every actual residue must be displayed
by U . At this point the routine may keep the case as a leaf. It does so if D is empty or if the
heuristic early stops subdivision.
Otherwise choose a pair e ∈ D and form its orbit O under the group of the updated context
k
′ 
= (g, Y, N 
′
). The two recursive calls have data
(g, Y ∪ {e}, N 
′
), U,
(g, Y, N 
′ 
∪ O), {p ∈ U : res(p) ∩ O = ∅}.
If the actual graph r meets O, relabel by a member of H
k
′ 
taking one such residue to e. The
relabeled system still satisfies k
′
, so it is covered by the first call with the same U . If r misses
O, every actual word survives the restriction in the second call. This also restores the invariant
about forbidden residues in that call. The first call preserves it immediately. Each split decides
at least one new pair. Induction proves both coverage of the resulting list and (10) for every
retained case.
Testing endpoints. Two more applications of prune, in endpoints, use first the exit at β
alone and then both jumps of Lemma 10.3. Fix p firmly on the inside of each tested endpoint. At
the exit put Q = {q ∈ T (p) : [q] ∈ U }, and at the entrance use Q = {z
∗ 
: z ∈ T (p
∗
), [z
∗
] ∈ U }.
In each case other requires an exterior sample in Q and supports the whole exterior cluster by
Q ∪ {p}. The extra p allows the interior word to recur on the exterior side. We apply the same
chart to the whole observation. The spacing in the lemma allows the two jumps to be tested in
one wheel. This finishes the tests on individual words.
10.6 Propagation across accumulating jumps
We turn to pairs of words. The crucial point is to test how a new word can first enter a set of
readings, even when there is no last constant interval before the change. The following principle
uses only local constancy on a dense open set and finiteness of the alphabet.
Lemma 10.4 (Flood principle). Let a locally constant function on a dense open subset of an
open interval take values in a finite set of words. Use the one-sided clusters L
θ
, R
θ 
defined in
Section 10.1. Start a list with one word and process its entries in order, appending distinct new

10 Excluding multiplicity six by angular propagation 53
Phase
θ
only listed readings unlisted reading
L
θ 
= {a, b, p} 
q ∈ R
θ
List 
b 
z a 
p y 
w
prefix P
p
q must be listed
Figure 6: The hypothetical first boundary of unlisted readings. The unlisted reading drawn to the right
need not be the word q recurring at the boundary. The dots above the list mark the three members of the
left cluster in this example. Processing p would already have required the unlisted right word q, regardless
of how often the left readings alternate.
words. At the step processing p, write P
p 
for the prefix through p. Require that for every phase θ
in the interval,
p ∈ L
θ 
⊆ P
p 
=⇒ all words of R
θ 
are listed by the end of this step.
Other words may be appended freely. Once all entries have been processed, no occurrence of a
listed word is followed in the interval by an occurrence of an unlisted word. In particular, if listed
words occur arbitrarily near the left end, the list contains every word occurring in the interval.
Proof. Let S be the final set of listed words. If L
θ 
⊆ S, choose the member p of L
θ 
that is last
in list order. Then L
θ 
⊆ P
p
, so the rule gives R
θ 
⊆ S.
Suppose now that a listed reading is followed by an unlisted one. Take the infimum θ of phases
with unlisted readings after the first of these readings. Local constancy on an open domain puts
θ strictly between the two phases. Every member of L
θ 
is listed, whereas some unlisted word
recurs in R
θ 
by finiteness. This contradicts the implication just proved.
The prefix is fixed throughout a step, even if other entries are already waiting to be processed.
Figure 6 shows why the order used in this argument can be independent of angular order. In
flood, iteration through the list includes appended entries. Some calls impose a size limit or
a test for early success. These return None on stopping early. We apply the lemma only to a
completed list.
10.7 Cluster blocks and possible jumps
We now keep the order of the letters, distinguishing a word from its other rotations. For each
surviving context, Bounds expands U to all rotations and intersects the resulting set with its
images under H
k 
and reversal. Call the resulting set X. The inverse symmetry argument for
(10) shows that every actual word is in X. Along with X we maintain
• a directed graph on X with successor sets E[p] containing p itself and all actual targets of
jumps from p,
• 
a partition of X into blocks B[p] containing p, such that each one-sided cluster is contained
in a single block.
Thus E bounds transitions across a phase, while the blocks bound which words can accumulate
on the same side. Initially E[p] = B[p] = X. As we trim the graph, X denotes its current vertex

54 The chromatic number of the plane
set, the keys of E. It replaces U in the context queries. The bounds must hold for every system
satisfying the context. In particular at any phase every word of the left cluster has every word of
the right cluster as a successor, including the case of equality.
Trimming by reachability. Fix one system satisfying the context. All its actual words lie
in a single strongly connected component of its actual jump graph. Indeed, start from any
actual word of this system and append all its actual jump targets from each processed word.
Lemma 10.4 applies and every actual word occurs later by periodicity. The same conclusion
therefore holds for our upper bound on jumps.
In trim we compute reachability by Warshall’s algorithm [47]. For each intermediate word
q in turn, add its reachable set to that of every word already reaching q. This allows exactly
the paths with intermediate words among those so far processed, by splitting a path at q and
omitting any repeated visit there. Mutual reachability gives the strong components. We split
blocks along these components and delete edges between components. For each component A
apply ok to
{q ∈ A : ρ
j 
q ∈ A for 0 ≤ j < 6}.
If this fails we delete A entirely. Indeed, a component containing even one actual word of a
given system would contain all the words of that system together with their full rotation orbits.
Different systems need not use the same component.
Enumerating exits. The routine exits bounds targets of jumps p → q when the left and
right clusters are contained in specified sets L, R. The one-phase wheel requires q̸ = p. Both
callers put p in the set of targets to skip, so the test never has to supply the loop in E[p]. We
use the wheel with the charted left sample fixed, the context query, support on both sides and
the requirement that the right sample lie in R outside the skip set, all in the same chart. We can
also require ordinariness when known. For each suggestion we undo the chart, check membership
in the requested set, return the suggested target and exclude just that sampled word by a further
query assumption. If the requested set is initially empty we are done. Otherwise a completed
enumeration ends with a certified negative answer. As in the catalog argument, it covers all
required targets. Definitions added to express the assumptions do not constrain the earlier
variables. In particular the bans here are assumptions for this enumeration alone.
Refining blocks. Starting with a seed, blocks runs a flood. For each pivot p we request
ordinary exits with
L = P
p
, R = B[p] ∩ E[p],
skipping words already listed. We claim that the result S of any completed flood cannot split a
cluster. Fix a cluster K on either side of any phase. Take a sufficiently short open interval on
that side with the phase as an endpoint, so that only words of K occur and all phases in the
interval are ordinary. This is possible by finiteness of the exceptional phases and of the alphabet.
At any jump inside this interval both clusters lie in K, hence in a common block. If p is in its left
cluster, all words of the right cluster lie in E[p]. Thus the exit test meets the prefix requirement
of Lemma 10.4 throughout this interval. If K met both S and its complement, there would be a
listed occurrence followed by an unlisted one there. For a left cluster, choose a listed reading
and then an unlisted one closer to the phase. For a right cluster, choose an unlisted reading and
then a listed one closer to the phase, hence earlier. In either case this contradicts Lemma 10.4.
Consequently cut may split each block into its intersections with S and with X \ S, omitting
empty parts. We may make the same cut for every image of S under context-preserving relabelings,

10 Excluding multiplicity six by angular propagation 55
rotations and reversal, since the inverse symmetry would carry a split cluster to one split by S.
A flood stopped by a size limit makes no cut.
Refining edges. For a source p, scan tests either internal or external jumps by taking
respectively
R = E[p] ∩ B[p] or R = E[p] \ B[p], Q = R \ {p}.
If a jump from p to a word in Q occurs, its whole right cluster lies in R, by the block and
successor bounds. Its left cluster is contained in
L = {z ∈ B[p] : E[z] ∩ Q̸ = ∅},
since each left word has the sampled target as a successor. We may therefore remove the edges
to all elements of Q missing from the completed enumeration of exits with these bounds and skip
set {p}. Every such deletion extends to its symmetry orbit, reversing the edge for an orientation
reversal. Trimming after the scan preserves all the stated guarantees.
The routine pair_stage runs two block refinements, first stopping each flood whose list grows
beyond six words and then using no size limit. It scans external jumps and, if any words remain,
scans internal jumps in blocks of size at most twenty and then external jumps again. Both limits
merely forgo possible deletions.
10.8 Anchoring jumps in phase order
The graph now bounds individual jumps. An additional test asks whether later jumps can occur
in the same system in the requisite order. Fix a jump u → v at phase θ. On the open interval
(θ, θ + 1) the word v recurs at the left end and ρu recurs at the right end. Thus a flood from v
must reach ρu. We can require every exit used by the flood to be compatible with the fixed jump,
called the anchor. With more phases in the wheel we can anchor that exit as well and repeat the
argument on the shorter remaining interval. The goal remains ρu at the original endpoint θ + 1
throughout the recursion.
Use a wheel with h ≥ 2 phases and jumps disabled so that unused phases can have equal
samples. To anchor p → q with a prefix bound P on its left cluster, edge fixes the two samples
and imposes weak support with bounds
L = {z ∈ P ∩ B[p] : q ∈ E[z]}, R = B[q] ∩ E[p]. (11)
These are necessary because every left word has every right word as successor. For the initial
anchor use P = B[u]. The context query is included throughout.
Lemma 10.5. If an actual jump u → v occurs in a system satisfying the current context, then
anchor returns true for that edge.
Proof. More generally suppose the first i phases, 1 ≤ i < h, have been anchored at actual jumps
in increasing order starting at θ and ending before θ + 1, with the left clusters contained in the
respective prefix bounds. Write τ for the last anchored phase and v
′ 
for its right sample. We
prove by induction on h − i that the corresponding call path from v
′ 
returns true.
The program uses only the order of the phases. For this actual choice of angles we interpret
the call as a flood on (τ, θ + 1) from v
′
. At pivot p it considers each as yet unlisted successor q.
Suppose p → q is a jump in that interval whose left cluster is contained in the current prefix.
Anchor this jump next. Its bounds (11) are valid. We can fill any remaining phase slots by

56 The chromatic number of the plane
choosing further phases in strictly increasing order between this jump and θ + 1, taking any
samples from their clusters. By Lemma 10.2 the resulting query cannot give a certified negative
answer. If h − i = 1 this suffices to append q. Otherwise the recursive call from q also succeeds
by induction, so q is again appended. This proves the required exit rule in both cases. The
search may append other words as well. Its success does not require a single realization of all the
proposed exits.
If the flood completed, it would contain all words on this interval by Lemma 10.4, since v
′
recurs at its left end. In particular it would contain ρu. When i = 1 it would also pass ok.
Indeed, every actual word occurs up to rotation in (θ, θ + 1), since the integer translates of this
interval omit only the endpoints and occurrences are open. These conditions, reaching ρu and
additionally passing ok at the root, are precisely the success test of path. The test is applied to
the initial list and after every append, including the last. Thus success must be detected. There
is no size limit here, so the early return of None from flood gives true in path, as asserted.
Conclusion of the proof of Theorem 10.1. By Lemma 10.5 a failed anchor test removes the edge
and its symmetry orbit, just as in a scan. The routine anchor_pass repeats deletions and
trimming until no further tested edge is removed. Only a certified negative solver response can
exclude an observation in a query, so solver budgets and the choice of which tests to attempt
cannot invalidate the bounds.
The execution described in Section A gives 31 representative words for the catalog. The
subsequent counts are numbers of surviving cases.
Stage Cases
Context splitting and regular readings 623
Exit test 344
Twin jumps 279
Block refinement and scans 21
Two phases, anchors across blocks 4
Two phases, all anchors 2
Three phases, all anchors 0
In verify the eight stride classes partition the cases sent to the block and scan stage. All their
surviving bounds enter the anchor passes. The final assertion checks that the list is empty. A
system with a sixfold point would have been covered up to symmetry after splitting and would
have retained all its actual words in at least one case through every subsequent step. This
contradiction proves the theorem.

57
Part II
Cyclic junctions and angular observations
We return to the full palettes on regular arcs. With multiplicity six excluded, the Parity Theorem
will classify the pair blockers at multiplicities four and five. At four there is either one blocker
pair or a matching of two. In the first case the live subsets form two triangles sharing an edge,
since a set is live exactly when it contains at most one member of the blocker pair. In the second
case they form a four-cycle. At five the pair blockers form a pentagon, possibly with one edge
missing.
We call the fourfold points with two blockers and all fivefold points crowns. The blocker
graphs give cyclic orders from which we shall recover sectors at crowns. To study how these
sectors restrict neighboring circles, we shall choose synchronized samples once for all circles. On
any finite list of circles we can then join the right samples at one angle to the left samples up to
60
◦ 
later by finitely many simultaneous angular steps.
11 Parity and the blocker graphs at multiplicities four and five
By the Sixfold Theorem (Theorem 10.1), every palette has size at most five. We now classify the
pair-blocker graph at each point where the multiplicity is four or five. Its vertices are the colors
in the palette, and its edges are the two-element blockers. The classification will give the cyclic
order used in Section 12.
Theorem 11.1 (Parity Theorem). In our recurrent regular cover with persistence, the following
assertions hold at every point x.
1. If m(x) = 4, the blockers form a nonempty matching of pairs.
2. If m(x) = 5, the pair-blocker graph is a pentagon or a pentagon with one edge removed. In
the latter case all five colors are solid at x, and the missing edge does not belong to the
interface graph E
x
.
We prove the theorem over the course of this section. The computations in pre.py use the
Fan guarantee (Proposition 9.1) and the solver guarantee (Proposition 8.1). We use the result
at four to constrain every mesh in the proof at five. If the second assertion fails at a fivefold
point x, the unique color absent at x must occur at least twice in every simultaneous reading
around x. We first rule out occurrences in opposite positions. The remaining positions of this
color then have a common parity, which must change as the reading rotates. We will test the
possible changes, including the case in which none is isolated.
11.1 Readings and exits
As in Section 10, measure angles in units of 60
◦
, and write d(θ) for the unit vector at angle θ.
We keep track of position zero, so our phases here lie on the circle R/6Z of ordered readings,
with real lifts for comparing nearby phases. At a phase θ we read the word
w(θ)
j 
= M 
(
x + d(θ + j)
)
, j = 0, . . . , 5,
provided all six readings are regular on S(x). Here each letter is the entire palette. The domain
of the word is dense and open, the word is locally constant there, and w(θ + 1) = ρw(θ), where

58 The chromatic number of the plane
(ρw)
j 
= w
j+1 
with indices modulo six. The left and right clusters at a phase consist of the words
occurring arbitrarily close on the indicated side. The palettes occurring at a given position in
one cluster are exactly the accumulating regular palettes B of the corresponding rail. Indeed,
a single regular reading persists on an open interval, on which we can choose a simultaneous
reading. We can thus perturb a sequence of individual readings and pass to a subsequence with
constant word.
A condition on words holds firmly on a side if it holds for all defined readings sufficiently
close on that side, equivalently for every word of that cluster. We repeatedly use the infimum
argument of Lemma 10.4 in the following form. If the condition holds at one reading and fails at
a later one, there is a phase strictly between them where it holds firmly on the left and fails for
some word of the right cluster. Take the infimum of the failing phases after the first reading.
Local constancy at defined readings puts the infimum strictly between the two readings and
gives failures approaching it from the right. Finiteness of the alphabet gives the required right
sample. In particular, this exit rule requires no discreteness of the changes of word.
We will also compare blockers at nearby centers, both here and in Sections 12 and 28.
Lemma 11.2 (Persistence of pair blockers). If ab is a pair blocker at y, then it is a pair blocker
at every sufficiently close z satisfying a, b ∈ M
z 
.
Proof. 
An open neighborhood of a regular reading of ab on S(y) uses only these two colors.
Every sufficiently close center z has an open arc of S(z) in that neighborhood. Since a, b are
present at z, the Clean Arc Rule excludes both singletons on this arc. A regular reading there
must therefore give ab.
11.2 Multiplicity four
At multiplicity four, a blocker must leave two colors available, and the Live Graph Lemma
of Section 6 bounds each pair-blocker degree by one. It remains to prove existence. Suppose
M
x 
= ABCD and there is no blocker. By the Clean Arc Rule the only letters are the singletons
E, F . Neighboring letters are disjoint by straddling, so each word alternates. Rotation by one
interchanges the two words. Apply the exit rule between a reading and its translate by one.
After exchanging E, F if necessary, the resulting data are
left, firmly E F E F E F
right sample F E F E F E.
Each letter of the first row belongs to its rail core H. The function four imposes these core
memberships, the second row as sample memberships, and the specified center palette with no
pair blockers. It uses one phase and cap five, adjoining to the center and rim the vertices reached
by two consecutive directions i, i + 1 modulo six. By Fan these data would give a model. The
computation returns a negative answer, proving the first assertion of Theorem 11.1.
11.3 The words at a fivefold counterexample
For the rest of the proof suppose M
x 
= ABCDE and the second assertion of Theorem 11.1
fails at x. The pair-blocker graph has maximum degree at most two and contains no four-cycle.
Indeed, its complement is the live-pair graph, which remains connected on deleting any vertex.
A four-cycle of blockers would contradict this after deletion of the fifth color. A five-cycle would
already give the first alternative of the assertion. Thus the graph consists of paths, possibly

11 Parity and the blocker graphs at multiplicities four and five 59
including isolated vertices, or contains a triangle with at most one disjoint edge. We may label
the colors so that its edges lie in one of
{AB, BC, CD, DE}, {AB, BC, CA, DE}. (12)
Each letter is the singleton F or a pair or triple blocker at x. Two neighboring letters are
disjoint. Two opposite letters other than F have union of size at most three. In fact the opposite
beams perpendicular to their radii exclude both letters and must together use at least two
of the five colors, since x is hard. These restrictions suffice for the two assertions checked by
check_words, which enumerates the words allowing either graph in (12) and all triples. We give
a direct proof.
Lemma 11.3. With the labeling in (12), every word contains at least two copies of F . If
positions 0, 3 are F , then the positions containing D are exactly 1, 4 or exactly 2, 5.
Proof. If there were at most one F , we could take five consecutive non-F letters P
0
, . . . , P
4
. The
sets P
1
, P
3 
are incomparable. Indeed P
0 
meets P
3 
by the opposite bound but misses P
1
, and P
4
meets P
1 
but misses P
3
. The union P
1 
∪ P
3 
has size at most three since it misses P
2
. Writing
the colors temporarily in lower case, we therefore have
P
1 
= ab, P
3 
= bc, P
2 
= de.
As P
0 
misses ab and its union with bc has size at most three, it is c paired with one of d, e.
Similarly P
4 
is a paired with one of d, e. Equal choices give a four-cycle of pair blockers. Different
choices give a five-cycle. Both are impossible.
Now let positions 0, 3 be F . The other four letters, in order, are two adjacent pairs (U, V )
and (U 
′
, V 
′
), with U, U 
′ 
opposite. Each pair uses D exactly once. Indeed, its letters are disjoint,
and if both omitted D they would have to be pairs to fit inside ABCE. But every blocker edge
omitting D lies on ABC, where no two edges are disjoint. Suppose D switches positions between
the two pairs, say D ∈ U ∩ V 
′
. The opposite bound implies that U 
′
, V are edges on ABC and
that
U ⊆ U 
′ 
∪ {D}, V 
′ 
⊆ V ∪ {D}.
Since U misses V and V 
′ 
misses U 
′
, the two edges U 
′
, V must be distinct. Hence U, V 
′ 
pair D
with the respective single colors in U 
′ 
\ V and V \ U 
′
. This gives D two neighbors in ABC,
impossible in either graph in (12).
For the tests at five, mesh imposes the counterexample assumption independently of the
labeling in (12). At every mesh vertex of multiplicity at least four it requires a blocker, by the
result at four and the Clean Arc Rule at five. At the center it fixes M
x 
= ABCDE, rules out
every pentagon of pair blockers, and for every spanning blocker path requires that some color is
not solid or that the endpoint pair is an interface edge. A spanning path can have no additional
blocker edge except its closing edge, so these clauses hold in every counterexample.
11.4 Case X. Opposite occurrences of the missing color
Suppose some word contains opposite F ’s. Use (12). By Lemma 11.3, we can rotate positions
and choose the orientation to obtain the pattern
C = (F, D, ·, F, D, ·).

60 The chromatic number of the plane
θ
a 
b 
a + 1 
b + 1
C firmly ρC firmly
u v
possible exit
shift by 1
Figure 7: The two samples in Case X approach the endpoints from inside the gap (b, a + 1). When
u
3
̸
 
= v
3
, the dashed line marks a possible phase with u
3 
firm on the left in position 3 and a different letter
sampled there on the right. No constancy is assumed in the gap.
Here D denotes a letter containing D, and a dot a letter containing neither D nor F . The
four positive requirements force all the exclusions by neighbor disjointness. Take a maximal
open interval (a, b) on which every defined word has pattern C. Such an interval exists by local
constancy. It has length at most one, as ρC and C are incompatible.
Compare the phases b and a + 1, in this order. The pattern C holds firmly on the left of b,
and ρC firmly on the right of a + 1. By maximality there is a right sample u at b violating C,
and a left sample v at a + 1 violating ρC. If b = a + 1, the two firm patterns already imply these
violations. Figure 7 shows the distinct-phase case.
The function cross_ends imposes (12) and the two firm patterns, using the rail cores H for
presence and the unions Y for absence. Its clause fail requires a missing positive bit in the
corresponding sample. In the two rows R = (u, v) we may also require u
3 
= F to imply u
0 
= F ,
since rotating all positions by three preserves both patterns and exchanges positions 0, 3. Fix
this normalization of the two rows.
The one-phase test in X gives a negative answer, ruling out b = a + 1. For b < a + 1, the
two phases are separated by strictly less than one. The program queries the two-phase formula
repeatedly. For each suggested pair (u, v) it checks u
3
̸
 
= v
3 
and queries a three-phase formula
with exactly these two rows fixed. This inequality singles out a position where we can force a
third observation. If a suggestion matches the two normalized rows of an actual observation, we
can choose readings of u and then v inside the gap. Apply the exit rule to the condition that
letter 3 equals u
3
. Insert the exit as the middle phase. As in Section 10.2, position j at phase
index i has direction index i + hj. Thus with h = 3 the middle observation at position 3 has
direction index 1 + 3 · 3 = 10. Its left rail satisfies
u
3 
⊆ H ⊆ Y ⊆ u
3
,
and the right sample differs from u
3 
in some color bit. The extra vertices reached by the direction
pairs (10, 6), (10, 14) are permitted by Fan.
Every three-phase query returns a negative answer. Only then does the program exclude the
exact suggested pair from the two-phase formula. A model given by our normalized observation
would have to violate some exclusion, since the final two-phase answer is negative. The first such
exclusion would match both entire rows. The preceding insertion would then give a model of the
corresponding three-phase query, with the same normalization, a contradiction. This rules out
Case X without assuming that any suggestion is itself a model.
11.5 Case U. Changes of parity
The routine U treats the remaining case. Every word now has two or three F ’s, with no two
adjacent or opposite. Their positions therefore have a single parity, which changes under ρ. Call

11 Parity and the blocker graphs at multiplicities four and five 61
a phase a flip if readings of both parities occur arbitrarily close. The closures of the two parity
sets cover the phase circle and both are nonempty, so their intersection, the flip set, is nonempty
by connectedness. It is closed and nowhere dense, since it misses the dense open set of defined
readings.
We need a flip, called the anchor, with a left sample λ and a right sample μ of opposite
parities. We will choose them so that λ has at most as many F ’s as μ. The additional information
available at the anchor depends on whether a flip can be isolated.
Isolated flip. Choose an isolated flip as anchor. On either side close to it only one parity
occurs, by connectedness of each small one-sided interval free of flips. These parities differ.
Minimize the number of F ’s separately in the two clusters and reverse the orientation if needed
to order the counts as required. In particular, if either chosen sample has three F ’s then all
words on that side sufficiently close have the same three F positions.
Perfect flip set. Suppose there is no isolated flip. We will use two flips, each with a firm
parity on the left. The second, called the mate, will admit the samples μ, λ in that order. We
find a piece of the flip set where the rim data agree and the same words recur. There each of the
two left samples can serve as the right sample of the other flip.
Work in an open arc of length less than one meeting the flip set, and restrict the flip set there
to a nonempty relatively open piece with the following properties, shrinking it successively.
1. Every phase in the piece is ordinary in the sense of Section 10.3. The same finiteness
argument applies here. For a fixed tangent or through-tangent set at x, a direction in that
set for which one open half determined by its line misses the set must bound a gap of
length at least a semicircle. This excludes only finitely many phases over all colors and six
positions. Also for each edge of E
x 
at most one y ∈ S(x) has that pair in R
y
, by the Probe
Lemma (Lemma 7.3). We can avoid all these finitely many exceptions.
2. The union of the two word clusters is a constant set W . At each rim position j, the palette
and the interface graph of x + d(θ + j) are constant as θ runs over the piece. Indeed each
individual occurrence is closed. For a word use the closure of its set of readings. For an
interface edge, failure is witnessed by a neighborhood where the common locus is dust,
which also witnesses failure at nearby points. For each of finitely many closed conditions,
we can restrict to a nonempty relatively open subset where it is constant.
3. The pair-blocker graph at each rim position is constant. Once the palettes are fixed, each
edge occurrence is relatively open by Lemma 11.2. We can again restrict for finitely many
conditions.
Flips having a prescribed firm parity on the left are dense in this piece, for either choice of
parity. Indeed, in any small open interval meeting the piece and containing no flips outside it,
take two distinct flips in order. Choose a reading of the prescribed parity near the first and a
later reading of the other parity near the second. The first exit yields the required flip. At each
such flip, firmness excludes all nearby flips on the left. By perfection, further flips in the piece
must therefore approach from the right. Its right cluster is all of W . To see this, take any word
of W and realize it sufficiently close to each approaching flip to stay on the right of the original
flip.
Among all left clusters at flips in this piece having a firm left parity, choose a word λ
minimizing the number of F ’s, and take its flip as anchor. Choose a slightly later flip of opposite

62 The chromatic number of the plane
firm left parity as mate, at phase distance less than one. Take μ minimizing the number of F ’s in
the mate’s left cluster. Both right clusters equal W , so the anchor admits the samples (λ, μ) and
the mate admits (μ, λ). The minimizations give the required ordering of the counts. They also
show that at either flip, if its left sample has three F ’s, all three positions hold firmly on the left.
Normalizing the samples. We may now drop the labeling in (12). In either case rotate all
words so that λ has even parity, with F at positions 2, 4, and μ has odd parity. If λ
0 
= F , call the
left sample full. In this case we may further rotate by an even number so that λ
1 
has maximum
size among the three odd-position letters. Order the five colors of M
x 
by lexicographically
nonincreasing columns of presence bits in λ followed by μ. This is lex, which compares adjacent
columns while their prefixes agree.
The left sample is now among the words produced by anchors. In the full case these have
the form (F, P, F, Q, F, T ), with |P | maximal among the three blocker sizes. In the other case
they have the form (P, Q, F, T, F, V ), with
P ∩ Q = P ∩ V = ∅, |P ∪ T | ≤ 3.
These are the neighbor and opposite conditions at position zero. The generator allows all pairs
and triples for the non-F letters subject to the stated conditions and the left column ordering.
Deleting the F positions from the column comparison makes no difference, since they contribute
only zeros.
11.6 The fixed observations in Case U
The two anchor rows (λ, μ), called keyrows, must pass two tests. The first test in model has
just the anchor in the isolated case and both anchor and mate in the perfect case. The extra test
takes only the two anchor rows from the first test. It keeps the anchor at phase index 0 and lets
a second phase, of index 1, move from slot to slot. Thus each additional observation can have its
own witness, including the mate in the perfect case. The fixed data must agree across all slots of
this extra test.
Besides the normalization just proved, both tests require that if λ is full then μ has all three
odd F ’s. This follows from the ordering of the counts. We explain the other restrictions on the
observations.
Support by words. For every phase and side, mask requires at least two F ’s in the sample
and forbids opposite F ’s. To constrain all the accumulating palettes, group the words of that
cluster by their mask, the set of positions of F . There are eight candidate masks, obtained from
either parity class by omitting at most one position. For each mask, mark at each position all
palettes occurring there in a word of that group. Every mark is in the corresponding family B. A
word witnessing a mark supplies a disjoint mark at each neighboring position and a mark at the
opposite position whose union with the given one uses at most three colors of M
x
. The latter
condition holds also when one letter is F . Across the masks, the marks cover B at each position
by the single-reading perturbation argument. This assignment suffices for every clause, even
though the support tests by themselves need not reconstruct a word.
A side with firm parity. The function left applies to either side with known firm parity i.
It excludes F from the rail unions in the other parity and, when the chosen minimizing sample
has three F ’s, puts F in all three corresponding cores. We use it for both sides of an isolated flip
and for the left sides of the anchor and mate in the perfect case.

11 Parity and the blocker graphs at multiplicities four and five 63
There is a further restriction at every rim point y of that phase. Use a secondary row centered
at y with the same directions and sense as the primary row at x. Let k have parity opposite to i
and let P be any accumulating palette in secondary position k. Take arbitrarily small angular
offsets realizing P , perturbing so that both rows are regular simultaneously. At least one of the
primary positions k − 1, k + 1 reads F , since at most one position of parity i can omit it. At
that same index the secondary palette avoids F by the disjointness of synchronous readings at
neighboring centers (Section 9). It also misses P by adjacency. Passing to a subsequence fixes
both the index and the secondary palette Q, giving the required disjunction
some m ∈ {k − 1, k + 1} has an accumulating secondary Q with Q ∩ (P ∪ {F }) = ∅.
These are the constraints called storm in left.
The mate. In perfect, the routine rec uses at each of the two flips the inclusion of the
left cluster in the right. At each rim point y, all colors of M
y 
recur at the corresponding
positions of later flips approaching from the right. Each therefore has a tangent at y in the
positive perpendicular direction, bin 2i for direction index i. The remaining conditions in rec are
ordinariness. The pairs in R
y 
miss E
x
, and at x a tangent in bin 2i implies tangents of that color
in both open halves bounded by its line, with the same implication for through tangents. Between
the two phases the program equates the samples in swapped order, the right-hand families B
position by position, and the corresponding rim palettes, interface graphs and pair-blocker graphs.
All these equalities follow from the choice of the piece and the samples.
11.7 Additional phases and the final refutations
We have described what a counterexample forces at the anchor and, when applicable, its mate.
We can test the same anchor against several further observations, each at its own phase. Write α
for the anchor angle. In model with extra, the phase of index 1 can move anywhere in (α, α + 1).
The two-phase mesh also includes the vertices reached by the direction pairs (6, 8) and (6, 4).
The monadic formula uses a separate slot as needed for each triggered goal. In the perfect case a
goal requires a slot for the mate. All restrictions specific to the mate are guarded by the local
indicator for that goal, while rec at the anchor remains in force.
The required global choices are compatible. First extend the prescribed anchor samples
at x to synchronized samples on all rails with fixed center and fixed phase. The additional
samples prescribed by the goals below concern only the moving phase. In each slot extend these
prescriptions and the common fixed choices to all remaining rails, including those of fixed phase
at moving centers, by Proposition 9.1. The sets of accumulating palettes at the anchor are
intrinsic, and the auxiliary marks of mask may be local to each slot. In particular, the choices in
the secondary-row argument are witnesses to accumulation and impose no new choices of fixed
samples.
Bridge goals. Compare μ
j 
with λ
j+1
, the letters approached from the right of α and from
the left of α + 1, respectively, at position j. For each color on which their membership bits
differ, apply the exit rule inside this interval to the first bit value. At the moving phase the first
value holds firmly on the left and the right sample has the other value. Firm presence means
membership in the left core, and firm absence means exclusion from the left union. This supplies
both types of bridge goal in goals.

64 The chromatic number of the plane
Zoom goals. Fix one side of α. Write s = 1 and U = λ on the left, or s = 0 and U = μ on the
right. Test the condition
U
j 
⊆ w(θ)
j 
for each j ≡ s (mod 2). (13)
The goal is triggered if some tested color of U
j 
is missing from the corresponding rail core. In
that event there are failures of (13) arbitrarily close on the chosen side, by perturbing individual
readings. There are also successes arbitrarily close, since U is a sample word. Thus we can find
a success followed by a failure in any sufficiently small one-sided interval ending or starting at α.
Take a first exit β between them. The condition holds firmly on its left and a sample from its
right violates it.
To put either exit in the interval (α, α + 1), shift it by one step for a left exit and leave a
right exit in place. The moving phase is then β + s, and the letter at position j at the exit is
now read at j − s modulo six. Thus the left cores at the shifted indices contain the tested letters
and some right sample bit required by (13) is missing. These are the requirements of half.
The indicator half also requires near. For every j, all palettes accumulating on either side of
the exit at position j belong to the family accumulating on the chosen side of the anchor there,
provided β was chosen sufficiently close. Indeed each absent palette is excluded throughout some
one-sided interval, and there are only finitely many palettes and positions. For the corresponding
rim points y = x + d(α + j), z = x + d(β + j), we also have
M
z 
⊆ M
y
, E
z 
⊆ E
y
, ab ∈ G
y
, {a, b} ⊆ M
z 
=⇒ ab ∈ G
z 
.
These follow from closedness of color and interface occurrences and Lemma 11.2. They account
for all the remaining clauses of near.
Thus all triggered goals admit witnesses with the same global data. We can set the optional
indicators only in their intended slots and add an arbitrary slot if needed for nonemptiness.
Every anchor pair chosen and normalized as above therefore gives models of both the first test
and the extra test with that pair fixed.
Exhaustion. For each choice of isolated or perfect and full or nonfull, U runs the first test
with the left sample fixed successively to every word in anchors. For each suggested pair of
rows it obtains a negative answer to the extra test with all bits of both anchor samples fixed. It
then appends the single clause excluding exactly that pair from the first test. All the first-test
searches end with negative answers. In particular the search with the chosen left sample fixed
would have to exclude our normalized pair, possibly by a clause added during an earlier search.
Such a clause would match both rows, contrary to the negative extra test on those rows. The
run of pre.py in Section A reports
[2, 0, 3, 8, 0].
These count the pairs sent to the second test in Case X, then in the perfect full, perfect nonfull,
isolated nonfull and isolated full cases, respectively. The refutations and exhaustion exclude
every case, proving Theorem 11.1.
12 Crowns and their sectors
The multiplicity bound of Theorem 10.1 and the Parity Theorem (Theorem 11.1) leave four
types of points of multiplicity at least three. We write T for a point of multiplicity three, S and
D for points of multiplicity four with one and two blockers, respectively, and P for a point of
multiplicity five. At multiplicity four the blockers are pairs forming a matching.

12 Crowns and their sectors 65
We call points of types D and P crowns. At a crown we shall divide the circle of directions
into sectors, one for each color present. A sector will constrain every unit-distance contact of its
color, even though the color sets themselves may have irregular boundaries. The key step is to
pass from interfaces arbitrarily near the crown to connected sets in two colors through the crown.
We shall also use sectors to eliminate triple blockers. Throughout this section we measure angles
in radians.
12.1 Signs of contacts and pointed colors
Suppose a ∈ M
x 
∩ M
y 
and |x − y| = 1. We assign the contact of a at x with y a sign according
to the component of H
a 
through x. It is near if this component contains a point at distance
less than one from y, and far if it contains a point at distance greater than one. Otherwise the
contact at x is unsigned.
The sign at x controls the entire color near y and the through tangents at x. Indeed, the
Straddle Rule (Lemma 6.1) makes the signs mutually exclusive. A near sign forces all occurrences
of a sufficiently close to y into the closed unit disk about x. A strict witness in the component
stays at distance less than one under a small displacement of y, and x itself would give the other
strict inequality for a point outside the disk. A far sign similarly restricts a to the closed exterior.
If both ends give signs, these agree by the distance comparison between components in Section 6.
For n = y − x and any through tangent v of a at x, expansion of squared distance gives
v · n ≥ 0 for near, v · n ≤ 0 for far, v · n = 0 if unsigned.
To represent a color by a single interval of directions, we shall need a strict angular bound.
Call a color at x pointed if its tangents lie in an open semicircle. By compactness their circular
convex hull, the tangent hull, is then a closed arc of length strictly less than π. We allow a
one-point arc. The through hull of a pointed through color is the corresponding hull of its through
tangents.
Lemma 12.1 (Pointing). If ab is a blocker at x and a is through, then b is pointed. If both
colors are through, their tangent hulls are disjoint.
Proof. Choose a regular reading ab at y ∈ S(x). The two perpendicular beams of Lemma 6.11
exclude both colors, so neither has a tangent perpendicular to n = y − x. In particular a has a
sign at x. Suppose it is near. A sufficiently small neighborhood of y uses only a, b, so b covers its
entire outer side relative to S(x). This gives a connected set in H
b 
reaching y from the exterior.
Thus b has a far sign at y with x. This confines H
b 
near x to the closed exterior of the disk
about y. Hence all tangents of b at x have nonpositive projection on n, and the beam exclusion
makes the inequality strict. This proves pointedness. If b is through, it therefore has a far sign at
x, and interchanging the colors shows that all tangents of a have strictly positive projection. The
two hulls lie in opposite open semicircles. The same argument with the sides reversed applies
when the original sign is far.
12.2 The cycle at a crown
Fix a crown x. We first identify the cycle L that will give the sector order. Its diagonals are
exactly the pair blockers on M
x
, with at most one exception. Indeed, a matching of two pairs
has a four-cycle as complement, and the complement of a pentagon is again a pentagon. In the
case of a pentagon missing one blocker edge, complete the blocker pentagon before taking the

66 The chromatic number of the plane
complement. We call this case the open pentagon and denote the missing diagonal by ae, where
a, c, e occur consecutively on L.
In fact E
x 
= L. Blockers cannot be interface edges, and in the open pentagon ae is also
excluded by Theorem 11.1. Each color belongs to some blocker pair, so has contacts in nonparallel
directions. By Corollary 6.14 it has interface degree at least two. This accounts for every edge of
L.
At a point of type D each diagonal belongs to R
x
, by the opposite beams obtained from the
other blocker. Since it is absent from E
x
, both of its colors are solid by Lemma 7.2. In the
open pentagon solidity of every color is part of Theorem 11.1. In both cases Lemma 12.1 gives
pointedness and disjoint tangent hulls across every blocker pair.
The full pentagon. We seek pointedness here too. We shall reduce to one exceptional
configuration, in which we can restrict the colors on two opposite beams. Write A, B, C, D, E
in blocker order, so the interface cycle L has order A, C, E, B, D. Call a color weak if it is not
through. The opposite beams obtained from AB use only C, D, E. After shrinking, each beam
uses either D alone or only colors from CE. Indeed, the cross pairs CD, DE are blockers, so
their common loci are locally dust, and dust cannot separate the connected open beam.
If D is weak, neither beam can use D alone, since a monochromatic beam and its vertex give
a nontrivial connected set. Thus both beams use only C, E, and CE ∈ R
x 
since a blocker makes
x hard. If C were weak too, the beams from EA would similarly give BD ∈ R
x
. But then
B R
x 
D O
x 
E R
x 
C O
x 
B
is an alternating closed walk, since blocker pairs belong to O
x
. The Alternating Lemma
(Lemma 7.4) would make C, D solid.
Weak colors thus form an independent set in the blocker pentagon. If there is at most one,
every color has a through neighbor in that pentagon and is pointed. The only other possibility,
up to symmetry, is that B, D are weak. The beams from EA then have a useful asymmetry. Each
uses only B, D or only C, by the same dust argument. Both cannot use only C, by hardness. If
both used only B, D, we would have BD ∈ R
x
. Yet B, D are pointed by their through neighbors
A, E, respectively. Tameness of either would imply solidity of the other by Lemma 7.2. Thus
one beam uses only B, D and the other only C.
Lemma 12.2 (Palettes near a crown). In a sufficiently small punctured neighborhood of x, each
palette is a vertex or edge of L, with the additional possibility ace in the open pentagon.
Proof. By upper semicontinuity the palettes are contained in M
x
. In the full pentagon some
blocker pair has both colors through, even in the exceptional case of two weak colors. The disjoint
tangent hulls of that pair rule out fivefold points approaching x, since common occurrences
approaching x would give a common limiting direction. Nor can there be nearby fourfold points.
On any four colors the blocker pentagon induces a path with three edges. All three pairs would
persist as blockers by Lemma 11.2, contrary to the matching property. At multiplicity at most
three there are no blockers by Corollary 6.12, so persistence also rules out any nearby palette
containing a blocker pair of x.
For D and the open pentagon, disjoint tangent hulls already exclude simultaneous occurrence
of the two colors of each blocker pair near but away from x. The only possible triple left in any
case is ace in the open pentagon. The palette ae alone cannot occur arbitrarily near x, since
at a two-color point these colors have an interface by Lemma 6.4. We would obtain nontrivial
continua in both colors arbitrarily near x, giving ae ∈ E
x
.

12 Crowns and their sectors 67
12.3 Seams through a crown
An edge ab ∈ E
x 
gives common continua arbitrarily close to x. We need a common continuum
containing x. We call such a nontrivial continuum in H
a 
∩ H
b 
a seam for ab at x.
Lemma 12.3 (Seams). At every crown x, each edge of the cycle L has a seam. Every color at
x is pointed. The map from L to the circle of directions sending each color to the center of its
tangent hull and interpolating by shorter arcs on edges has degree one for a suitable orientation
of L.
Proof. We will map small annuli about x to L and use crossings of edge midpoints to find seams.
In the exceptional full pentagon we may lack a tangent hull center for some colors. There the two
prescribed beams will force a crossing and rule out the exception. Once all colors are pointed, a
degree argument will force crossings for every edge.
From crossings to seams. Take a closed annulus A about x in the punctured neighborhood
of Lemma 12.2. We may also take just the part of the annulus between two radial sides. Regard
L as a circle with unit edges. Each palette on A determines a path in L, namely a vertex, an
edge, or the path a, c, e when the palette is ace.
Triangulate A in annulus coordinates and label each vertex with any one of its colors. For
sufficiently fine mesh, the three labels on each triangle lie on one of the indicated paths. Indeed,
if a sequence of triangles shrinks to a point z, eventually all the labels belong to M
z 
, by upper
semicontinuity. Compactness gives the assertion. Interpolate linearly on each triangle in path
coordinates. In particular, a side with labels a, e maps along the path through c, even if none of
the triangle’s vertices bears the label c. The prescriptions agree on common sides, so this gives a
continuous map f : A → L. For triangles shrinking to z, eventually their entire images lie in the
path of M
z 
.
An edge midpoint of L misses the images of triangulation vertices. Its preimage in each
triangle it meets is a segment joining two sides in their interiors. On each such side the map
crosses the midpoint strictly monotonically in a path coordinate, even on a side mapped through
c from a to e. Thus one segment ends at the crossing from each incident triangle. The full
preimage consists of polygonal cycles and arcs with ends on the boundary.
Fix a set of edge midpoints. Suppose the inner boundary crosses these values an odd number
of times in total, with no preimage on either radial side if present. Arcs with both ends on
the inner boundary account for an even number of crossings. Thus one of the midpoints has a
preimage arc joining the inner and outer boundaries.
If this test succeeds for arbitrarily fine meshes on A, take a sequence with mesh tending to
zero and with the same midpoint selected throughout, possible by finiteness. A subsequence of
the joining arcs converges in Hausdorff distance to a continuum meeting both circles. At every
point z of the limit the palette path contains the midpoint, so z has both colors of the edge. In
particular, if the two labels a, e persist on shrinking sides, the limiting palette must contain c as
well, by Lemma 12.2.
Now keep the outer radius fixed. If the test succeeds in this way for inner radii tending to
zero, pass again to a subsequence with the same edge and take a Hausdorff limit of the continua.
Both colors are closed, and the limit contains x and meets the outer circle. We have a seam for
one of the tested edges.
Eliminating the two weak colors. Suppose we are in the exceptional full pentagon with
B, D weak. Use just the part of the annulus between a ray in the beam using only B, D and a

68 The chromatic number of the plane
ray in the beam using only C, taking the outer radius small enough and triangulating with these
radial sides. The first side maps into the edge BD and the second to C. In the interface order
C, E, B, D, A, C, the midpoints of EB and DA separate BD from C. Thus the inner boundary
arc crosses these two values an odd number of times in total, and neither occurs on the radial
sides. The test gives a seam for EB or DA. One of B, D is therefore through, a contradiction.
The degree on the full annulus. We now know that all colors are pointed. We use their
full tangent hulls, since one color might still be weak. Consecutive colors on L have intersecting
hulls, since an interface edge gives common points approaching x and hence a common limiting
direction. The centers of these hulls are therefore less than π apart. Let g be the map from L to
the circle of directions obtained by joining successive centers by the shorter arcs.
For a sufficiently small outer radius, each color at each z ∈ A has its assigned center strictly
within π/2 of the radial direction (z − x)/|z − x|. Otherwise a limiting tangent at x would be at
least π/2 from the center of its hull. The same bound holds for the image under g of the whole
palette path at z, since an open semicircle contains the shorter arc between any two of its points.
Thus, for sufficiently fine mesh, g ◦ f stays strictly within π/2 of the radial map throughout
A. Indeed, any sequence of exceptions for meshes tending to zero would have a subsequence
converging to some z ∈ A, with images eventually in the image of its compact palette path.
Parametrize the inner circle counterclockwise. Normalized linear interpolation gives a homo-
topy from g ◦ f to the radial map, so the composite has degree one. The two degrees multiply, so
each has absolute value one. Orient L to give g degree one. Each edge midpoint is then crossed
an odd number of times on the inner circle, since the signed crossing count is the degree of f
there. Applying the test separately to each midpoint gives all the required seams.
12.4 Choosing sectors and pinning seams
We now choose a boundary direction for each edge of L. The sector between two successive
boundaries will lie in the convex hull of the corresponding through tangents. We make no
assumption that each ray in the sector is itself a through tangent or carries the color.
Theorem 12.4 (Sector Theorem). At every crown x the direction circle can be covered by
consecutive closed intervals, called sectors, with disjoint interiors. They occur in the positive
order of L from Lemma 12.3, one for each color of M
x
. Each sector has length strictly between 0
and π and is contained in the through hull of its color. All colors at the crown are solid, and
all their contacts there are signed. For a contact at x with y, the entire sector of that color has
nonnegative projection on y − x for near, and nonpositive projection for far.
Proof. 
Every color is through by Lemma 12.3. Thus the full tangent hulls are disjoint across
blocker pairs by Lemma 12.1. Even the through hulls intersect for consecutive colors, since a
seam gives common through tangents.
Index the colors by i modulo m = |M
x
| in the positive order of L. Lift their through hulls to
real intervals I
i 
= [l
i
, r
i
], i ∈ Z, making successive intervals overlap. Then
I
i+m 
= I
i 
+ 2π.
Indeed, lift the full hulls first. For two consecutive hulls the overlapping lift of the second is
unique once the first is fixed, since their lengths sum to less than 2π. The lifted centers then
differ by less than π, so they follow the shorter arcs of the map in Lemma 12.3. Its degree gives
the stated translation. The through hulls inside these lifts must also overlap successively, since
they intersect on the circle and no other translates can meet.

12 Crowns and their sectors 69
I
p
I
a
I
e
I
q
I
p 
+ 2π
I
c
l
c 
r
c
p 
a c e 
q p
Figure 8: One turn of the lifted through hulls in the open pentagon, shown schematically. Dashed guides
mark the chosen boundaries in successive overlaps. The bottom strip gives the sectors. The hulls of a and
e may overlap, so independent choices of the two boundaries of c could reverse their order. Using all of I
c
avoids this problem. The two pieces labeled p meet across the cut.
We must order the two overlaps on either side of each color. From I
i+2 
to I
i+m 
there are at
most two intervening intervals, each of length less than π. Successive overlaps give
r
i+2 
≥ l
i 
+ 2π −
i+m−1
∑
j=i+3
(r
j 
− l
j 
) > l
i
.
If colors i and i + 2 form a blocker pair, disjointness now forces r
i 
< l
i+2
. Thus any choices of
boundaries in I
i 
∩ I
i+1 
and I
i+1 
∩ I
i+2 
enclose a positive interval in I
i+1
.
The only possible exception is the middle color c of the open pentagon. Write p, a, c, e, q in
positive order, exchanging a, e if needed, and use the color names to index these five successive
lifts. As Figure 8 illustrates, I
p 
lies strictly before I
c 
by the inequality just proved. Since I
a 
meets
both, it contains l
c
. Similarly I
e 
contains r
c
. Choose these two endpoints as the boundaries for c.
The interval I
c 
has positive length because c is solid by Theorem 11.1. We can now choose all
remaining boundaries arbitrarily in the respective overlaps, repeating the choices by translation
through 2π.
Each resulting sector has positive length and lies in a through hull of length less than π.
Hence each color has noncollinear through tangents, proving solidity. An unsigned contact would
force all through tangents to be perpendicular to a single direction. This is impossible, and the
projection inequalities extend from the through tangents to their circular convex hull.
In particular, if a color has through hull [l, r], then its near contact directions are confined,
modulo a turn, to
[r − π/2, l + π/2].
Its far contact directions lie in the antipodal interval. These intervals have angular separation
r − l > 0. Thus at a fixed crown a limiting contact of a given color retains its sign.
Corollary 12.5 (Seam Pinning). Let a, b be consecutive colors at a crown x.
1. If
 a has a near contact in a direction, b cannot have a near contact in the opposite direction.
2. If a, b both contact with y with opposite signs, their common sector boundary is perpendicular
to y − x. Every seam for ab lies on S(y) and contains an arc starting at x in that boundary
direction. In particular there is at most one such y for this pair.

70 The chromatic number of the plane
Proof. A seam belongs to the through component of each color, so for a near contact it lies in
the closed disk about the contact point, and for a far contact in the closed exterior. Two closed
unit disks about opposite neighbors meet only at x. They cannot both contain a seam.
For opposite signs toward the same y, the seam is confined to S(y). The common sector
boundary has zero projection on y − x, since it belongs to both sectors. Every tangent to
the seam at x is perpendicular to y − x and belongs to both through hulls. Neither hull can
contain antipodal directions, so the only possible tangent is the common boundary direction.
The nontrivial connected subset of the circle thus gives an arc from x in that direction. Two
distinct unit circles cannot contain the same such arc.
Lemma 12.6 (Local finiteness of crowns). Every compact set contains only finitely many crowns.
Proof. An accumulation point would have multiplicity at least four and could not itself be a
crown by Lemma 12.2. It would therefore be a point z of type S, say with palette abcd and
blocker ab. The crowns approaching it would eventually have type D and the same palette. By
Lemma 11.2, ab remains a blocker there, so cd must be the other blocker. But cd ∈ R
z 
by the
beams from ab. The Probe Lemma (Lemma 7.3) makes the common locus of c, d dust near S(z)
off the circle itself. A regular reading cd on a sufficiently close, distinct unit circle would give a
common subarc off S(z).
12.5 Excluding triple blockers
We now use the sectors to construct a perturbation at the two ends of a unit segment. We first
record how the sign information controls possible changes near the crown.
Lemma 12.7. Let J be a closed subinterval of the interior of the sector of color u at a crown x.
For all sufficiently small t > 0 and every unit direction v ∈ J, the circle S(x + tv) misses H
u
.
Proof. Otherwise take t
j 
↓ 0, v
j 
∈ J and p
j 
∈ H
u 
with |p
j 
− x − t
j 
v
j 
| = 1. By compactness we
may assume v
j 
→ v ∈ J and p
j 
→ p, giving a contact with p at x. For a near contact we have
v · (p − x) > 0, since v is interior to the sector, and |p
j 
− x| ≤ 1 eventually. Thus
|p
j 
− x − t
j 
v
j 
|
2 
= |p
j 
− x|
2 
− 2t
j 
v
j 
· (p
j 
− x) + t
2
j 
< 1
for large j. For a far contact the projection is strictly negative, |p
j 
− x| ≥ 1 eventually, and the
squared distance is strictly greater than one. Both alternatives are impossible.
Theorem 12.8 (All blockers are pairs). Every blocker in the chosen cover consists of two colors.
Proof. Recall the countable list of local closed events used to choose our cover in Section 5. For
this argument we included the following events in that list. For each closed rational ball K,
rational angle θ in a fixed coordinate system and three specified colors, take the event that some
z ∈ K has multiplicity at least five and z + (cos θ, sin θ) has all three specified colors. These
events are local and closed by compactness of K.
We will erase one of the three colors at the specified angle while preventing any other point
of K from becoming a fivefold witness.
Suppose a triple occurs as a blocker at x. By Corollary 6.12, M
x 
contains at least two further
colors, so x has type P. On the regular arc witnessing the triple, take a point y such that
1. all contacts at y are with x,
2. neither direction perpendicular to n = y − x is a sector boundary or an endpoint of a
through hull at x,

12 Crowns and their sectors 71
3. n has rational angle θ.
Indeed, contacts at a regular point of the arc must be radial by straddling. Directions with an
outward contact form a relatively closed nowhere dense set by the No Burst Lemma (Lemma 6.9).
The second condition removes only finitely many more directions.
The three sectors at x corresponding to the triple lie strictly in their respective signed
semicircles. Both signs must occur, since the two sides of S(x) near y must be covered using
only the triple. The two perpendicular directions lie in the interiors of the two remaining sectors,
one in each since both widths are less than π. These two sectors separate the triple sectors into
two consecutive blocks, one in each open semicircle. Thus the two colors of the majority sign are
consecutive. Choose one of them, u, avoiding a, e in the open pentagon. This is possible since
a, e are not consecutive. Denote the other majority color by w. Our aim is to replace w by u on
the majority side near y.
Removing unwanted tangents at the center. Before painting near y we must exclude
unit-distance obstructions of color u near x. Its through hull lies in the closed majority semicircle
and neither endpoint is perpendicular to n. Thus all through tangents have the strict majority
sign on n. Points of H
u 
in other components might approach x in directions that fail this strict
inequality. Call the tangents of u failing it ghost directions. They form a compact set disjoint
from the sector of u. None is a boundary of two other sectors, for then three full tangent hulls
would intersect. By disjointness across blocker pairs the triple could only be ace in the open
pentagon, with u = c by our choice. The two other colors a, e are not consecutive and so have no
common sector boundary.
Thus the ghost directions lie in the interiors of the other sectors. In each such sector containing
any of them choose an open angular interval covering them there, with closure inside the sector
interior. This is possible by compactness, and the chosen closures are pairwise disjoint. In
the corresponding small beams at x use the respective sector colors. Lemma 12.7 makes these
changes safe against the old colors, and we make the total region of change have diameter less
than one. As in the perturbation argument of Section 6, color on the dense open set off the
boundaries and take closures of the color classes there. The result is a regular cover. No beam
was painted with u, so its new closed set is contained in H
u
. Every limiting direction of points
of this new set approaching x from off x has the strict majority sign. Indeed, a sequence with a
ghost direction as its limit would eventually lie inside one of the repainted beams.
Changing the regular reading. Work in the perturbed cover. Color u is now available
throughout a sufficiently small patch on the open majority side of S(x) near y, the inside for near
and the outside for far. Indeed, if points q
j 
on this side tending to y had unit obstructions p
j 
of
the remaining color u, then p
j 
→ x. Every subsequential limit must be x by the first condition
on y and the fact that u has only shrunk. We have p
j
̸
 
= x since q
j 
/∈ S(x). Pass to a subsequence
on which (p
j 
− x)/|p
j 
− x| converges. For the near sign the limiting projection on n is positive, so
|q
j 
− p
j 
|
2 
= |q
j 
− x|
2 
− 2(q
j 
− x) · (p
j 
− x) + |p
j 
− x|
2 
< |q
j 
− x|
2 
< 1
eventually. For the far sign both inequalities reverse. This proves the availability claim.
Fill the open majority side inside a sufficiently small ball about y with u, again working off
the boundaries and taking closures. The patch has diameter less than one. Originally w could
occur near y only on the closed majority side, and the first perturbation was confined near x.
Thus no interior of w is retained in a neighborhood of y, and w disappears from y.

72 The chromatic number of the plane
Contradiction to persistence. Fix a small rational closed ball K containing x in its interior,
disjoint from the patch at y, and so small that the original multiplicity on K \ {x} is at most
three by Lemma 12.2. Each point there gains at most one color because the beams have disjoint
angular closures. Consequently x is the only possible witness left in K for the specified event,
and at angle θ it has lost w from the reading.
Let the beam heights tend to zero and choose the patch radius after each beam perturbation
so that it too tends to zero. The covers converge to the original one. Indeed, all old interior points
away from x, y survive eventually and are dense in their respective closed colors. Conversely,
colors added near either point were already present at that point. The changes are supported in
a fixed bounded set, yet the original closed event fails throughout this sequence. This contradicts
the Persistence Principle (Proposition 5.7).
13 Pipes and simultaneous angular interpolation
A mesh in Section 9 samples any finite list of directions. We now want to compare several such
tests, even when the directions for one test depend on the readings in another. We shall choose
samples once for all centers and all directions. On finitely many circles we will then be able
to follow the readings from one angle to another by finitely many simultaneous steps. At each
step the outgoing word of samples must match the incoming word at the next step. The actual
readings in between may change arbitrarily often.
To compare two directions at a crown, we must also know how a change of reading in one
direction constrains the point a unit away. We shall specify a finite record of these constraints
for each direction.
13.1 Joint readings and jumps
Fix an orientation and a choice of sectors at every crown as in Theorem 12.4. Return to angular
units of 60
◦
. We now distinguish a hexagon of directions from a choice of its first direction. An
angle θ ∈ R/6Z retains the first direction, as in the ordered readings of Section 11. Its phase
in R/Z forgets this choice. With θ as slot zero, the six angular slots of its phase are θ + j,
j = 0, . . . , 5. We use real lifts to compare angles and write d(θ) for the unit vector in direction θ.
For a finite list X of centers, the joint word at θ is
W
X 
(θ) = 
(
(M (x + d(θ + j)))
5
j=0
)
x∈X 
.
We read this word only when all the indicated points are regular on their respective circles. Its
domain is dense and open, and it is locally constant there. Write W
X 
for its finite set of values.
Increasing θ by one rotates each six-letter word by one position, with the old slot 1 becoming
slot 0.
At each center x and angle θ we shall choose two letters ℓ
x
(θ) and r
x
(θ), sampled on the
rails of S(x) approaching θ from below and above, respectively. We call them the left and right
samples. Write W 
−
X 
(θ) and W 
+
X 
(θ) for the joint words formed from the left and right samples,
respectively, using the same slots as above. We call the transition W 
−
X 
(θ) → W 
+
X 
(θ) a jump,
allowing equal words.
Lemma 13.1 (Simultaneous interpolation). There is a single choice of samples on all unit
circles with the following properties for every finite list of centers X.
1. 
Synchronization. For each θ and each sign, there are arbitrarily small ε > 0 for which
W
X 
(θ ± ε) is defined and equals W 
±
X 
(θ). The same shift works for all centers in X and all
six slots. Shifts for distinct phases or opposite signs need not agree.

13 Pipes and simultaneous angular interpolation 73
2. Interpolation. For any a < b ≤ a + 1 there are angles
a = a
1 
< a
2 
< · · · < a
n 
= b, W 
+
X 
(a
i
) = W 
−
X 
(a
i+1
) (1 ≤ i < n).
At most |W
X 
| − 1 intermediate angles are needed.
Proof. 
Fix one phase and one side. For each finite list X, the requirement that the sampled joint
word occur arbitrarily close on that side is a closed condition in the product of finite discrete
alphabets over all centers and slots. It depends on only finitely many coordinates. For finitely
many requirements, take the union of the lists, approach the phase through joint regular readings,
and pass to a subsequence with constant word. Compactness of the product gives synchronized
samples on that side at every center.
Moreover, we can prescribe any one joint word on a finite list if it occurs arbitrarily close on
the given side. At each shift realizing the word, its letters persist on a neighborhood of that shift.
We can therefore perturb the shifts slightly to achieve simultaneous regularity at any finitely
many additional centers, and use the same compactness argument. The two sides can be treated
independently. Changing slot zero at this phase simply rotates the words.
Reaching a prescribed word. We shall arrange one further property. For every X, every
partition W
X 
= A ⊔ B, and every s < t ≤ s + 1 with regular joint readings in A at s and in B at
t, require a jump
W 
−
X 
(u) ∈ A, W 
+
X 
(u) ∈ B at some s < u < t. (14)
We first show why this suffices. Start at angle a with the set A = {W 
+
X 
(a)}. For each word in
A we keep a path to it from W 
+
X 
(a), initially the empty path. A path uses jumps in increasing
order after a and up to the current angle, each jump starting with the word reached so far. The
right word at the current angle belongs to A.
If W 
−
X 
(b) /∈ A, synchronization gives regular readings in A arbitrarily close on the right of
the current angle, and readings outside A arbitrarily close on the left of b. Choose them in this
order. Property (14) supplies a later jump before b from a word in A to a new one. Advance to
its angle, add its right word to A, and obtain a path there by appending the jump to the path
for its left word. All earlier paths remain available, since a path may skip jumps. Each step adds
a distinct word, so after at most |W
X 
| − 1 steps we can use a retained path to W 
−
X 
(b). Inserting
the angles of this path between a and b gives the assertion.
Realizing the jumps simultaneously. To achieve (14), fix one such requirement and consider
closed subintervals of [s, t] with regular endpoint readings in A then B. If in any such interval all
regular A-readings precede all regular B-readings, there is a unique cut between them by density.
It is interior by local constancy at the endpoints. Synchronization alone forces the required jump
at that cut.
Otherwise, in every such interval we find a B-reading followed by an A-reading. Together with
the endpoints these give two disjoint closed subintervals, each again starting in A and ending in
B. Each subinterval can be shortened arbitrarily while retaining this property. Indeed, partition
it with arbitrarily fine mesh using regular joint readings, and take two successive partition points
where the part changes from A to B. Iterating gives a binary tree of nested intervals with
lengths tending to zero. Distinct branches have distinct limits. No branch limit is an endpoint
of one of its intervals, since both parts accumulate at the limit and the endpoints are regular.
Consequently the left endpoints along that branch approach the limit from the left in A, and the
right endpoints from the right in B. By finiteness we can prescribe a joint cluster word of the

74 The chromatic number of the plane
required type on each side. This gives continuum many candidate angles in (s, t), all of distinct
phases.
There are at most continuum many requirements. Well-order them in the initial ordinal of
their cardinality, so that fewer than continuum many phases have been assigned at each stage. A
forced jump needs no choice. In the other case choose a candidate at a still unassigned phase
and extend the prescribed words there to synchronized samples for all centers as above. Finally
choose synchronized samples at the remaining phases. Every requirement now holds.
In particular, any r ≥ 1 prescribed distinct phases extend to a cyclic list of at most r|W
X 
|
phases with matching successive words. Apply the lemma in each gap, remembering the slot
shift when the lift has advanced by one. We can include a witness to every regular letter at every
center in X by first prescribing a phase from the interior of an arc on which it occurs. We can
also make the gaps arbitrarily small by prescribing a fine mesh. Count all these prescribed phases
in r before applying the bound. This construction requires no bound on the number of changes
of the actual readings. Reversing the orientation reverses the order of traversal, interchanges
left and right, and reverses the order of the slots. Thus the same choices, expressed in the new
coordinates, still give matching jumps.
13.2 Nodes and active edges
Fix these samples for the remainder of the proof. The points of multiplicity at least three are our
nodes. The classification in Sections 11 and 12 gives the following four types. A node’s signature
consists of its type and the indicated color data.
Type Multiplicity Color data Standard data
D 4 cyclic sector order ABCD
P 5 cyclic sector order ABCDE
T 3 palette as a set ABC
S 4 blocker pair, then the remaining pair AB, CD
The crowns are the nodes of types D, P. At type P the signature omits any information about
a missing diagonal. A color permutation can put any one node in its standard signature. The
standard letters are fresh local names. At crowns they run in sector order, so AC is a diagonal
in both standard cycles. Reflection reverses the cyclic orders at crowns and exchanges the two
samples at every angle.
Let x be a node and y = x + d(θ). The letters at x toward y are ℓ
x
(θ), r
x
(θ). Both are subsets
of M
y 
by closedness. By the Clean Arc Rule of Section 6 and Theorem 12.8, each is either a
singleton outside M
x 
or a blocker pair at x. In particular, distinct letters are incomparable under
inclusion.
A change between the two letters at a crown can exhibit a blocker at either end of the unit
edge. Even a change between two outside singletons can display a blocker at the far end. In
these cases we will keep data from both ends together.
Definition 13.2 (Active edge). A unit edge is active if, from at least one end x toward the
other end y, the following holds. The point x is a crown, its two letters differ, and either at least
one letter is a blocker at x or both are singletons whose union is a blocker at y.
Both ends of an active edge are nodes. In the first case the two letters together give at least
three colors at y. In the second case a blocker requires at least four colors at its center.

13 Pipes and simultaneous angular interpolation 75
We call the record at x in direction θ a pipe. It includes the two letters for this slot of the
jump. The additional data depend on the activity of the edge.
• On a quiet (inactive) edge we keep the signature at x and the two letters there. If x is a
crown we also keep the set of colors in these letters that give near contacts from x to y.
This set is empty by convention at a noncrown.
• 
On an active edge we keep the signatures and the two letters at each end, read toward the
other end. We keep the set of all colors in M
x 
∩ M
y 
giving near contacts from a crown end.
The signs agree when both ends are crowns, by Section 12.1. At each end we also keep the
tokens and heat bits defined below.
On a quiet pipe the token list is empty and both heat bits are zero. The two active pipes on an
edge are linked. Either one determines the other by exchanging the ends, retaining the order of
the letters within each end.
13.3 Tokens and heat
Suppose a pair occurs on regular arcs of S(x) arbitrarily close to y. The arcs give an interface at
y. To count such occurrences at many crowns we need to know whether the same interface at y
can account for several centers x.
Lemma 13.3 (Token bound). Let x be a crown and y ∈ S(x). A pair p occurs as a regular
reading on S(x) arbitrarily close to y if and only if p ∈ E
y 
and its two colors give contacts of
opposite signs from x to y. For fixed y and p, at most one crown x ∈ S(y) has this property.
Proof. Regular readings of p give common arcs of its colors arbitrarily close to y, hence p ∈ E
y
.
At each such reading both contacts from x are signed. They have opposite signs, since only these
two colors occur nearby and both sides of S(x) must be covered. Pass to a subsequence with the
same signs. Since the crown x is fixed, the separation of near and far contact directions proved
after Theorem 12.4 gives the same signs at the limit y.
Conversely, opposite signs confine the common locus of the two colors near y to S(x). Indeed,
one color is confined to the closed disk and the other to its closed exterior by the Straddle Rule
(Lemma 6.1). If p ∈ E
y
, this common locus contains nontrivial continua arbitrarily close to y.
Each contains a nontrivial circular arc. Regular points of S(x) are dense in this arc and have
palette exactly p there by Theorem 12.8. A second such crown would confine the same common
locus to two distinct unit circles, whose intersection cannot contain an arc.
On an active edge xy with x a crown, we say that y pays x a token labeled p for each pair in
Lemma 13.3. The test uses all accumulating regular readings on either side, including pairs that
neither chosen sample displays. We record each token at its recipient x in both linked pipes. For
a fixed node y and pair p, at most one incident edge can spend that token from y. This is the
bound we shall use to count occurrences in Section 17.
The remaining data compare the active edge with the two adjacent angular slots. At a node
x take ϕ = θ ± 1. The two left letters at θ, ϕ are disjoint, as are the two right letters. Indeed
a common realizing shift places the two regular readings at the ends of a unit chord, so the
disjointness observation after Lemma 6.10 applies. Across the jump the letters can intersect. We
say the two angles form a swap if
ℓ
x
(θ) ∩ r
x
(ϕ)̸ = ∅ and ℓ
x
(ϕ) ∩ r
x
(θ)̸ = ∅.
At each end x of an active edge xy, let θ point from x to y. The two heat bits at x are indexed
in order by −1, +1. Set them by the following rules.

76 The chromatic number of the plane
1. Suppose both multiplicities are four and M
x 
∩ M
y 
contains a pair belonging to neither E
x
nor E
y
. For s ∈ {−1, 1}, set bit s if some blocker pair at x disjoint from M
y 
occurs as a
regular reading on S(x) arbitrarily close to angle θ + s.
2. Suppose x has type P, y has type D, and both letters at y toward x are singletons. Set
both bits at x if θ participates in a swap there.
All bits not set by these rules are zero, including those on quiet pipes. Reflection exchanges the
two bits.
For example, suppose the ends of an active edge have sector orders ABCD at x and AECF
at y in the same color names. Their common pair AC is a diagonal at both crowns and hence
absent from both interface graphs. The first rule asks separately at each offset of 60
◦ 
from xy
whether the other diagonal BD accumulates as a regular reading on S(x). At y it asks the
same question about EF at the two offsets from yx. This can distinguish the ends even though
the common diagonal is the same, as we shall see in Lemma 28.13. The second rule uses only
the chosen samples for its swap test. A swap at either offset suffices to set both bits under its
hypotheses.
13.4 Two directions at a node
We can now compare two pipes at a node while retaining the information they give about
neighboring nodes. Moving a unit step in either direction lets us examine the two axes again at
another corner of a rhombus. For a finite record we keep only the exact slot offset, if there is
one, or the two successive slot offsets between which the turn falls.
Definition 13.4 (Square record). Take a node x and two ordered directions u = d(α), v = d(β).
Call the unit rhombus with corners
0 : x, 1 : x + u, 2 : x + v, 3 : x + u + v
a square, rooted at 0. A corner is reached if it is the root or can be reached from it along active
edges of this square. At each reached corner record the two outward pipes along the incident
edges, in axis order. Leave the other corners empty. Even when u = ±v we use four formal
corners. Coincidence of two corners gives no extra step for reachability, which uses only the
edges 01, 13, 32, 20.
Record also the gap code d at the root. If δ ∈ [0, 6) represents β − α modulo six, define
d =
{
2k δ = k,
2k + 1 k < δ < k + 1, 
k ∈ {0, . . . , 5}.
Each reached corner is a node by Definition 13.2 and the observation following it. Reversing
one axis adds six to the gap code modulo twelve, as illustrated in Figure 9. Reversing both axes
preserves the code. Interchanging the axes or reflecting the plane negates it modulo twelve.
Changing the root to any reached corner preserves the set of reached corners, since activity
is symmetric. In Section 14 we construct a finite table covering all square records up to these
changes of root, permutations of colors, reflections and exchanges of the axes. The table constrains
which pairs of pipes can occur together. The Simultaneous Interpolation Lemma (Lemma 13.1)
constrains how the letters of those pipes can change as the phase advances.

14 Squares and the static reduction 77
d
d + 6
0
1
2 3
u
v
Corner Outward directions Gap code
0 (u, v) d
1 (−u, v) d + 6
2 (u, −v) d + 6
3 (−u, −v) d
Figure 9: A schematic square with gap codes modulo twelve. The arrows show the positive turn from
the first outward direction to the second. At 0 the turn of 70
◦ 
gives d = 3. Reversing the first axis at
1 gives 250
◦ 
and code 9. If only the solid edges are active, the record rooted at 0 contains the pipes at
0, 1, 3. Corner 2 stays empty despite having two reached neighbors.
14 Squares and the static reduction
Fix the cover, sectors and synchronized samples of Section 13. We seek a finite table representing
every square of Definition 13.4 up to symmetry. In particular, at an arbitrary node we will be
able to look up the pipes in any two directions, including equal or opposite directions. The table
can contain additional records. We must show that at least one representative of every actual
record survives each reduction.
We first extend the Fan model to include sectors and signed contacts. This gives a way to
specify a pipe by a conjunction of literals. We use it twice, first to certify lists of individual pipes
and then to enumerate squares. Finally, to reduce the table further, we test whether individual
parts of a square are compatible with interpolation between fixed angles.
14.1 The Regal model
The extension in regal.py uses Fan with multiplicity bound five and triple blockers excluded,
as justified by Theorems 10.1 and 12.8. We retain the notation of Section 9, in particular d
i 
for
a mesh direction and 
¯
i 
for its opposite index. The signs t = −1, +1 indicate left and right shifts.
Proposition 14.1 (Regal model). Take any mesh, or any family of meshes in the slots of
Proposition 9.1, with the samples fixed above. The actual vertex and rail observations extend to a
model of regal. At each vertex this extension records whether it is a crown and, if so, the cyclic
order of its sectors. On each edge whose two ends are mesh vertices it records the signed contacts
from either crown end and the blockers accumulating on the rails from either end.
Proof. 
We can choose the color labels and either orientation throughout. Reflection reverses
sector order and interchanges the two samples at every angle. Proposition 9.1 supplies the Fan
assignment with these choices.
Sector boundaries. At a vertex v, let C mean that v is a crown and next(c, e) that color
e follows c in its positive sector order. These variables satisfy the initial clauses of crown by
Theorem 11.1 and Section 12. Indeed, multiplicity at least four requires a blocker, multiplicity
five forces a crown, and a noncrown has at most one blocker. At a crown the colors are solid and
tame. The directed cycle gives each color one predecessor and one successor and orients each

78 The chromatic number of the plane
interface edge exactly once. At most one pair in the palette is neither an interface edge nor a
blocker, and this exception requires multiplicity five.
To find the sector containing the positive perpendicular to a slightly rotated radius, we track
the projections of the sector boundaries. For each (i, t) let u be d
i 
rotated by a sufficiently small
positive amount in sense t. At a crown let a
c
, b
c 
be the unit vectors along the starting and ending
rays of the sector of c. Set
L
i,t 
= {c : a
c 
· u > 0}, H
i,t 
= {c : b
c 
· u > 0}.
Off crowns take both sets empty. The signs stabilize as the rotation tends to zero on its specified
side, since no boundary is perpendicular to u for sufficiently small nonzero rotations. For either
set, passing from i to 
¯
i takes the complement in the crown palette. Also,
next(c, e) =⇒ 
(
c ∈ H
i,t 
⇐⇒ e ∈ L
i,t
)
.
At a crown each set is nonempty since the gaps between successive boundaries are strictly less
than a semicircle.
A boundary ray lies in the corresponding through-tangent hull, an interval shorter than a
semicircle. If its projection is positive, one of the two extreme through tangents has positive
projection. These are fixed tangents, so at least one has positive projection for all sufficiently
small rotations in this sense. This gives the required membership in the fuzzy half F
H
v 
(¯i, t) of
Section 9.5. Indeed the two opposite ranges partition the bins, and (8) excludes the range for
(i, t).
At a crown L
i,t 
\ H
i,t 
consists of the unique color whose sector contains u
⊥ 
in its interior,
where ⊥ denotes positive rotation by a right angle. Indeed, at this ray the projection onto u
changes from positive to negative. The code calls this color tan. Its sector has rays projecting
with both signs onto u. Thus the color cannot have contact in direction u or −u, by Theorem 12.4.
This excludes it from both corresponding rail unions Y
a
, since the exclusion holds for every
sufficiently small rotation on the chosen side. Its closed sector contains the unshifted d
⊥
i 
. Hence
all colors given by tan for either sense at i, together with the tangent colors of bin 2i, have d
⊥
i 
in
their tangent hulls. They contain no blocker pair, by disjointness of the two hulls for a blocker.
None has a tangent in the opposite bin, since the hulls are shorter than a semicircle.
As u turns, each of a
c
, b
c 
projects positively for one open semicircle. The semicircle for b
c
starts later by the sector width, which is strictly between zero and π. Thus the occurrences of c
in L form one cyclic interval in the list dirs of slightly shifted directions. If c is now tan, the
semicircle for b
c 
begins before the one for a
c 
ends. The next step has size less than π, so it cannot
pass right through the semicircle for b
c
. At that step c therefore belongs to L or H, as required.
Contacts and rails. For w = v + d
i 
a mesh vertex, use the near and far sets from v to
w when v is a crown, and empty sets otherwise. At a crown these partition the shared colors.
For a near color the sector has positive width and lies in the closed positive half for d
i
. Its
start therefore projects strictly positively after a left shift and its end after a right shift, giving
membership in L
i,−1 
and H
i,+1
. No through tangent has negative projection onto d
i
. For a far
color use the same statements with 
¯
i.
For any v, pay at i is the union of the pair sets E
a 
of the two rails from v to w. Since all
blockers are pairs, this is precisely the set of accumulating blockers there. If v is a crown, each
such pair has opposite contact signs, and conversely an interface edge at w with opposite signs
from v must occur in pay. Indeed the common locus near w is then confined to S(v), so the
continua witnessing that edge give common arcs. Lemma 13.3 also gives uniqueness of the center
claiming any given pair at w. This applies before we restrict to active edges.

14 Squares and the static reduction 79
Suppose e immediately follows c in positive sector order at v, with c near and e far towards
w. The transition from nonnegative to nonpositive projection puts their shared boundary at d
⊥
i 
.
Corollary 12.5 gives a common arc of S(w) leaving v in this direction. As viewed from w this
is the rail with index 
¯
i 
and sense −1, so both colors belong to its core H
a
. Interchanging the
signs gives sense +1. The same corollary excludes near contacts of consecutive colors in opposite
directions. These facts and token uniqueness verify the remaining clauses of crown and the first
two loops of more.
Forcing a blocker by a transverse intersection. Let z, w be neighbors of v with z − v and
w − v nonparallel. Suppose a pair p is in E
w 
and every regular palette accumulating on either
rail from z to v meets p. We show that p blocks at v and, if v is a crown, belongs to pay towards
w.
Finiteness of the alphabet, density of regular readings and closedness give a short closed
arc I of S(z) with v in its relative interior, covered by the union of the two colors of p. By
transversality we can take I ∩ S(w) = {v} with its endpoints strictly on opposite sides of S(w).
Choose nontrivial continua K
j 
in both colors of p tending to w, with K
j 
⊂ B(w, 1/j). For large j,
one endpoint of I is at distance less than one from every point of K
j 
, and the other is at distance
greater than one from every point of K
j 
. For each x ∈ I at least one of the two conditions
max
y∈K
j
|x − y| ≤ 1, min
y∈K
j
|x − y| ≥ 1
holds by Lemma 6.1, since x has a color common to all of K
j 
. These closed conditions cover the
connected arc and both are attained. They therefore hold simultaneously at some x
j 
∈ I. Thus
K
j 
⊂ S(x
j 
) and x
j 
→ v, since every limit point lies in I ∩ S(w).
For these large j, each K
j 
contains a nontrivial arc. On it a regular reading of S(x
j 
) contains
p, hence equals p by exclusion of triple blockers. So p blocks at x
j 
and the multiplicity there is
at least four. The same multiplicity bound holds at v by closedness. If v is of type S, the x
j
eventually have the same palette as v by upper semicontinuity, and are of type S by Lemma 12.6.
The unique blocker at v persists there by Lemma 11.2, so it equals p. If v is a crown, Lemma 12.2
gives multiplicity at most three in a punctured neighborhood. Then x
j 
= v eventually, and the
common arcs in K
j 
give the required accumulation towards w as well.
A missing interface forces a third shared color. For the last clause of more, suppose
|M
v
| < 4 and two colors shared with a neighbor w do not form an interface edge at v. Connectivity
of E
v 
forces a third color, a cut vertex separating the two. By the Articulation Lemma
(Lemma 6.13), each of the two colors covers an arc through v centered at one of the two antipodal
contacts of the third color. Contacts of either arc color at v must lie on their common normal
line by straddling. Thus w is one of those two contacts and also has the third color.
Agreement across slots. At each fixed vertex the cover and sectors determine the additional
global vertex data. In a fixed direction the eventual projection signs and rail observations there
are also independent of the moving phases. We may therefore choose how small to take the
rotations separately in each slot. This proves the monadic assertion.
14.2 Exact matches and the pipe census
The pipe census and the square enumeration both use the following argument. Work in a mesh
whose initial constraints hold for the configuration under consideration. For each proposal add

80 The chromatic number of the plane
a clause banning an exact match. If the resulting constraints are certified inconsistent, the
geometric assignment must violate some ban. We need to know that the corresponding proposal
then describes the actual data exactly. The other proposals may be arbitrary.
We first check how parts.py matches a proposed pipe on an oriented mesh edge. A signature
starts with its type, and base uses the standard signatures of Section 13, with color sets encoded
by masks. An element of group gives the destinations of the six colors and a sign for orientation.
The list stab for a type is the stabilizer of its standard signature. For every signature s, frames
chooses a positive map from standard to s, taking the identity for a standard signature.
A half of a pipe consists, in order, of the signature, the sorted list of distinct tokens received
at this end, the left and right letters, and the two heat bits in offset order −1, +1. The pipe
tuple has three entries
(source half, recorded near colors, opposite half).
An empty opposite half indicates a quiet pipe. For an actual quiet pipe the token list is empty
and both heat bits are zero. The operation spin exchanges the halves of an active pipe. The
operation turn applies a group element. A reflection reverses the cyclic order at crowns, the two
letters and the two heat bits. We start each cyclic list at its least color and sort the token list
after relabeling.
Lemma 14.2 (Pipe matching). Let e be an End on an oriented edge with both endpoints in the
mesh. Let p have the tuple format above, with signatures in frames, six-bit color masks, sorted
lists of distinct pair masks for tokens and exactly two letters and two Boolean heat bits in each
nonempty half. In the geometric assignment of Proposition 14.1, all literals of e.lits(p) hold if
and only if the source is a node with outward pipe p.
Proof. The literals of code match the exact palette and, for a crown, its directed cycle. For type
S they also match the distinguished blocker and the absence of a crown. Thus the signature is
determined. At a crown distinct letters are incomparable under inclusion, since they are outside
singletons or inside pairs. Consequently testing for a color in the left letter absent from the right
detects a change. A letter meeting the source palette is a blocker. In the remaining case of two
different singletons, openbit tests their union for membership in the neighbor’s G. Applying
this test from both ends gives precisely the active flag of Definition 13.2.
The two ends share this flag and the union of their near sets. For an active pipe, lits matches
both halves and this union. At each crown end it tests all received tokens using the accumulating
pairs, and at any other end it requires an empty token list. The first heat rule, enabled by ice,
tests multiplicity four at both ends and a shared pair missing from both interface graphs. At
each offset the rail pair sets then test for an accumulating blocker disjoint from the opposite
palette, also at a noncrown. The second rule, gift, tests a P end opposite a D end, both letters
at the latter outside its palette, and the two cross-intersections of a swap at either offset at the
former. It sets both bits. For a quiet pipe the match uses only the source half and calm, the
near set at the source restricted to the union of the two letters.
Membership tests for all pair masks determine a sorted list of distinct tokens uniquely. Both
heat bits are tested, also for a quiet pipe, in which case the activity guards force both bits and
all token indicators to be false.
All tuples used for matching satisfy the syntactic hypotheses of Lemma 14.2. For the supplied
file spines, parse uses > to separate the letters, checks the two field lengths and the signature,
and sorts a set of checked pair masks for the tokens. For solver suggestions, get uses here, which
checks the signature returned by read, sorts a subset of the pair keys and takes a truth value for

14 Squares and the static reduction 81
each of the two heat tests. The color masks in both constructions are sums of subsets of the six
distinct color bits. The operations spin and turn preserve this format. A suggestion need not
satisfy any geometric condition in advance. If it matches, the lemma recovers the entire tuple.
We call an orbit representative of an active pipe tuple under changes of coordinates and
exchange of ends a spine. The file spines provides the candidates. For either orientation of each
candidate, norm applies the inverse frame of the source signature. Applying all elements of its
standard stabilizer then produces every copy with that standard source signature. The table Q
for the type assigns the same nonnegative spine index to all these copies, checking agreement on
repeated insertions. The quiet entries have index −1. They use the candidate letters in letters.
At a crown a quiet blocker letter must repeat, with exactly one of its colors near. Otherwise the
quiet crown letters are outside singletons. At types T and S the near set is empty.
Lemma 14.3 (Pipe census). For every node signature s, pipes(s) contains every actual outward
pipe at that signature. The spine index of an active pipe is invariant under changes of coordinates
and reversal, and its spine determines it up to these operations.
Proof. At a standard signature, census takes one phase and uses the origin and its neighbor
in direction zero as stars. It requires the given signature at the origin. For each entry p of the
corresponding Q it adds a ban, the single clause
∨
ℓ∈e.lits(p)
¬ℓ.
The four resulting formulas are certified unsatisfiable in the verification of score.py (Section A).
Place any actual pipe at direction zero in this mesh. Proposition 14.1 gives a model before
the bans, so at least one ban is false in that model. By Lemma 14.2 its entry is exactly the
actual pipe. Applying the positive frame gives the result for any s. The orbit construction gives
the assertion about indices, since two ways of standardizing a signature differ by a stabilizer
element.
14.3 Enumerating square records
The list records in squares.py consists of pairs (d, shape), where d is the gap code at corner 0.
The shape has four rows, one for each corner in the order of Definition 13.4. At a reached corner
the row is the pair of outward pipes in axis order. Elsewhere it is empty. We say that a list has
coverage if it contains each actual record up to color permutations, reflection, exchange of axes
and rerooting at a reached corner.
The mesh sq(d) has the oriented edges 01, 23 in xy and 02, 13 in ab. To see that it
accommodates any actual gap with code d, consider generally a mesh with h phases and the two
axes at indices 0, k. We can prescribe the actual directions whenever
k = sh if d = 2s,
sh < k < (s + 1)h if d = 2s + 1. 
(15)
In the second case place phase k −sh at the actual fractional part of the gap and fill the remaining
phases in order. The routine sq takes (h, k) = (1, s) in the first case and (2, 2s + 1) in the second.
It includes the four corners and, at each one, the neighbors at offsets ±1 from both outward
directions. In the one-phase case it includes all six neighbors. Coincident positions cause no
difficulty since the geometric assignment agrees wherever the mesh identifies positions. We still
determine reachability on the formal four-cycle.

82 The chromatic number of the plane
p
A B
Z
0 1
2 3
Separate component
p
A B
Z
0 1
2 3
Middle edge
p
A B
Z
0 1
2 3
Excluded choice
Figure 10: Choosing the anchor 0 → 1 on the formal four-cycle. Solid edges are active. At left the index
on 23 is irrelevant. In the middle the anchor need not have least index. At right the three-edge path
requires 02 as its anchor.
Lemma 14.4. The list returned by records has coverage.
Proof. Take an actual square. We will put it into one of the meshes used by the enumeration
and check the initial constraints there. In each mesh the solver loop ends with a certificate of
unsatisfiability under all the accumulated bans, by Proposition 8.1 and Section A. Some ban
must therefore be false on our geometric assignment. We check that the record output with that
ban represents our square.
Both root pipes quiet. Only the root is reached. Standardize its signature by a color
permutation, and exchange the axes if necessary to have 0 ≤ d ≤ 6. These are exactly the cases
tried by quiet. Each iteration proposes two pipes and transforms both by the same positive
element of the standard signature stabilizer for the first proposed type. It bans the simultaneous
match for each such element. If the ban for proposals p, q and a positive symmetry h is violated,
the actual pipes are hp, hq by Lemma 14.2. In particular both transformed signatures agree with
the actual root signature. Applying h
−1 
to the actual record recovers the output pair p, q with
the same gap code.
An active edge at the root. We choose an active edge of the root component as an anchor.
We want every reached corner off the anchor to be joined to it by a single active edge. For a
path of length three this requires the middle edge. In every other case we can choose an edge of
least spine index in the component. Rerooting, exchanging axes and choosing coordinates, we
may take the anchor to be 0 → 1 with pipe equal to its spine p, by Lemma 14.3. The routine
active is run for every spine and all twelve gap codes.
Write A, B, Z for the activity flags on 02, 13, 23, respectively. The choice of anchor gives two
restrictions, illustrated in Figure 10.
1. If
 Z holds, then A and B agree. Otherwise the anchor would be an end edge of a path of
length three. In particular we allow Z when both A and B are false, since the opposite
edge then lies outside the reached component.
2. The pipes on 02 and 13 belong to the lists for the two signatures specified by p. If either is
active with a smaller spine index than p, the only possible choice of anchor was the middle
edge of a path of length three. Then A, B hold and Z fails.
These are the initial restrictions in active. The routine tune only changes priorities and
adds definitions before the solver session. Our geometric assignment thus extends to all these
initial constraints.

14 Squares and the static reduction 83
The middle-edge convention lets us read off reachability directly. Corner 2 is reached exactly
when A holds, since a detour through 3 would require B and Z, which imply A. Likewise corner
3 is reached exactly when B holds. Each ban fixes the two proposed pipes a, b on 02, 13 by their
match literals. For each of these that is active, it also fixes the outward pipe along the opposite
edge at the newly reached corner, using end. Thus a violated ban determines the first two rows
as
(p, a), (spin(p), b).
It determines the other rows as well. For example if A holds, the row at 2 consists of the tested
pipe on 23 followed by spin(a), and if A fails that row is empty. The same argument at 3 uses
32 and spin(b) when B holds. These are exactly the rows output by the loop.
Finally good checks membership in the normalized pipe tables, agreement of the source
signatures within each row, and presence of the reverse pipe at the adjacent corner for every
active pipe. All these conditions hold for each actual representative found above. Hence this
filter preserves coverage.
14.4 Interpolation tests and polishing
The enumeration used a fixed list of directions. We can impose additional restrictions on its
records by varying the directions between fixed ones. The monadic formulation lets different
changes of letter have different witnesses while keeping all the observations on the fixed directions.
In polish.py the routine idle takes an even number h of phases. Fix the even phases and
use only formally fixed vertices as stars, so their coefficients at every odd phase vanish. A slot in
the monadic sense of Section 8 now specifies one choice of all the odd phases, each in the open
gap between its two fixed neighbors. We include every such choice. Within one monadic slot
each phase gives six angular slots by the usual turns through 60
◦
. We use the samples fixed in
Section 13.
Lemma 14.5 (Moving phases). For every such mesh the geometric assignment of Proposition 14.1
extends to a model of the wave constraints at all the designated stars.
Proof. At a star, consider a Boolean predicate on letters. The code uses membership of a given
color. For an odd direction index i, write a, b for its truth values on the right sample at i − 1 and
the left sample at i + 1, respectively, using cyclic indices. These are fixed. Write l, r for its values
on the left and right samples at the moving index i. The four observations are in angular order
a, l, r, b.
For positive sign in bit, set the global flag up if and only if (l, r) = (0, 1) in some slot. This gives
the required existential goal. The six clauses require this flag whenever a zero precedes a one in
the displayed sequence in any slot.
Indeed, fix that slot. Interpolate from the first fixed direction to the moving one and from
there to the last fixed direction, using Lemma 13.1. Between a and l, and between r and b, this
inserts sequences of jumps, with successive readings matching. Including the jump from l to r,
we must have a jump from zero to one strictly inside the fixed gap. Its phase can serve as the
moving phase in a witness slot, since we included all choices. This proves the six clauses. For
negative sign the same argument interchanges zero and one.
Finally, for each regular palette at the star, wave requires a slot in which that palette occurs
as a right sample at some odd direction index. It occurs on an open arc, so choose an angle
internal to that arc off the finitely many fixed directions. The corresponding moving phase
realizes the required sample. Each goal may use its own slot.

84 The chromatic number of the plane
Lemma 14.6 (Heat at a swap). At a node of type P, suppose two angles form a swap. If the pipe
at one angle has a heat bit set at this node, the neighbor in the other direction has multiplicity
less than four.
Proof. At type P the only rule producing heat sets both bits. Thus light can test just the first
bit. Suppose the assertion fails. Take the angle with heat as zero and reflect if necessary to
put the other angle at +1. The left and right letters at zero differ. Indeed, if equal, their cross-
intersections in the swap would contradict disjointness of the same-side samples at separation
one. There is only one possible singleton at a node of type P, so one of the letters at zero is a
diagonal of the sector cycle. By cyclic relabeling put the signature in standard form with this
diagonal AC.
These data satisfy the formula in lighting. It uses idle with h = 2 and stars at the node
and the two neighbors, at indices 0, 2. It imposes the standard signature, the negation of light,
and inclusion of mask 5 in one of the two letters at zero. Lemma 14.5 supplies the model,
contradicting the certified unsatisfiability in Section A.
The last reduction, polish, can reject a whole square by testing at most three of its pipes.
Here we impose the proposed match as an assumption. A certified contradiction then rules out
every record requiring that match.
Proposition 14.7 (Square coverage). The table obtained by applying polish to records in
score.py represents every actual square up to color permutations, reflection, exchange of axes
and rerooting at a reached corner.
Proof. 
By Lemma 14.4 it suffices to show that polish retains every actual record in its input.
It tests queries of the form (m, d, p, q, r). Here m ∈ {0, 1, 2, 3} selects the test, p, q are pipes at
one node with gap code d, and r is optional. When present, r is the pipe at the neighbor along
the active pipe p, in the same direction as q.
Queries from a record. Every query generated by cases from an actual record has an actual
occurrence. At corners 1, 2 add six to the original code modulo twelve, and at 0, 3 keep the
code. Taking the second axis first negates this local code. Crossing the first selected edge leaves
the other outgoing direction unchanged, so the other column at the adjacent corner supplies r
whenever requested. In mode three, the repeated pair p, p at gap zero is also a genuine occurrence.
The function normal first applies a positive inverse frame and then takes a minimum over the
stabilizer, negating the gap on reflection. Its additional exchange of axes occurs only in mode
zero, without r. The explicit exchange in mode two also omits r and negates the gap. The tests
flank and bill select which of these queries to try. Their selection requires no inference about
realizability.
The test meshes. For mode one with d̸ = 4, test uses the static mesh sq(d). In all other
cases it uses idle with
h =
{
2 d even,
4 d odd, 
k = dh/2.

15 Unit neighbors and complementary live triples 85
In this moving mesh, (15) allows the actual directions at indices 0, k, both even. The following
table gives the stars as displacements from the origin. All are fixed.
Mode Stars in the moving mesh Pipes tested
0 0, d
0
, d
k 
p, q
1 (d = 4) 0, d
0
, d
k
, d
0 
+ d
k 
p, q, r
2 0, d
0 
p, q
3 0, d
0 
p, p
Only mode one requests the third pipe r. In either mesh it is read at the neighbor reached along
the first axis, looking in the direction of the second. Mode one also imposes four light clauses at
the root, one for each axis and each offset ±1. Both meshes include the corresponding neighbors,
so Lemma 14.6 applies.
Preservation under deletion. Proposition 14.1 and, in the moving case, Lemma 14.5 apply.
The queried edges have fixed endpoints and fixed directions. In a moving mesh, adding 3h or
±h preserves even parity, so the opposite and offset directions used to match the pipe data are
fixed as well. The match uses only the intrinsic data of fixed vertices, the signs on these fixed
incidences and the samples and accumulating palettes on fixed rails. In particular the heat tests
use the pair sets derived from the accumulating palettes at the fixed offsets. All these variables
and their Boolean combinations are global, and Lemma 14.2 makes every assumption true in this
model. By Proposition 8.1 the solver cannot certify a clause of their negations in group_test.
Only a certified False puts a query in the set of wins, so no query from this record can remove
it. This proves coverage.
There is one more geometric restriction we can impose on this table. In a nondegenerate
square two active pipes at one corner tell us the signatures of both its neighbors. We now show
how these signatures can force the opposite corner to be reached.
15 Unit neighbors and complementary live triples
Suppose two points of multiplicity at most four carry complementary live triples and their unit
circles cross. We will show that the crossings are crowns and that all four sides of the resulting
rhombus are active. We shall use this implication twice, first to restrict the square table in
Section 16 and later to prove that points carrying complementary live triples must be at least
two units apart (Corollary 28.7).
The first step is to exclude a particular pair of unit neighbors of type S.
We use the tests in lady.py. Each call to contradict checks that ask returns False with
no assumptions. Thus each such formula is unsatisfiable by Proposition 8.1 and the computation
in Section A. By Proposition 14.1, we may form a static mesh from any finite list of distinct
phases in cyclic order, taking the samples of Section 13. In particular we may first interpolate,
then select several jumps of the resulting path and test their samples together. The mesh need
not contain the intervening jumps, and distinct formal positions may represent the same point.
By default, mesh(h) uses regal with h phases and two stars, at the origin and one unit away
in direction 0. For the first test we use its moving version, idle, with the wave constraints of
Lemma 14.5.

86 The chromatic number of the plane
15.1 Two points with the same remaining pair
At a point v of type S, write K
v 
for the pair of colors left in M
v 
after removing its unique
blocker. In the geometric assignment, K(v,p) says that v has type S and K
v 
= p. Indeed, it
requires p ⊆ M
v
, that v is not a crown, and that a blocker pair at v is disjoint from p. This
forces multiplicity at least four, and among noncrowns only type S can have that multiplicity.
Lemma 15.1 (Kings). If x and y are points of type S at unit distance, then K
x
̸
 
= K
y
.
Proof. 
Suppose otherwise. Relabel so that the blocker at x is AB and K
x 
= K
y 
= CD. Take
angle 0 in the direction from x to y. We follow the four tests in kings. The first two constrain
the positions of the blocker letters in the sampled words. We shall encode these positions by a
mask. Even when the mask stays the same, the singleton letters may change. The last two tests
force particular changes on a single joint interpolation and then rule them out.
The initial words. Write L
−
v 
(θ) = ℓ
v
(θ) and L
+
v 
(θ) = r
v
(θ) for the left and right letters at
angle θ on S(v). For ε ∈ {−, +} set
μ
ε
(θ) = 
∑
0≤j≤5
L
ε
x
(θ+j)=AB
2
j 
.
These masks record slots within a word. In mask it suffices to test membership of A, since the
only possible letters at x are AB, E, F by the Clean Arc Rule. The condition head(f,m) specifies
the signatures (AB, CD) and (EF, CD) at x, y, respectively, and μ
−
(0) = μ
+
(0) = m.
The first test fixes the phase of the direction xy and lets a second phase vary in (0, 1), using
idle with stars at x, y. It imposes the signature of x and K
y 
= CD, and excludes both heads 36
and 18. All these conditions concern fixed data. If both heads failed, the assignments over all
choices of the varying phase would give a model, contrary to the test. Thus the blocker at y
is EF . We may take the head to be 36 by reflection, which interchanges the sample sides and
sends the slots {1, 4} of mask 18 to the slots {5, 2} of mask 36.
At every angle the two centers now give the same masks if we count AB at x and EF at y.
Indeed, the possible letters at y are EF, A, B. The samples in the same direction and on the
same side at the two centers are disjoint by the unit translation comparison of Section 9. Thus
AB at x leaves only EF available at y, and EF at y leaves only AB at x.
Two bits. To distinguish the singleton letters we watch one slot at x and the opposite slot at
y. Define β
ε
(θ) = (β
ε
0
(θ), β
ε
1
(θ)) by
β
ε
0
(θ) = 1
{L
ε
x
(θ)=F }
, β
ε
1
(θ) = 1
{L
ε
y 
(θ+3)=B}
.
Slots 0 and 3 are absent from 36. Hence the two letters tested at 0 on the left are singletons.
Exchanging E, F and A, B independently as necessary gives β
−
(0) = (1, 1). Together with head
36 this is the normalization split.
One further symmetry preserves the normalization. Interchange x, y, add 3 to the reference
direction, and exchange A with E and B with F . This interchanges the two bits and rotates
each mask by three slots, fixing the masks 36, 0, 18.
The sequence of masks. Apply Lemma 13.1 jointly at x, y from 0 to 1. At each interpolation
angle θ use the slots θ + j in order of j. Thus the path starts with μ
+
(0) = 36 and ends with
μ
−
(1) = 18, since at 1 the new slot j is the old slot j + 1 modulo six.

15 Unit neighbors and complementary live triples 87
mask 36 mask 0 mask 18
0 
b 
a 
1
s
slot 0 : 0 → 1
t
slot 5 : 0 → 1
β
+
(b) = β
−
(a)
Figure 11: On the finite joint interpolation the blocker mask changes only at b and a. Two singleton
changes at x are marked at s and t. They introduce F in slots 0 and 5, hence at angles s and t − 1,
respectively. The last position 1 returns to phase 0 with the slots shifted.
The second test uses a static mesh with phases 0, θ, for any one interior jump at θ. Put
D
0 
= {1, 2, 8, 9, 10, 16, 17}, the set sink in the code. The test asks for a violation of one of five
restrictions. The first four give the possible destinations of a jump according to its starting mask.
μ
−
(θ) 36 0 18 in D
0
allowed μ
+
(θ) {36, 0} {0, 18} ∪ D
0 
{18} D
0
The fifth restriction rules out a jump 0 → 0 with β
−
(θ)̸ = β
+
(θ), where eq tests equality of the
two bits coordinatewise. The test excludes all five violations at every interior jump. It gives no
restriction on jumps starting outside the displayed classes, but we will never have to consider
such a jump.
Consecutive jumps are linked by equality of the intervening words. Starting at 36 we can
therefore reach only the entries listed in the table. Once in D
0 
we could never reach 18. After
deleting repetitions, the mask path is consequently
36 
b
−−→ 0 
a
−−→ 18, 0 < b < a < 1.
Between b and a the interpolated word has no blocker letter. All intervening 0 → 0 jumps
preserve both bits, so β
+
(b) = β
−
(a). These two jumps and this equality give precisely the
conditions in waves.
Two further jumps. For bit j ∈ {0, 1} the condition clash means
β
+
j 
(0) = 0, β
−
j 
(b) = 1, β
+
j 
(a − 1) = 0.
In the mesh with phases 0, b, a, the third test imposes waves and forbids both clashes. Its
unsatisfiability forces a clash on at least one bit. The symmetry interchanging the centers fixes all
three masks on this path and preserves waves, so we may take j = 0. Recall also that β
−
0 
(0) = 1.
These values force two changes from 0 to 1 on the same interpolation. First follow slot 0
from 0 to b. There is an interior jump s ∈ (0, b) where β
0 
changes from 0 to 1, with mask 36 on
both sides. Next follow slot 5 from a to 1. At interpolation angle θ this slot reads angle θ + 5,
equivalently θ − 1. Its bit starts at β
+
0 
(a − 1) = 0 and ends at β
−
0 
(0) = 1. Hence there is a jump
t ∈ (a, 1) with mask 18 on both sides where the bit at angle t − 1 changes from 0 to 1.
Now take the five phases 0, s, b, a, t in that order, as in Figure 11. In the direction list of
Section 9 the two changes have indices 1 and 4 + 5 · 5 = 29, respectively. The fourth test imposes
waves at phase indices 2, 3, the clash on bit 0, the masks on both sides of s, t, and these two
changes. We have supplied all of its conditions, contradicting its unsatisfiability.

88 The chromatic number of the plane
15.2 The rhombus at two complementary triples
Lemma 15.2 (Queen). Suppose t, u have multiplicity at most four and support complementary
live triples. If 0 < |t − u| < 2, both points of S(t) ∩ S(u) are crowns and all four unit edges
joining these intersections to t, u are active.
Proof. Choose either intersection x and designate either endpoint as t. It suffices to show that x
is a crown and xt is active. Relabel so that the live triples at t, u are ACE, BDF , respectively.
Take angle zero toward t from x, reflecting if necessary so that the angle toward u lies in (0, 3).
The distance bounds exclude coincident and antipodal directions. Thus the gap code d of
Section 13 belongs to {1, 2, 3, 4, 5}.
For each such d, the test mark(d) uses the mesh parameters
(h, j) =
{
(1, d/2), d even,
(2, d), d odd.
For odd d take the second phase to be the actual phase of the direction toward u. Then d
0 
= t − x
and d
j 
= u − x in the mesh notation. The four stars are
x, t = x + d
0
, y = x + d
0 
+ d
j 
, u = x + d
j 
,
where y is the other intersection. For every pair of neighboring vertices the clauses helm exclude
equality of their remaining pairs if both have type S. These clauses hold by Lemma 15.1.
The predicate live requires the three colors to be present and all their constituent pairs to
be absent from the blocker family. This is exactly liveness by Section 6 and the exclusion of
triple blockers in Section 12. Thus the two live predicates with color masks 21 and 42 hold, as
do the two negated multiplicity flags m[5]. The final clause is
¬x.C ∨ ¬End(x,0).active.
By the interpretation of End in Section 14, failure of either required conclusion would satisfy this
clause as well, contradicting the test for our gap. The choices of intersection and endpoint were
arbitrary.
In a nondegenerate square, suppose both pipes at a reached corner are active and the
two neighbors have type T or S. Their signatures tell us which triples are live. If we find a
complementary pair, the Queen Lemma forces the corner and its opposite to be crowns, with
every edge active. In particular a record leaving that opposite corner empty can be discarded.

89
Part III
Simultaneous refinement of the angular data
Two issues remain at crowns. We must rule out fivefold crowns and distinguish one of the two
diagonals at each fourfold crown. At first sight the second task is ambiguous. In the standard
sector order ABCD, even a cyclic relabeling can exchange AC and BD. We need a distinction
that can ultimately be read from the cover alone, independently of the coordinates, the samples
and the auxiliary choices in the calculation.
The proof of the Kings Lemma 15.1 illustrates how to get more information. In the hypothetical
configuration there, the two blocker masks had to agree at every step, and we could put all the
forced changes in a common order along one interpolation. Two separately admissible sequences
need not fit together in this way. Yet for any finite list of actual nodes, Lemma 13.1 gives a joint
interpolation through any prescribed finite set of phases.
We shall follow the six slots as they turn together. At a crown some events have bounded
counts. For example, each consecutive pair of sector colors can have contacts of opposite signs
with at most one common neighbor, by Corollary 12.5. Such bounds let us record a finite profile
while allowing walks of unbounded length between events. The same profile at a crown must serve
on every incident active edge. The Band invariant (Definition 21.1) expresses this compatibility
among nodes, edges and squares. The final tables must accommodate every admissible choice of
the auxiliary data, with fresh representatives allowed for each choice. At the end of Section 27 no
entry can represent a fivefold crown. Section 28 uses the surviving fourfold data to distinguish
the diagonals and proves that the distinction is intrinsic.
16 The Book of square, pair and ray tables
Take a square rooted at X, with one side XY and the other leaving X in direction θ. Its record
supplies two kinds of information.
• At X we see a pair of pipes with a specified angular gap.
• 
If XY is active, Y is also reached. At X and Y we see the pipes in a common direction θ,
together with the gap from XY to that direction.
The first observation applies even when both pipes at X are quiet. It will constrain the six slots
at one node. The second will let us bound the number of certain events at X by counting tokens
spent at Y (Section 17.3). Putting each corner separately in standard form obscures which colors
are shared. We therefore keep the maps back to common coordinates and track them through
both projections.
Fix the regular cover, sectors and synchronized samples of Sections 12 and 13. We call a
configuration actual if it occurs in these fixed data, in any choice of color labels and orientation.
For example, the two pipes of an actual pair must occur together at one node. Angles range over
the whole circle and may coincide. We shall show that every actual occurrence is represented,
even in the presence of additional entries in the tables.
16.1 From the square enumeration to the Book
The program score.py writes the file book after the polishing step of Section 14. The function
open in scoredata.rs reads it into an immutable Book. We describe the stream of whitespace-
separated integers in order. Indices begin at zero. The safe Rust code is part of the proof.

90 The chromatic number of the plane
Under the execution conventions of Appendix A, the calls in vec_n and array::from_fn run in
increasing index order. Throughout we use the ordinary iterators in the program, in particular
the forward order when mapping a slice iterator into a vector.
Coordinates. We leave the angular origin unspecified. A change of coordinates is an element
g of S
6 
× {+1, −1}, represented by G. Write σ(g) for its sign in the second factor. A negative
sign reverses angular order, interchanges left and right readings and interchanges the heat bits.
On the cyclic signatures it also reverses the sector order. We write gh for the product applying
h first.
The first 2 · 6! = 1440 rows give the action of each element on all color masks 0, . . . , 63. The
sort in score.py orders the permutations by their lists of images of 1, 2, 4, 8, 16, 32, with the
positive sign first for each permutation. Thus the identity has index zero and the odd indices
give reflections. To compute mul, the reader looks up the positive element with singleton images
g(h(2
j 
)), 0 ≤ j < 6, then adds the parity of the sum of the two indices. These images determine
the permutation uniquely. The position of the identity in each product row therefore gives inv.
Pipe indices and frames. Types D, P, T, S have indices 0, 1, 2, 3, respectively, so t < 2 tests
for a crown. For each type t let Q
t 
be the ordered list of keys of Q[t] in parts.py. These
are pipe tuples with the standard signature of type t at the source. By Lemma 14.3, every
actual pipe in that signature has a unique position in Q
t
. We call this position its pipe index. It
identifies the full tuple, including the opposite half in the active case. The dictionary value is a
separate number, the spine index for an active pipe or −1 for a quiet pipe.
For a signature s of type t, the frame C
s 
in frames is a positive map from the standard
signature to s, the identity for the standard signature itself. For a pipe a with source signature
s, the exporter corner gives 
(
t, C
s
, index
Q
t 
(C
−1
s 
a)
)
,
where a group element in the stream always denotes its index. Indeed, norm applies the inverse
frame and id0 looks up the resulting tuple.
For each type in order, the stream gives the number of pipes and the size of the stabilizer of
the standard signature. It then gives one record per pipe in Q
t 
order. The fields of pipe(t,p)
for pipe index p have the following meanings.
• 
The first four words are the left and right letters l,r, the color mask near and the heat
mask hot. Bits 0, 1 of the latter correspond to offsets −1, +1, respectively.
• A quiet pipe has just one further word, the tag 4. The reader sets the neighbor type to 4
and spent to zero.
• For an active pipe a the remaining five words are
t
′
, g, back
︸ 
︷︷ ︸
corner(spin(a))
, id, spent.
Thus on tests whether the neighbor type is less than 4. Here t
′ 
is that type, g takes
its standard coordinates into ours and back is the reverse pipe index in those standard
coordinates. Applying g to the standard palette of type t
′ 
gives pal(). The field id is
the spine number. The field spent records tokens the source pays the neighbor, which are
exactly the tokens received in the opposite half of a. For each such token with pair mask j
in source coordinates, bit j of spent is set. The exporter sums 2
j 
over distinct such masks,
all at most 16 + 32 = 48, so the result fits in a 64-bit word.

16 The Book of square, pair and ray tables 91
After these records come the elements of the stabilizer ty(t).sym, each followed by its action
on Q
t 
in the same order. For a stabilizer element g the entry g.p(t,p) is the index of the
transformed pipe, since turn acts on the entire tuple and the output signature is already standard.
All three enumerations, for indexing, writing the records and writing each action row, use the
same dictionary order.
Spines. Next come the spine count and one pair consisting of a type and a pipe index per
spine. A spine represents an active pipe up to changes of coordinates and exchange of ends. The
reader constructs two Side records, numbered 0, 1, from this one pair. On side r we have a type,
a positive frame A
r 
taking standard side coordinates into the common spine coordinates, and a
pivot pipe in side coordinates pointing toward the other end. On side 0 we take the exported pair
and A
0 
= 1. On side 1 we take the neighbor type, frame and reverse pipe index of the exported
pipe.
A spine view of an actual active edge consists of a numbering of the ends and a choice
of common coordinates realizing its spine. Such a view exists by the orbit construction in
Lemma 14.3. In fact, making the pivot tuple at one end agree with that of the indicated side
suffices. The tuple specifies the linked pipe at the other end, and exchanging ends commutes
with changes of coordinates.
Squares. Finally each Square starts with a gap code d and has four corner records in order
0, 1, 2, 3. An unreached corner is encoded by 4 alone. A reached corner has a type t, a positive
frame C from standard corner coordinates to square coordinates, and two pipe indices in corner
coordinates in axis order. The check good in squares.py ensures that the two pipes have the
same source signature, so the frame written for the first also applies to the second. The value 12
in place of a gap ends the file.
Recall that an angular difference of k in units of 60
◦ 
has code 2k for integral k, and a difference
strictly between k and k + 1 has code 2k + 1. Codes are taken modulo 12. Negating the angle
negates its code (neg), and taking the opposite direction adds 6 (opp). Thus each visits the
reached corners with gap d at 0, 3 and d + 6 at 1, 2, since precisely one outgoing axis reverses at
1, 2.
16.2 Square coverage and pair tables
Definition 16.1 (Source invariant). A selection sel of square indices has coverage if it represents
every actual square up to changes of coordinates, re-rooting at any reached corner and exchange
of axes. A pair table B
t 
(Table) for type t is valid if, at every node of that type in any
standardization, pipes p, q occurring at two angles with gap d from the first to the second satisfy
q ∈ B
t
[p][d].
A Source is valid if its selection has coverage and its four pair tables are valid.
Proposition 16.2. The function tables in scoredata.rs produces a valid Source. The opera-
tions trim and paths preserve validity.
Proof. The polished records have coverage by Proposition 14.7. We first show that the two
reductions before projection preserve it.
The Queen test. At a corner with both outgoing pipes active and gap different from 0, 6,
the two neighbors are at distance strictly between 0 and 2. The predicate low tests whether a

92 The chromatic number of the plane
specified triple is live at a neighbor of type T or S. At T the triple must be the entire palette,
which is live. At S it must lie in the palette and omit at least one member of the sole blocker,
the image of the mask 3 under the neighbor frame. These conditions suffice by Sections 6 and 12.
The code tests all six-bit masks of weight three and their complements. If the neighbors have
complementary live triples of this kind, the Queen Lemma 15.2 applies. The corner and its
opposite are the two unit-circle intersections, hence crowns, and all four edges are active. In
particular the opposite corner is reached and both its pipes are active, as required by admitted.
Removing duplicates. The key rep is the least of a list of candidates. It suffices to show that
each candidate determines the record up to the allowed symmetries. Choose a reached root i with
frame C
i
, an axis order j, 1 − j and an element g of the stabilizer at this root. Change square
coordinates by F = gC
−1
i 
. If d
i 
is the gap at i, the first entry of the key is σ(g)(−1)
j 
d
i 
mod 12.
The new corner order is
i, i ⊕ 2
j 
, i ⊕ 2
1−j 
, i ⊕ 3,
where ⊕ is bitwise exclusive OR. At a reached corner with frame C put h = F C. The code
chooses a further standardization r in its type stabilizer minimizing the index of hr
−1
. For
original pipes p
0
, p
1 
it records
(t, hr
−1
, rp
j 
, rp
1−j 
).
Applying the stored map to the stored pipes recovers hp
j 
, hp
1−j 
in the new common coordinates,
even when the stored map is negative. The absent-corner tag 4 is distinct from all types. Thus
equal keys determine the same transformed record. In particular, if one square is actual, all
marked corners of the common record are connected by active edges, since the key recovers every
incident activity flag. The original root of the other record is among these marked corners, so
rerooting back to it is allowed. Thus the other record represents the same square. This also
holds for degenerate squares, whose four corner positions remain distinct as indices. The parallel
computation preserves the order of its results (Section 16.4). Keeping one square index per key
therefore preserves coverage.
Projection and trimming. Every pair of angles at a node defines a square rooted there. In
any equivalent record this root is still a reached corner. The function project visits all reached
corners, inserts the pair in both orders and applies the full signature stabilizer, transforming
the gap by the corresponding sign. This recovers all standardizations since any two differ by an
element of that stabilizer. Hence coverage gives valid pair tables. Conversely, given such tables,
trim can require the pair at every reached corner to belong to its table. The surviving squares
still give coverage, so projecting again gives a valid Source.
Extension to a third angle. In a table B = B
t
, the test pc requires for each q ∈ B[p][d] that
B[p][e] ∩ B[q][e − d]̸ = ∅ (0 ≤ e < 12).
Although gap codes need not add under arbitrary composition, one can choose a third angle
realizing precisely these two codes. Put the first angle at zero and write the second as m + u,
where m = ⌊d/2⌋, with u = 0 for even d and 0 < u < 1 for odd d. Write n = ⌊e/2⌋. Take the
third angle to be 







n e even,
n + u e, d both odd,
n + 1/2 e odd and d even.
The two codes are then e, e − d modulo 12. In particular, when both codes d, e are odd the second
and third angles have the same phase. The pipe at this third angle witnesses the intersection for
an actual pair.

16 The Book of square, pair and ray tables 93
q
r 
(θ) q
1−r 
(θ)
X Y
pivots
corner X 
square 
corner Y
side r 
spine 
side 1 − r
C
X 
C
Y
A
r 
A
1−r
g 
F 
h
Figure 12: The Ray records the two parallel readings and the gap from the pivot on side 0. Here X is
on side r, which may be either side. The two routes from each corner to the spine must agree, so choosing
g at X determines F and then h at Y .
Thus, if the tables still contain every actual pair before a deletion, we can safely remove the
failed pair and its reverse at gap −d. Each pass of paths applies this test to all four tables
and then trims and projects. Every pass preserves validity, in particular the last one, when the
number of selected squares stays unchanged.
16.3 Rays along an active edge
Fix a spine view of an active edge. For any angle θ, the Ray at θ is the record (d, q
0
, q
1
), where
q
r 
is the pipe in direction θ at side r, in its side coordinates, and d is the gap from the pivot on
side 0 to θ. The two pivots are opposite, so gap(r) returns d + 6r mod 12. The two readings use
the same direction, as in Figure 12.
Lemma 16.3 (Ray coverage). In an actual square record, choose a reached corner and an active
edge leaving it. For every spine view of that edge, the call to bar at the chosen corner on that
axis enumerates the spine number, the side of the starting corner, both corner-to-side maps and
the Ray for the other outgoing axis. Consequently Source.rays for a valid Source contains, for
each spine, the Rays at all angles in every actual view of that spine.
Proof. 
Let the edge on axis j run from X to Y . Write C
X 
, C
Y 
for the corner frames and A
0
, A
1
for the side frames. The pivot at X gives the spine number. For each r ∈ {0, 1} with the type
of X, bar tries every map g in the type stabilizer taking that pivot to the side-r pivot. This
includes the chosen view. In Figure 12 the two routes from each corner to the spine give
F = A
r
gC
−1
X 
, h = A
−1
1−r
F C
Y 
= A
−1
1−r
A
r
gC
−1
X 
C
Y 
.
The second formula is the one used in bar. Since the pivots are linked, h takes the reverse pipe
to the opposite side’s pivot. In particular h is in the stabilizer at Y . It has the same sign as g
since all four frames are positive.
The outgoing pipes on axis 1 − j at X, Y now give q
r
, q
1−r 
by applying g, h, respectively.
If the corner gap at X is d
X 
, the gap from its pivot to the other axis in spine coordinates is
σ(g)(−1)
j 
d
X 
. Adding 6r modulo 12 gives the gap from side 0, as required.
Finally take any active edge and any direction θ. Form the square on that edge with other
outgoing direction θ, allowing parallel or coincident directions. In an equivalent selected square
we can transport the same view, since re-rooting and exchanging axes preserve the incident edges
at each corresponding corner. The function bars visits each active edge once, starting at the
endpoint whose bit for that axis is zero. Either endpoint suffices because bar tries both side
assignments. Sorting the resulting lists and removing equal Ray tuples preserves the desired
entry.

94 The chromatic number of the plane
16.4 Implementation conventions
The utilities in base.rs use bitsets with low word first and low bit first in each 64-bit word. A
Mask stores pipe indices in twelve words, and open checks that each Q
t 
has at most 768 entries.
A Set holds a batch of 256 positions, and Bits has variable length. For restricting an indexed
domain, index_kept takes an array of indicators, returns the increasing list of old indices whose
entries were nonzero, and writes their new indices back into those entries. These rewritten indices
are used only on retained elements.
The parallel map par pairs each job with its index and its own output slot. A mutex protects
removal of these triples from the common iterator. Each worker initializes a private workspace
whose mutations persist across jobs on that worker. The thread scope joins all workers before
the program unwraps the output slots in input order. Thus the position of a result still identifies
the original job. When several workers contribute to a common vote by logical OR, the program
uses atomic updates or a locked reduction and reads the accumulated result after the join.
17 Trajectories and bounded occurrences at a crown
The pair tables of Section 16 compare two angles at a node. At a crown we can follow six equally
spaced angles as they turn together. In one turn of the phase circle each angle sweeps out a
sextant, so together they cover the whole circle. For any finite set of phases we shall obtain a
closed walk in a finite graph sampling the six angles at those phases and possibly others.
Local agreement along a walk gives little control over how often a particular contact occurs
on the whole circle. We shall select events whose occurrences we can bound, in part by counting
tokens spent at a neighboring node. We can then require the walk to visit all these occurrences
and record their multiplicities in a finite profile of the crown. This will let us test a proposed
step of the walk against events even in distant sextants.
Throughout this section fix a valid Source as in Definition 16.1. We work at any crown in any
coordinates giving its standard signature. The implementation is in harpnotes.rs. Here and
through Section 20, assertions about the output of a construction are conditional on successful
completion, as in Appendix A. Coverage of the input tables is the mathematical hypothesis used
to prove coverage of the output.
17.1 Clocks and trajectories
Recall that angles are taken modulo 6 and phases modulo 1, in units of 60
◦
. A clock with end
angle E writes each angle uniquely in the form
E + t + i, −1 < t ≤ 0, i ∈ {0, . . . , 5}.
The slot number is i. The clock orders phases by t, so that the phase of E comes last. For two
angles in slots i, j let k be 0, 1, 2 (PRE, EQ, POST) according as the first phase is earlier than, equal
to, or later than the second. Their coded gap, from the first to the second, is
(2j − 2i + 1 − k) mod 12. (16)
Indeed the displacement differs from j − i by a number in (0, 1), by zero, or by a number in
(−1, 0), respectively.
For a finite list of nodes, a trajectory is a finite cyclic list of distinct phases in order, going
once around the phase circle, with the following matching property at every node. Follow each
of the six angles forward from one phase to the next by the intervening phase increment. The

17 Trajectories and bounded occurrences at a crown 95
angle 
E
0
0
1
E + 1
1
1
2
E + 2
2
2
3
E + 3
3
3
4
E + 4
4
4
5
E + 5
5
5
0
t = −ε
t = 0
t = −1 + ε
Figure 13: Following the six angles across the end phase. The numbers in the circles are slots. Read
each path downward. The angle E + i advances to E + i + ε = E + (−1 + ε) + (i + 1), so the slot changes
on departure from the middle row.
right letter at its departure agrees with the left letter at its arrival. For a clock whose end phase
is included, the slot number stays the same except on leaving the end phase, when it increases
by one modulo 6 (Figure 13). Thus in one trip around the phase circle each of the six angles
advances to the next one.
By Lemma 13.1 we can include any prescribed finite set of phases, interpolating between
successive ones. In particular we can make the largest phase increment arbitrarily small by
prescribing a fine mesh. Reversing orientation reverses the list and interchanges the two letters
at each angle. Thus we may use one trajectory with several clocks and with different choices of
coordinates at the nodes. The samples stay fixed as we vary the finite request and the trajectory
that meets it. A trajectory for a crown always means one for a list containing that crown.
17.2 Cuts and beats
Let n be the number of sectors, four at D and five at P. Index their colors c
0
, . . . , c
n−1 
in standard
sector order (color_at), with indices modulo n. Write B
j 
for the boundary angle from sector j
to sector j + 1 and put
N
j 
= B
j 
− 
3
2 
.
We call N
j 
the normal of this boundary. A near contact of either adjacent color requires the
direction to the neighbor to lie in the closed semicircle [N
j 
, N
j 
+ 3], by Theorem 12.4. For a
far contact the opposite direction must lie there. In fact for a color with sector [A, B] the two
endpoint conditions give the near interval
[B − 
3
2 
, A + 
3
2 
]
and its translate by 3 for far. Since 0 < B − A < 3, these two intervals are separated by a
positive distance. Taking the minimum over the colors, we obtain a uniform positive lower bound
at this crown for the separation of oppositely signed contacts of the same color.
Use the clock with E = N
0
. A cut is a phase at which all six readings are regular and no
normal occurs. These phases form a dense open set. By the Clean Arc Rule (Lemma 6.10) and
Theorem 12.8, every one of the six neighbors at a cut has multiplicity at most two. Hence all six
pipes are quiet and both letters at each slot are its regular reading. The record of a cut, called a
Cut, will be a vertex of our graph. It is a pair (z, x) consisting of
• the pose z, where z[j] is the slot immediately preceding N
j 
in angular order, and
• the six quiet pipes x[i] in slot order.

96 The chromatic number of the plane
In particular z[0] = 0. The normals need not be in distinct gaps between slots.
At every phase, including a cut, form a beat, the arc of the graph at this phase. We label it
with the six pipes in slot order (tune) and the bits b[j] (crossed) indicating which normals N
j
occur at this phase.
To specify its endpoints, take cuts approaching the beat from the left with all six prescribed
left letters of the beat, and similarly on the right with the right letters. Synchronization in
Section 13 supplies simultaneous regular readings arbitrarily close on the specified side. These
persist on open intervals, so we can avoid the finitely many normal phases. The resulting records
are what we mean by the Cuts just before and just after the beat. We will show that the normal
positions and prescribed pipe data determine both records. We make no assertion that all nearby
cuts on one side give the same record.
The pose just before the beat uses the slot numbering at the beat. Each normal crossed by a
moving slot has that slot as its predecessor just before the crossing and the previous slot as its
predecessor just afterwards, in the old numbering. The whole numbering advances by b[0]. Thus
the pose changes by
z
′
[j] = z[j] − b[j] + b[0] (mod 6). (17)
We can also recover the quiet pipes at these cuts directly from the beat. For a beat pipe p
with left letter L, the left pointer in Effect gives the quiet pipe with both letters L and near
set L ∩ near(p). In fact the colors of L shared with the crown give contacts at the realizing
cuts, hence also at the beat by closedness. Their signs agree for sufficiently close cuts by the
separation bound above. The right pointer works in the same way. In the table Q of Section 14
quiet pipes have no tokens and both heat bits off, so the letters and near set determine the index
uniquely. These observations prove that the two Cuts are well-defined. For a pipe at a cut both
pointers are to the pipe itself, and the beat there is a loop at the recorded Cut.
Proposition 17.1 (Harp Invariant). For either crown type, the graph Harp constructed from a
valid Source contains the Cut of every cut phase at every such crown, in every standardization,
and contains its beat at every phase as an arc between the specified Cuts. At each such crown the
beats along any sufficiently fine trajectory for that crown containing all its normal phases form a
closed walk in this graph.
Proof. We verify the enumeration in Harp::new and then the matching of successive arcs.
Possible poses. Choose lifts beginning with N
0 
and append N
n 
= N
0 
+ 6. The differences
N
j+1 
− N
j 
are strictly between 0 and 3. Just before a beat with phase representative t, we have
u
j 
= ⌊N
j 
− N
0 
− t⌋, z[j] = u
j 
mod 6.
This formula includes a normal exactly at the beat, since the cut is taken on the left. The
differences u
j+1 
− u
j 
are in {0, 1, 2, 3} and sum to u
n 
− u
0 
= 6. These are precisely the differences
of the pose entries taken modulo 6 with least nonnegative residues, so good accepts the pose. If
two successive normals are crossed at the same phase, their separation is an integer, hence 1 or
2. Their preceding slots therefore differ modulo 3. This proves the additional test in advance,
which then uses (17) and checks the new pose by good.
Choosing the six pipes. For an active pipe, sh intersects the crown palette with the neighbor
palette. For a quiet pipe it intersects the crown palette with the union of the letters. Among the

17 Trajectories and bounded occurrences at a crown 97
resulting colors, geom uses near to identify the near contacts and treats the rest as far. At a
beat the slots in [N
j 
, N
j 
+ 3] are precisely
z[j] + 1 − b[j], . . . , z[j] + 3 (mod 6).
In particular both endpoints are included when b[j] = 1. For a cut the same rule applies with all
bits zero. For each adjacent pair of colors the test uses this range for a near contact and applies
it to the opposite slot for a far contact.
The routine sext chooses one pipe from each of six masks in order. At slot i it intersects the
mask with the allowed successors of the pipes already chosen at slots j < i, using gap 2(i − j).
Source validity guarantees these pairs, and also the separate test of each pipe against itself at
gap zero. To enumerate Cuts the code tries all poses with z[0] = 0 that pass good. The masks
require the two pointers to be the pipe itself and apply the geometry test at the cut. Hence all
actual Cuts occur in node with indices in index.
For beats the code tries every crossing mask that passes advance. It applies the geometry
test at the beat and to both quiet pointers in the respective adjacent poses, using slot i + b[0]
modulo 6 on the right. After sext, it looks up the two Cuts, rotating the right array forward by
b[0]. Both lookups succeed for an actual beat, placing it in out at its source.
Matching the endpoints. Between consecutive beats of the trajectory there is no intervening
normal phase. Thus their intermediate poses agree. The letters agree by interpolation, and for a
sufficiently small maximum increment the signs agree by the positive separation bound. The
quiet pipe indices therefore agree as well, including across the end of the clock with the indicated
rotation. This gives the closed walk.
17.3 Charging occurrences to tokens
The graph so far checks each transition locally. We next give bounds on certain occurrences over
the whole circle, regardless of how many phases a trajectory uses.
For an active pipe p let wall(p) consist of the boundaries j for which both c
j 
, c
j+1 
contact
the neighbor and their signs are opposite. In the code the neighbor must have both colors and
exactly one must be near. The set is empty for a quiet pipe. For each boundary there is at most
one angle at which it occurs in a wall, by Seam Pinning (Corollary 12.5). Two distinct unit
circles cannot both contain a seam of the two colors through the crown.
For a second kind of bound fix an active edge from our crown u to a node v. At each angle at
u look in the same direction at v. Suppose that whenever a particular event occurs at u, the
pipe in that direction at v spends at least one of two given tokens. Then the event occurs at
most twice, since v can spend each token only once. The node v stays fixed while the direction
varies. Our events come in complementary pairs, so an occurrence of one will supply just such a
fixed edge for counting occurrences of the other.
An icon is a triple consisting of a diagonal in the cyclic sector order and an outside color, or
the complement of such a triple in the six colors. In the indexing of triple, complementary
icons have consecutive indices 2j, 2j + 1. At D the list, starting at index zero, is
ACE, BDF, ACF, BDE.
At P the even-indexed triples are {F, c
j 
, c
j+2
} for 0 ≤ j < 5. In both lists every icon occurs once.
We say a pipe p hits icon k if it satisfies pay for this icon. The predicate selects active pipes
with empty wall for which the neighbor palette contains the triple X of the icon. The following
additional conditions complete the definition.

98 The chromatic number of the plane
• At a neighbor of type T there is no further condition. At a neighbor of type S its blocker
must not be contained in X.
• If the neighbor is a crown and our type is P, some heat bit here must be set and at least
one of our two letters must contain a color outside X.
• If the neighbor is a crown and our type is D, the spine number must be 30, or it must be
29 with both heat bits here off.
At a neighbor of type T or S the condition on X is precisely that it be live there, as in the
Queen test of Section 16. At crown neighbors we have selected particular occurrences to count.
For example, the numbers 29, 30 refer to the following representatives in the zero-based order
of spines. Both ends have type D, with sector orders ABCD and AECF , so they share the
diagonal AC. The near set is A, and the letters change from E to F at the first end and from B
to D at the second. What distinguishes the records is the behavior at the two offsets −1, +1 from
the edge direction at each end. By the first heat rule of Section 13.3, the bits record whether
regular readings of the other diagonal accumulate at these offsets, BD at the first end and EF
at the second. In that offset order they are
Spine ABCD AECF
29 (0, 0) (1, 1)
30 (0, 1) (0, 1).
Thus the test at D admits both ends of spine 30 and singles out the end with no heat on spine
29, subject always to the wall and palette conditions. The crucial property of the selection is the
following bound, verified using the Rays of Section 16.3.
Lemma 17.2 (Charge Lemma). At any crown, if two complementary icons both have hits, then
each of them is hit at no more than two distinct angles.
Proof. We first justify the conditional upper bounds in Charge.max[p][k]. The condition is
that pipe p occurs at the crown. The bound is on the total number of angles hitting k at this
crown. The initial value 10 denotes infinity.
Consider any assignment to this cell in Charge::init. It uses a spine, one side r of the
appropriate type, and an element g of the signature stabilizer taking that side’s pivot to p. Fix
one occurrence of p on an edge uv from our crown u. By the linked-pipe description in Section 16,
we can view the corresponding active edge as this spine with our node on side r and with g
taking side coordinates to ours. Keep this view fixed.
For every Ray in the list for the spine, the routine tests whether its pipe on side r, transformed
by g, hits k. When it does, we put the set of tokens spent by v at that Ray into a family F,
always using the same coordinates at v. By Lemma 16.3, for every actual angle hitting k the
corresponding token set occurs in F.
A set of m tokens meeting all members of F gives a bound of m on the number of hit angles.
Indeed, assign to each such angle one of these tokens spent in that direction at v. Distinct angles
remain distinct at that node, so by Lemma 13.3 this assignment is injective. This also explains
why repeated copies of the same Ray need not be listed.
The finite check. Whenever cover returns a value below 10, a set of at most that size meeting
every member exists. For the empty family the routine returns zero. Otherwise it tries each
token of the first member, removes all members met by it and recurses on the shorter list. It

17 Trajectories and bounded occurrences at a crown 99
takes the minimum of one plus the recursive value over these choices, returning 10 if there is no
choice. Induction proves the assertion. Capping the result at 10 is valid with our convention.
Thus each assignment to the table cell gives a valid upper bound, even if a later assignment
overwrites it.
The final assertion in Charge::init checks, for every p and every icon hit by p, that the
entry for p and the complementary icon is at most two. This check succeeds for both crown
types when start in schedule.rs uses the Source of Proposition 16.2 (Appendix A). Applying
the checked bound first at a hit of one icon and then at a hit of the other proves the lemma.
17.4 Profiles and their locations
For each complementary pair we can now make one of six choices. If one icon has no hits we
may declare the other free, allowing it any number of hits and requiring zero for the first. There
are two such choices, both available if neither icon has a hit. If both have hits we declare neither
free and record their two counts, which by Lemma 17.2 belong to {1, 2}
2
. A free choice at a
crown specifies the free icons for all pairs in this manner.
It matters that we keep every valid choice. Suppose, for example, that at a crown of type D
the free triples are ACE and ACF . They have the diagonal AC in common. If ACE has no hit,
then neither does BDF , its complement, and we may replace ACE by BDF in our free choice.
Now BDF and ACF share only F . Similarly, replacing an unhit ACF by BDE would leave
only E in common with ACE. No change of coordinates can restore the size of the intersection.
In the Free Hit Lemma (Lemma 28.12) the final tables will require two common colors for every
valid choice. This will force hits of both free triples, although the definition imposes no positive
lower bound on either count.
To record the bounded occurrences, use a separate lane for each icon, indexed by its number.
The subsequent lanes are for walls. At P there is one for each boundary j, numbered 10 + j. At
D there are two, grouped by the parity of the boundary, with lane number 4 + ((j + 1) mod 2)
for boundary j.
Each hit or wall bit of a pipe contributes one atom to the corresponding lane. An atom
consists of the lane and a further label specified by emblem, using the pipe data to distinguish
occurrences within the lane. For instance, the label of a hit includes the near colors in the triple,
and that of a wall bit includes the two letters of the pipe. We need only that the labels are
fixed by this rule and transform as checked below. Identical atoms on one pipe are merged. The
structure Ink assigns identifiers to the resulting atoms and lists those of each pipe in mark.
Definition 17.3. Fix a free choice at a crown. A landmark is an occurrence at an angle of an
atom in a lane other than a free icon lane. The profile is the mask of free icons together with
the multiset of atoms of all landmarks. Relative to a cut we can also attach to each landmark a
location, the slot immediately preceding its angle at that cut.
All landmarks are on active pipes, so none has the phase of a cut. The location is therefore
unambiguous. There are at most two landmarks per lane, by the Charge Lemma for icons and
by uniqueness for each boundary in a wall. Two landmarks of the same atom must have distinct
angles since duplicates on a single pipe were merged. Thus we can require a trajectory to include
every landmark phase.
For example, suppose an atom in a non-free lane occurs twice. At a given cut the two angles
may lie in the same open sextant or in different sextants. The profile counts the atom twice in
either case. Recording the locations as well will let us follow the two occurrences as the slots
pass them (Section 20).

100 The chromatic number of the plane
Encoding the multiset. The array Places stores the multiset with locations. Each lane has
two bytes, in nonincreasing order. A blank is zero and an occupied byte is 8a + i, where a is
the one-based code of the atom within the lane and i its location. The check a < 32 and the
range 0 ≤ i ≤ 5 ensure the byte suffices. The operation erase sets the low three bits to zero,
preserving order and giving the multiset for the profile.
The operation plus takes the multiset sum whenever the combined counts fit. Indeed, for
bytes (x, s) and (y, t) in one lane, the larger output byte is max(x, y). The smaller is the bitwise
OR of min(x, y), s, t. At most one of these is nonzero if there are at most two entries altogether,
so this gives exactly the remaining entry or a blank.
17.5 Changes of standardization
To enumerate profiles in Section 18 we will be able to choose coordinates suited to a given cut
and then change coordinates to compare profiles. Under reflection the gap from slot i to slot
i + 1 maps to a gap starting at the image of i + 1. This affects how we transport locations.
Lemma 17.4 (Turning). For every element g of the signature stabilizer, Turn gives the Cut,
free choice, profile and multiset of landmarks with locations in the transformed coordinates. In
particular it transports hits exactly under the induced permutation of icons.
Proof. 
The color action takes boundary j to the boundary starting with g(c
j 
) if orientation is
preserved, and with g(c
j+1
) if it is reversed. This is seam(j). In the latter case the new normal
is opposite to the reflected image of the old normal, since we subtract 90
◦ 
from the boundary
angle in each orientation. This extra half-turn preserves the phase, so a cut remains a cut.
For some offset o modulo 6, the slot and location maps at the cut are respectively
slot i location i
orientation preserved o + i o + i
orientation reversed o − i o − i − 1.
Indeed a reflected gap between slots i and i + 1 starts at the image of slot i + 1. For the new
pose apply the location map to z[j], adding 3 modulo 6 in the reversing case to account for the
opposite normal, and put the result at seam(j). This determines o uniquely by requiring the
new entry at zero to be zero. Applying g to the pipes and placing them by the slot map gives
the transformed Cut. The array Turn.slot stores the location map for each original Cut.
The permutation of colors preserves the list of icons as a set and commutes with taking
complements. It therefore permutes the icon lanes, and seam permutes the wall lanes. At
D the induced map on boundary parities commutes with switching the two parities, so the
opposite-parity numbering gives the same permutation on lane offsets.
Finally, each atom occurs on a table pipe by construction. The code assigns it an image
from the transformed pipe in the prescribed lane. After all assignments, it checks for every
table pipe that the multiset of images of its atoms equals the multiset on the transformed pipe.
Consequently even repeated assignments of an image cause no ambiguity for the transport we
require. An icon is hit exactly when its lane has an atom on the pipe, so free choices transport
with the icon lanes. All landmarks contributed by one pipe occurrence have the same location.
The multiset check at each pipe therefore proves both the profile transformation and, using the
location map, the transformation of Places at each cut.

18 Worlds and the enumeration of crown profiles 101
18 Worlds and the enumeration of crown profiles
The profile counts the landmarks on the whole circle. A Cut records six quiet pipes and the
gaps containing the normals. To bound the possible locations of all landmarks at a given cut,
we follow a walk from that Cut back to itself. Each landmark encountered on the walk can be
assigned to one of the six open sextants at the starting cut. This recovers its location there, even
though the slot numbers may have changed in the course of the walk.
Fix a valid Source as in Definition 16.1 and a crown type D or P. In worlds.rs, Lyre collects
the Harp graph, the atom data Ink, and the bounds Charge of Section 17. At each crown of this
type fix any valid choice of free icons. Transport this choice under changes of standardization.
Choose preferred coordinates at the crown by minimizing its profile over the standardizations.
We use the order of Profile, comparing first the free mask and then the array of atom codes
with locations erased. We may break ties arbitrarily.
At a cut the World is the pair (C, X) consisting of the Cut C and the multiset X of landmark
atoms with their locations, encoded by Places. The location of a landmark is the slot immediately
preceding its angle at this cut. There is no ambiguity, since all six pipes at the cut are quiet.
The free mask and the result of erasing locations in X give the profile. A Page lists Worlds
under a single profile. Section 20 will form arcs between Worlds on the same Page.
There is a well-defined World on each side of every beat. Indeed, by synchronization we
can realize the corresponding Cut arbitrarily close on that side. Since the landmarks are finite
in number, their locations are constant for all sufficiently close cuts on that side. Along any
sufficiently fine trajectory for this crown containing all its normal and landmark phases, the
World after one beat agrees with the World before the next. The Cuts agree by Proposition 17.1,
and between the beats there is neither a landmark crossing nor a change of slot numbers.
Proposition 18.1 (Worlds Invariant). For either crown type and a valid Source, Lyre::pages
produces at most one Page per profile. For every crown of that type, with any fixed valid free
choice and any corresponding preferred coordinates, there is a Page for its preferred profile
containing all its Worlds in those coordinates. Each distinct World has a unique index on the
Page.
In arbitrary standard coordinates fix one cut as an anchor. Two features of the enumeration
require care. First, it may split a beat into several steps. We must still count every landmark
exactly once, in its original sextant at the anchor. This will put the actual multiset X among
the outputs whenever the algorithm processes the anchor Cut. Second, we will process just one
Cut per symmetry orbit. We must return from the coordinates chosen for each individual anchor
to the same preferred coordinates for the whole crown.
18.1 From an anchor to a closed walk
By Lemma 13.1, take a sufficiently fine trajectory containing the anchor phase, all normal phases
and all landmark phases. Include also a phase other than the anchor for each blocker, chosen so
that the blocker occurs as a left letter. This is possible since each blocker occurs on an open
arc of regular readings. The Harp Invariant gives a cyclic walk of beats. Omit the beat at the
anchor, a self-loop with no landmark or normal crossing, and start immediately after it. The
walk now starts and ends at the anchor Cut.
We regard the graph as a finite automaton (Nfa). A run starts at its source and is accepting
if it ends in the designated set of states. The graph in base has Cuts as states. Each arc bears a
label Song consisting of the six pipes (the tune), the normal crossing mask, and a mask saw of

102 The chromatic number of the plane
the sector-order diagonals appearing as letters of the starting Cut. These are the left letters of
the beat. Thus the union of the masks along our walk contains both diagonals at D, or at least
four of the five at P, by Section 12.2. Each job of pages processes a single anchor Cut. At the
start of each job, anchor resets the source and the sole accepting state to the given Cut.
For efficiency, thin deletes certain arcs from the copy of the graph used to enumerate Worlds.
We will replace each deleted beat by a short walk with the same endpoints. The new walk need
not come from a trajectory. What matters is that each pipe occurs individually in the correct
anchoring sextant and that we preserve each move once.
For a pipe p write ℓ(p), r(p) for its quiet left and right pointers in Effect. A slot makes a
move if its pipe p differs from at least one of ℓ(p), r(p). Every active pipe makes a move. In the
mask m of an arc, bits 0 through 5 record which slots move and bit 6 + j records the crossing of
N
j 
.
An arc is deleted only when thin finds two successive arcs of the original graph with the
same combined endpoints and a partition of m into two nonempty parts. More precisely, let f
be the proper nonempty submask assigned to the first arc. The first arc accounts for the moves
and normal crossings in f , and the second for the rest. Follow the six moving angles using the
slot numbers of the original beat. At an angle with original pipe p the two tunes must have the
following entries, before any renumbering.
First arc Second arc
Move assigned to the first arc p r(p)
Move assigned to the second arc ℓ(p) p
No move p p
If the first arc crosses N
0
, the second tune is rotated one place to the right, so a slot numbered i
becomes slot i + 1 modulo six. The two dictionary lookups in thin check the tunes, crossing
masks, intermediate state and final destination against the graph before deletion.
On our walk each quiet pipe inserted by this operation comes from one of the two adjacent
Cuts of the original beat. Both pointers of such a pipe equal the pipe itself. Further splits
therefore only repeat these quiet pipes or insert the same two kinds of padding next to an original
move. In particular, each child arc has strictly fewer moves and crossings in total than its parent.
We can recursively split deleted arcs until the entire walk survives thinning. The first arc of
every replacement retains the original starting Cut and hence its saw bits. Along each slot we
retain the original move exactly once, with quiet padding on either side, and the slot number
advances exactly at the crossing of N
0
. It remains to locate these individual pipe occurrences
relative to the anchor.
18.2 Registers and the six anchoring slots
We impose three requirements on this run. It must cross each normal once, see enough diagonals
as left letters and give the specified counts for the non-free icons. Each requirement can be
checked with a finite register carried along the run.
The operation times forms the product of an automaton with a finite register. The register
starts at zero. On each arc step can forbid the transition or give a new register value and
possibly relabel the arc. Acceptance requires both the old acceptance test and the new register
test. Any accepting run that passes the transitions and ends with an accepted register value
survives in the product. Indeed the queue starting at the paired source lists all reachable pairs
of states and register values. Backward reachability from the accepting pairs keeps every state

18 Worlds and the enumeration of crown profiles 103
along such a run. The array id then renumbers the retained states and their arc endpoints, with
the paired source at index zero. In particular the product cannot return None when this run
exists.
The first product in anchor records the normals already crossed, forbids repetitions, and
requires all crossings at the end. Our walk crosses each normal once, including when several have
the same phase. Write A
j 
for the angle of anchoring slot j, with A
j 
= A
0 
+ j modulo six. If
ε indicates whether N
0 
has crossed before the current arc, the slot that started at A
j 
now has
number j + ε modulo six (Figure 13). Thus the rotation to the left by ε in anchor puts the tune
back in anchoring order. This also holds when a split puts the crossing of N
0 
between two moves
of the original beat.
In this order each pipe in position j occurs at an angle in (A
j 
, A
j 
+ 1), taken in the positive
direction. Indeed, the original beat occurs at some increment s from the anchor phase with
0 < s < 1, and the angle reached from A
j 
is A
j 
+ s modulo six. For padding we can realize the
relevant adjacent Cut arbitrarily close to the beat on the required side, hence still in this open
sextant. Consequently the coded gap from A
k 
to this occurrence is
2(j − k) + 1 (mod 12).
The pair table of the valid Source therefore allows this pipe with each of the six anchoring pipes,
exactly the test ok. These six comparisons use only the individual occurrence just established.
The second product accumulates saw by bitwise union. Once the required number of diagonals
has appeared, it replaces the mask by the full five-bit mask, which preserves acceptance. Hence
the walk survives both products. We can now express the located multiset at the anchor as a
sum along the run. Write p
e,j 
for pipe j on step e in anchoring order, and L(p) for the set of
atoms of p in non-free lanes. Then
X = 
⊎
steps e
5
⊎
j=0
{
(a, j) : a ∈ L(p
e,j 
)
}
.
Indeed only active pipes carry atoms, so every contribution comes from an original move.
Conversely, the trajectory included every landmark phase, and splitting retained each move once.
Each occurrence therefore contributes exactly once, with its correct location. In particular the
sum gives the exact number of hits for each non-free icon.
18.3 The choices for complementary icons
We next show that the run survives the successive products in descend along a branch giving
the fixed free mask. For each complementary pair of icons, branches considers
(10, 0), (0, 10), (1, 1), (1, 2), (2, 1), (2, 2).
Here 10 designates a free icon and all other entries specify hit counts. Lemma 17.2 gives one of
these possibilities for our fixed choice. When neither icon is hit, either free choice is valid.
For an icon k with specified count a, the test on each pipe p requires
yes[p][k] ≤ a ≤ max[p][k].
The left side is the indicator of a hit and the right side is the bound from Charge conditional on
the occurrence of p, with 10 on the right representing no bound. Both inequalities hold for every
pipe of our run, including each quiet padding pipe. The test for a free icon is vacuous.

104 The chromatic number of the plane
The two free choices always occupy positions zero and one in the branch list. For either such
choice each allowed pipe costs zero and both counting targets are zero. With two positive targets
a pipe passing the tests costs the first hit indicator plus 16 times the second. The code retains the
branch if there are pipes of costs 1 and 16 or a pipe of cost 17. The run witnesses this condition,
since both counts are positive. In fact, for actual pipes the two hits must be separate, as their
complementary triples cannot both fit in the palette of a neighbor of multiplicity at most five.
Let a, b now denote the counting targets, each at most two. We can store two counts u, v in
base four, but use base sixteen to add contributions from six pipes p
j 
at once without a carry.
The register update on one arc is
u + 4v 7 −→ y = u + 16v +
5
∑
j=0
cost(p
j 
) 7 −→ (y mod 16) + 4⌊y/16⌋,
with the last step subject to the count tests. A forbidden pipe costs 256 and forces rejection.
Otherwise the low digit before reduction is at most 2 + 6 < 16, so there is no carry. The two new
counts are y mod 16 and ⌊y/16⌋. The transition requires them to be at most a, b respectively
and stores them again in base four. Along our run they increase weakly to exactly a, b. The
stored value thus stays in the range from zero to the accepting value a + 4b. By the product
argument the run survives this step. At pair number i, counting from zero, the first two branches
set free bits 2i and 2i + 1, respectively. The remaining branches set no bit. Induction over pairs
gives a run at full depth with the chosen free mask.
18.4 Recovering the multiset and returning to preferred coordinates
Each arc of the final product contributes its toll, the inner sum over the six tune positions in
our formula for X. Runs may be arbitrarily long. The key to summing their tolls is that all
arcs inside a strongly connected component have zero toll. We show that generate includes X
among its totals at the source.
The procedure groups states into strongly connected components. We need only that every
reachable state belongs to a unique part, that arcs between parts go to strictly larger indices,
and that arcs within a part have zero toll. The depth-first traversal visits all reachable states,
and the subsequent traversal assigns an index exactly when adding a state to a part, skipping
states already assigned. The last two properties are checked directly on the arcs.
For each part, in decreasing order of its index, the algorithm includes the empty multiset if
the part contains an accepting state. For each exit to another part it also adds the exit toll to
every total already listed at that other part. Consider any suffix of our accepting run starting in
the current part. If it does not exit, its total is empty. Otherwise its first exit contributes the
first possibly nonzero toll, and the remaining suffix has its total listed by induction. The sum
using plus is exact here, since every suffix of our run fits the two entries per lane (Section 17.4).
Removing duplicate exits and duplicate totals preserves this argument. We need no interpretation
of a sum from some other walk that exceeds a lane capacity.
Applying the induction at the source gives X. Thus whenever a job processes our anchor
Cut, its map src includes X under the profile obtained from the free mask and the multiset with
locations erased.
Proof of Proposition 18.1. Fix the preferred coordinates at the crown and consider any one of
its cuts. Temporarily choose a standardization minimizing the index of this Cut, transporting
the free choice with it. The cut condition is preserved, since even the shift by three angular units
in the reflected normal leaves phase coincidence unchanged. By Lemma 17.4 the minimum test

19 Rhythm and reachability along cyclic walks 105
in pages therefore selects this Cut as an anchor job. The preceding construction puts the exact
anchored multiset in src in these temporary coordinates.
For each profile in that map the code tries all elements of the signature stabilizer and retains
every element attaining the minimum transformed profile. Among these is the change back to
the fixed preferred coordinates. It sends both the Cut and the located multiset to their correct
values by Lemma 17.4. Retaining all ties is what allows the same preferred coordinates to work
for every cut, even though the temporary coordinates may depend on the cut.
Finally pages takes the union of the results of the parallel jobs for each profile, then sorts
and removes duplicate Worlds on each Page. This gives the asserted simultaneous coverage and
unique indices.
Only the enumeration of Worlds used the split walks. Section 20 uses the original Harp arcs,
so a beat with several simultaneous moves still has its original transition available between the
two Worlds just proved to be present.
19 Rhythm and reachability along cyclic walks
Suppose we observe a symbol y at a phase P . Can a proposed transition occur earlier than P ?
At a crown, for example, we can include both phases in a sufficiently fine trajectory with all the
normal and landmark phases. We must then be able to fit the transition into a closed walk on
the states of Section 18 through P . Every symbol along the walk must be allowed on its own
side of P or at P itself.
We turn this necessary condition into a reachability test. The same test will apply to walks
recording the pipes at one crown and to walks recording Rays along an active edge. The
implementation is in rhythm.rs.
19.1 Signals and performances
Fix a clock as in Section 17. Write κ(X, Y ) for the comparison of the phases of angles X, Y ,
with values 0, 1, 2 (PRE, EQ, POST) according as the first phase is earlier than, equal to, or later
than the second. We use the same notation with a phase in either argument. For slots i, j and
comparison k = κ(X, Y ), the function gap implements (16) from the first angle to the second,
gap(i, j, k) = (13 + 2j − 2i − k) mod 12. (18)
The added multiple of 12 keeps the unsigned subtraction in range.
A signal assigns a symbol from a finite alphabet to every angle. We index the alphabet from
zero. A Relation R supports a signal s if
R
(
s(X), s(Y ), κ(X, Y )
) 
= 1 for all angles X, Y,
including X = Y . A symbol may occur at many different phases.
There are two ways we will read a walk. At a crown we can read six pipes with their slots in
parallel, one step per phase (Section 20). Along an active edge we can read Rays serially, one
step per angle (Section 21).
A Pulse is a finite directed multigraph whose arcs each carry a list of N symbols, with N = 1
or 6 fixed throughout the graph. Each arc has two flags, vital and end. A performance of s on
this graph consists of the following designations, subject to a walk condition.
• In a serial performance (N = 1), designate at each angle an arc carrying its symbol. At
every angle in slot zero this arc must have vital set. It may also be set in other slots.

106 The chromatic number of the plane
• In a parallel performance (N = 6), designate at each phase an arc with vital set, carrying
the list of symbols at the six angles of that phase, in any order.
In either case a designated occurrence has end set exactly when its phase is the end phase of the
clock.
The designations at all angles or phases are fixed in advance. The walk condition is that
every finite set of phases extends to a finite set on which these designated arcs form a cyclic walk.
In the serial case we read all the angles over this set once in angular order. In the parallel case
we read the set once in phase order. Successive endpoints must agree, including at wraparound.
To preserve a performance we must retain all these designations, tracking any changes of index.
19.2 The column test
Consider the column M (x, k) = R(x, y, k) of a supporting Relation. An occurrence of y at phase
P makes P an anchor. All symbols along a designated walk through P must satisfy this column
at their actual comparisons with P . Cut the walk at each vital arc at P . The pieces between cuts
run from just after one such arc to just before the next, possibly in zero steps. We can test for
these paths by searching forward and backward, keeping a flag to distinguish the two sides of P .
The procedure Pulse.test works for any input bits M (x, k) without knowing P . It returns
new bits of this form and reports bits for each arc and comparison through outcome.
For an arc e from a to b, the pair (e, k) is allowed by read if M (x, k) = 1 for every symbol x
on e, with k = 0 excluded when end is set. We double the state space, using a flag to record
whether we have passed the anchor. For an allowed pair the new endpoints src and dst are
(a, ⌊k/2⌋) −→
{
(b, 0) if end is set,
(b, ⌊(k + 1)/2⌋) otherwise.
Thus an equality changes the flag from zero to one unless it falls at the end phase. Leaving the
end phase always resets the flag to zero.
Call an allowed pair special if k = 1 and the arc has vital set. In the graph of the other
allowed pairs, let F be the states reachable from destinations of special pairs, and B the states
from which sources of special pairs can be reached. We include paths of length zero. The test
reports a bit for (e, k) precisely when it is allowed, its source belongs to F , and its destination
belongs to B. This applies also to the special pairs themselves. Each reported bit sets the new
bit (x, k) for every symbol x on e, starting from an empty column.
Lemma 19.1 (Column Lemma). Let a signal s have a performance on the given Pulse. Suppose
that for some phase P , the input column contains (s(X), κ(X, P )) for every angle X. Then the
updated column still contains all these bits. For every designated arc occurrence the test also
reports the bit for its arc and the comparison of its phase with P .
Proof. Choose any occurrence to protect and take a cyclic walk through its phase, P , and the
end phase. Every occurrence on this walk is allowed at its actual comparison. Indeed, all its
symbols satisfy the column condition, and the end phase can never precede P .
The walk lifts to a cyclic walk on the doubled states. The source flags for the three comparisons
are 0, 0, 1 and the destination flags are 0, 1, 1 before the end reset. Since the walk includes P , it
cannot pass from an earlier to a later phase without visiting the equality. Since it includes the
end phase, the reset occurs at each wraparound in phase order. In the serial case this happens at
the end of each slot. If P itself is the end phase, there are no later phases and the reset occurs
at equality.

19 Rhythm and reachability along cyclic walks 107
At least one occurrence is special, namely the one at P in a parallel walk or the one in slot
zero at P in a serial walk. Cut the cyclic walk at every special occurrence. Between consecutive
cuts we have a walk from a destination of a special pair to a source of a special pair, possibly of
length zero. Every state on this walk lies in both F and B. This accounts for all states of the
walk, including the endpoints of the special occurrences. Hence every occurrence on the walk
contributes its reported bit and all its symbol bits. The chosen occurrence was arbitrary.
For a supporting Relation use M (x, k) = R(x, y, k) in column y. Each occurrence of y supplies
a possible anchor P . Applying Lemma 19.1 separately to each such occurrence on the same input
shows that the update preserves support. No choice of a single representative occurrence of y is
required.
Simultaneous columns. The code handles 256 columns at once. Each symbol has one Block
of three Sets, one set of columns per comparison, and the output for each arc has the same form.
For reachability, consecutive arcs with the same Way have their permissions united separately for
each comparison. They agree in both endpoints and both flags, so this gives the same edges and
initial sets column by column. The two loops in flood propagate the forward and backward sets
by union along permitted edges until a full scan produces no growth. Thus they compute the
two reachability closures. The final pass reads each arc individually against the original input,
intersects with the two closures, and constructs the updated columns in a fresh array.
19.3 Restricting and transporting relations
When arcs are deleted, Pulse.shrink retains the symbol indices still used, and states retains
the state indices still used. Each procedure returns the increasing list of retained old indices and
rewrites the arcs with their new indices. If all designated arcs survive, so does the performance.
We detail the corresponding operations on Relations, whose columns are stored in consecutive
batches of 256.
Restriction and reversal. For a list u of old indices, restrict forms the submatrix with
entries R(u
i
, u
j 
, k). It selects rows directly and copies runs of consecutive columns, ending each
run before a word boundary in either array. A run therefore has length between 1 and 64 and
stays within a single batch in each array.
Reversing the order of two angles transposes their pair of symbols and sends the comparison
k to 2 − k. We use this operation both to enforce symmetry and to transfer support between
alphabets. The operation meet replaces R(x, y, k) by
R(x, y, k) ∧ R(y, x, 2 − k).
Both bits are required for any actual pair. Updating in place works because the reversal is an
involution.
The routine transpose transposes a 64 × 64 bit matrix by successively exchanging corre-
sponding row and column address bits of weights d = 32, 16, . . . , 1. At a given weight, pair each
row whose bit is zero with the row d places later. The mask selects columns whose bit is zero.
Shifting the first row right by d and taking the masked exclusive OR with the second row gives
exactly the differences between the two groups of entries to exchange. Applying these differences
to the second row and, shifted left by d, to the first row effects the exchange. The initial mask
selects the low 32 columns. Its exclusive OR with itself shifted left by d/2 gives the mask for the
next weight when d > 1. The last mask update is unused.

108 The chromatic number of the plane
Transfer between alphabets. Suppose two signals use the same clock. We can transfer
support from one alphabet to the other if we know a list including the correspondence of their
symbols at every angle. The procedure deposit adds bits to a destination Relation R
′ 
by the
rule
i 7 → x, j 7 → y, R(i, j, k) = 1 =⇒ R
′
(y, x, 2 − k) = 1. (19)
The list need not describe a function. The outer loop groups consecutive entries by their source
word, the inner loop by their destination word. Take the outer group w containing j 7 → y and the
inner group v containing i 7 → x. The source bit enters the temporary matrix in row x mod 64
and column j mod 64. Transposition and the write for j 7 → y put it in the position in (19). The
writes use bitwise OR, so all contributions are retained.
To see that the new Relation supports the second signal, apply (19) to each reversed pair
of angles of the first signal, using its supporting Relation. In particular gather uses u
i 
7
 
→ i
to reindex a signal whose symbols are all retained. Its result is the transpose of the selected
submatrix with comparisons reversed, which suffices for support.
20 Sheets for the angular data of a crown
A Page lists possible states for a given crown profile. Which states can follow one another? A
beat constrains the six pipes and also moves each landmark it crosses back by one gap, before
any renumbering. We use both conditions to put transitions on the Page. The Column Lemma
will then let us test each transition against every kind of landmark in the profile. A second test
asks what can be seen from the other end of an active edge. The code is in sheets.rs.
20.1 The Sheet invariant
Fix a crown of type t ∈ {D, P}, with its preferred coordinates and the clock ending at the normal
N
0 
of Section 17. A Label at an angle consists of the pipe there and the slot of the angle. A
Staff is a directed arc between Worlds carrying six Labels in slot order. Loops are allowed. A
Sheet equips a Page with a directed graph of Staffs and a Relation on the Label indices. In the
terminology of Section 19, the indices are the symbols and the Staffs are the arcs of a parallel
Pulse.
Call each distinct atom in the profile’s landmark totals a mark. Thus a landmark is an
occurrence of a mark. The structure Marks lists the marks once each in atom, with a bit in
twice for each that occurs twice. Recall that each non-free lane has at most two landmarks, and
a pipe displays any given atom at most once. Thus at a crown of this profile each mark occurs
at exactly one angle, or at exactly two distinct angles if its twice bit is set.
Definition 20.1 (Sheet invariant). A Sheet carries the crown if it has the following properties.
1. Its Page has the preferred profile of the crown, and m is the structure of marks for that
profile.
2. Its list c of distinct Labels contains every occurring Label. Its Relation r supports the
signal of Label indices.
3. At each phase we have a designated Staff in
 pulse from the World immediately before that
phase to the World immediately after it, each with its unique index on the Page. The Staff
carries the six actual Label indices in slot order, has vital set, and has end set exactly at
the end phase.

20 Sheets for the angular data of a crown 109
These designations give a parallel performance. Indeed, extend any prescribed finite set of
phases to a sufficiently fine trajectory for this crown containing all its normal and landmark
phases. By the matching of Worlds in Section 18, the designated Staffs then give a cyclic walk.
20.2 Building Staffs and the initial Relation
Lemma 20.2. Given the Lyre and Pages of Proposition 18.1 and a valid pair table B
t
, the
construction Sheet::new on the Page of the preferred profile gives a Sheet carrying the crown.
Proof. Consider a phase and the actual Worlds on its two sides. Both are on the Page by Proposi-
tion 18.1. The corresponding Cuts are joined by the actual beat in the Harp by Proposition 17.1.
We show that staffs includes the transition between these Worlds with the pipes of this beat.
Admissible pipes. The lookup bit assigns a separate bit to each mark, zero to atoms in free
lanes, and the high bit BAN to every other atom. The procedure checks that the mark bits lie
below bit 31, reserved for BAN. Taking the union over the atoms displayed by a pipe p gives its
mask pipe[p]. An occurring pipe cannot have BAN set. In addition, domain requires the profile’s
landmark count in each icon lane j to be at most max[p][j] from the proof of Lemma 17.2. This
holds for every occurring pipe, since the count is the number of hits for a non-free icon and is
zero for a free icon.
Moving the landmarks. For each World, World.slots computes two sets at each location i,
namely the set S
i 
of marks present and the set D
i 
of marks present twice there. It records a
double occurrence when a bit was already present at that location. Use these sets for the World
before the beat. Let C
i 
be the set of marks displayed by the beat pipe in slot i. The code assigns
BAN to pipes outside the domain, but our six pipes belong to the domain. Just before the beat, a
landmark at the crossing angle in slot i has preceding slot i. Hence C
i 
⊆ S
i
, as required by the
subset test.
With indices taken modulo six, the presence sets just after the beat, before renumbering slots,
are
(S
i 
△ C
i
) ∪ D
i 
∪ C
i+1
. (20)
Indeed, a crossing removes one occurrence at i. The symmetric difference removes its bit, and
D
i 
restores the bit if a second occurrence was there. For instance, if two landmarks of the same
mark were in gap i and one crosses, the mark remains in gap i and now appears also in gap
i − 1. Simultaneously each crossing at i + 1 moves a landmark to i, since the slot immediately
preceding that landmark has changed. This explains the last term even if the same mark crosses
in two slots. If the low bit of crossed is set, we have crossed N
0
. This is precisely the end phase,
when the code rotates the resulting array one place forward.
The arrays head and next link all Worlds with each given Cut. Among the Worlds with the
destination Cut, staffs therefore finds the actual one by comparing its presence sets with the
computed ones. For an actual World the presence sets and the profile even determine all location
multiplicities. A mark with total two is either doubled at its sole location or present once at
each of two locations. Every arc receives vital and the end flag just determined.
Labels and their pairs. With n pipe indices, the code first writes i n + p for pipe p in slot i,
using the checked conversion short. Shrinking this alphabet gives precisely the list of distinct
Labels used by the arcs and rewrites the arcs with the corresponding indices. This supplies the
required Staffs at all phases.

110 The chromatic number of the plane
Finally take any two angles with pipes p, q and coded gap d, computed from their Labels and
phase comparison by (18). We have q ∈ B
t
[p][d]. If d̸ = 0, the angles are distinct, so every mark
shared by their pipes belongs to twice. At d = 0 the code omits this last condition, as required
for an angle paired with itself. Hence the initial Relation contains every required bit.
20.3 Using the cyclic walks
For each set bit of the Relation, pairs emits the ordered triple of first pipe, coded gap, and
second pipe, again using (18). Consequently it emits every actual triple (p, d, q). Conversely,
limit deletes bits whose triples fail a supplied predicate. It preserves carrying whenever the
predicate holds for all triples at this crown in preferred coordinates.
A Staff used at a crown must be compatible at equality with its own six Labels. It must also
fit into walks witnessing every mark in the profile and enough diagonals as left letters. These
witnesses can come from different walks. We apply the necessary reachability tests of Section 19
to both requirements.
Lemma 20.3. The operation press preserves carrying, with the same designated Staffs up to
reindexing.
Proof. The tests on the successive batches of Relation columns preserve support by Lemma 19.1.
Fix a designated Staff at a phase P . For each of its six Label indices use that index as the
column and P as the anchor. The test reports the Staff’s EQ bit in this column. Thus none of
the checks of the six indices clears the Staff’s keep flag.
Now take any occurring Label as column, anchoring at any one of its occurrences. The same
Staff at P has an output bit for the comparison of P with this anchor. The code takes the union
of the three comparison sets. For each mark and each diagonal it checks whether this union
meets the set of columns displaying the mark or having the diagonal as left letter, respectively.
Thus saw records, for this Staff, every mark displayed by a pipe anywhere at the crown and every
diagonal occurring there as a left letter.
For type D the two diagonals are both blockers, and for type P at least four of the five are
blockers (Section 12.2). Each blocker appears on an open regular arc, so occurs as a left letter.
The pairs of sector colors at indices i, i + 2 enumerate the diagonals once for i = 0, 1 at D and
i = 0, . . . , 4 at P. These are precisely the tests using color_at. For an actual profile the number
of marks is at most the number of landmarks, at most 2 · 4 + 4 at D and 2 · 10 + 5 at P by the
icon and wall bounds. Including the diagonal bits thus uses at most 14 and 30 bits, respectively.
The code checks for every Sheet it presses that all these bits fit below bit 31. All mark bits and
the required two or four diagonal bits are therefore present, so the Staff survives.
The final meet preserves support. The call to clean shrinks the symbols and states of the
Pulse, restricting the Label list and Relation by the same old symbol indices and the Page by
the same old state indices (Section 19.3). Every occurring Label and every required World thus
occur on designated arcs.
20.4 Comparisons across an active edge
We can test a pair of Labels more closely when one of its pipes is active. Suppose that u is our
crown and its pipe p at angle X leads to a node v. Use the coordinates of v specified by p, so
that the frame G
p 
stored in the pipe maps them positively to our coordinates. At a second angle
Y let the pipe at u be q and the gap from X to Y be d. We claim that
Shadow[p][q][d]

20 Sheets for the angular data of a crown 111
X, p
Y, q Y, w
Z Z
u v
Figure 14: Two squares sharing the active edge uv. A single choice of w at v in direction Y must work
for every mark at u. For each mark requiring a witness away from Y , we can vary Z but must find a pipe
at v compatible with this same w at the gap from Y to Z.
contains the pipe at v in direction Y . This allows us to use the same pipe at v in tests against
all the marks at u, as illustrated in Figure 14.
To verify the claim, take a valid Source as in Definition 16.1. Its selection covers the square
in directions X, Y . The loop in Shadow::new visits every reached corner of type t and tries both
axes as the active one. In a representative of this square let i be the corner for u and j the axis
for X. The corner for v is obtained by toggling bit j of i. The other outgoing axis there still
gives direction Y . This also holds for degenerate squares with the corners recorded separately.
Write C
u
, C
v 
for the two corner frames into square coordinates. The loop tries every stabilizer
element g at u, hence in particular the map from its corner coordinates to our preferred ones. It
transforms the two pipes to p, q, negating the local gap first if j = 1 and then applying the sign
of g to obtain d. The map from the corner coordinates at v to those specified by p is
h = G
−1
p 
gC
−1
u 
C
v
.
Both coordinate systems at v use its standard signature, so this is a stabilizer element there.
The code inserts the image under h of the other outgoing pipe at v, as claimed.
The test shade uses this table for a pair of Labels x, y at X, Y , with the pipe at X active.
We must find one candidate w at v in direction Y compatible with a witness for each mark of the
profile at u. The witness direction Z may depend on the mark. At level zero we test only pairs
for which the pipe of y displays a mark. At level one we test every pair with the pipe of x active.
Lemma 20.4. For a valid Source and its Shadow table, shade preserves carrying at either level.
Proof. Denote the pipe and slot of a Label z by p
z 
, i
z 
. Fix a Label x with active pipe p = p
x
.
For each mark j the code forms a group of pairs (z, ℓ) such that p
z 
displays j and the current
Relation has R(z, x, ℓ) = 1. With x fixed, the lookup f is
f (z, ℓ) = Shadow[p][p
z 
][gap(i
x
, i
z 
, 2 − ℓ)].
The comparison is reversed because the Relation compares z with x, whereas the Shadow gap
starts at x.

112 The chromatic number of the plane
If Y, Z have phase comparisons k, ℓ with a common angle X, the order relative to the phase
of X restricts their mutual comparison. The possible comparisons of Y with Z used by span are
span(k, ℓ) =













{0} k < ℓ,
{2} k > ℓ,
{1} k = ℓ = 1,
{0, 1, 2} k = ℓ̸ = 1.
When testing R(y, x, k), the code seeks a single w ∈ f (y, k) that works for every mark j. A
mark of multiplicity one displayed by p
y 
needs no further test. For each other mark we need
an entry (z, ℓ) of its group and a comparison r permitted by span(k, ℓ) such that, with t
′ 
the
neighbor type,
R(y, z, r) = 1, e = gap(i
y
, i
z 
, r)̸ = 0, B
t
′ 
[w][e] ∩ f (z, ℓ)̸ = ∅.
Thus the choice of z, ℓ, r may depend on the mark.
Consider a first deletion that would destroy support. The test deletes (y, x, k) and (x, y, 2 − k)
together, so by ordering the actual angles accordingly we have an occurrence of (y, x, k) at Y, X.
Use u, v as above. The pipe w at v in direction Y belongs to f (y, k). We show that this one
choice of w passes the test for every mark j.
If j occurs only once and is displayed at Y , the test for j is satisfied directly. Otherwise it has
a witness at an angle Z̸ = Y . With z its Label and ℓ = κ(Z, X), the pair (z, ℓ) was in the group
for j when the group was formed, since support held then. The true comparison r = κ(Y, Z)
belongs to span(k, ℓ). By support R(y, z, r) = 1 is still available, and e = gap(i
y
, i
z 
, r)̸ = 0 since
the angles are distinct. The two lookups use the same frame at v, fixed by p, and this frame
preserves orientation. Thus for the fixed choice of w the actual pipe at v in direction Z belongs
to
B
t
′ 
[w][e] ∩ f (z, ℓ).
This proves the required intersection for j. The proposed deletion therefore cannot occur.
Skipping the test for unmarked p
y 
at level zero preserves the same conclusion.
20.5 Coverage and feedback to the Source
For a given crown type, Sheet coverage means that every actual crown of that type has a carrying
Sheet in the list for that type.
Proposition 20.5 (Sheet coverage). Starting from a valid Source, develop applied to the Pages
of Proposition 18.1 gives Sheet coverage for the specified type. Given coverage for both crown types
and a valid Source, reflect gives a valid Source, and cascade preserves both Source validity
and Sheet coverage.
Proof. The procedure prepare applies limit with the Source pair table and interleaves calls to
press and shade. Each step preserves carrying by the pair table invariant and Lemmas 20.3
and 20.4. A carrying Sheet has a designated Staff at every phase, so its arc list is nonempty and
live holds. The parallel map develop initializes and prepares a Sheet from every Page, keeping
all live Sheets. Lemma 20.2 thus gives coverage.
For each crown type, reflect takes the union of the triples from pairs over all its Sheets.
This covers all ordered pairs in preferred coordinates. Applying all elements of the signature
stabilizer to both pipes and the gap restores coverage in every standardization. Thus the

21 The Band invariant for nodes and active edges 113
replacement pair tables are valid. The other two types retain their old tables. We may now
apply trim and paths by Proposition 16.2. Finally cascade uses this updated Source to rebuild
the Shadow tables, prepares the existing Sheets again, and retains the live ones. The same
preservation argument applies.
The union in reflect forgets which profile supported each pipe pair. We still have a carrying
Sheet for each crown. In Section 21 we shall use one such Sheet for all active edges incident to
that crown and couple the signals at the two ends of each edge.
21 The Band invariant for nodes and active edges
Consider two angles X, Y at a node u, with the pipe at X pointing along an active edge to v.
The Ray at Y on this edge records a pipe at each end. Together with the pivot at u it gives the
pipe pair at X, Y and its gap. Thus a restriction on pipe pairs at u constrains the Rays on uv.
Conversely, we can discard a proposed pair at u if no Ray on an edge with this pivot accounts
for it.
To use this correspondence on all incident edges, we make a single choice of coordinates and
angular data at each node. The Source gave pair bounds in every standardization. Here we need
one choice at each node that works simultaneously on the whole graph of Section 13. This will
also let us compare the signals at the reached corners of a square.
The finite tables in band.rs form a Band. Its three lists are square indices (sq), records for
nodes called Voices (vs), and records for active edges called Choirs (c). Many nodes can use the
same Voice, and many edges can use the same Choir. We use the conventions of Section 16.4.
Here and through Section 24, assertions about the results of program operations concern calls
that complete successfully.
21.1 From a Ray to two pipe pairs
Fix a spine view of an active edge as in Figure 12. Write p
r 
for the pivot pipe on side r ∈ {0, 1},
in side coordinates. A Ray w = (d, q
0
, q
1
) records the two pipes q
r 
in a common direction and
the gap code d from the pivot on side 0. The pivots are opposite, so the pair seen on side r is
(p
r
, d
r
, q
r
), d
r 
= (d + 6r) mod 12.
Suppose the endpoint on side r uses Voice index i
r 
and the change from side coordinates to
its preferred coordinates is g
r
. We call (i
r
, g
r
) its Port. Both coordinate systems standardize
the same signature, so g
r 
belongs to its stabilizer. Write g · d = σ(g)d mod 12 for the action
of a coordinate change on gap codes, where σ(g) is its orientation sign. The pair in preferred
coordinates becomes 
(
g
r
p
r
, g
r 
· d
r
, g
r
q
r
)
. (21)
Use the spine orientation and the clock whose end angle is the pivot direction on side 0. For
a Ray of code d the slot is u = ⌈d/2⌉ mod 6 and end holds exactly when d is even. In particular,
code 11 belongs to slot 0. For another Ray of slot v and a phase comparison k (earlier, equal,
later coded by 0, 1, 2, respectively), the function diff gives the gap
(2v − 2u + 1 − k) mod 12
by (18). The end phase is last in the clock order. Thus permits requires equality when both
Rays are at the end, POST when only the first is there, and PRE when only the second is there.
When neither is at the end it permits all three comparisons.

114 The chromatic number of the plane
21.2 Simultaneous designations
For a node in specified coordinates, an occurrence (p, d, q) means that some ordered pair of angles
has pipes p, q and gap code d. Equal angles are allowed. A Voice stores a table a of type Dyads
with domain ps of pipe indices. Write A(p, q) for the set of codes stored at its entry (p, q).
A Choir stores a Stage (s) giving a spine index id, a list y of Rays, and a Relation h on the
Ray indices. To connect this Stage to the nodes, a Link proposes Ports for one or both endpoints
(p) and lists the Ray indices still possible under that choice (row). The same choice must work
around the entire circle.
The Choir arranges these alternatives in layers (l), each with a list sides of participating
sides and a list v of Links. A split Choir has two layers with respective side lists (0) and (1), in
that order. We choose a Link from each. A joined Choir has one layer with side list (0, 1), so
one Link gives both Ports. Splitting lets us constrain the Rays at each end without listing every
combination of endpoint choices.
Definition 21.1 (Band invariant). Fix the cover, sectors, samples and choices for the crown
profiles as in Sections 16 and 18. The Band invariant requires the following data and conditions
simultaneously for the entire graph.
(i) Squares. The list sq gives square coverage in the sense of Definition 16.1.
(ii) Nodes. Each node has preferred coordinates standardizing its signature and a designated
Voice index. The type t of that Voice agrees with the node. Its Dyads domain contains
every pipe occurring there in preferred coordinates, and d ∈ A(p, q) for every occurrence
(p, d, q) there.
The Voice has n marks, numbered from 0 to n − 1. At an angle with pipe p, the marks
present are given by dot at p. Each mark occurs at exactly two angles if its twice bit is
set and at exactly one angle otherwise.
• For a crown, we use the preferred coordinates already chosen. The field sheet gives a
Sheet carrying the crown, with its designated Staff arcs as in Definition 20.1. The
marks are those of the Sheet, with dot obtained from its pipe masks by removing the
BAN bit.
• 
For types T and S there is no Sheet. The field tip lists in increasing order the distinct
occurring pipes that spend tokens, i.e., have nonempty spent. Each entry gives one
mark, present precisely on that pipe. Thus n is the list length and all twice bits
vanish.
(iii) Active edges. Each active edge has a fixed spine view and a designated Choir index. Call
a spine reversible if the two sides have the same type and their pivot pipes lie in the same
orbit of the signature stabilizer (reversible in chordal.rs). For such a spine we require
i
0 
≤ i
1 
for the two designated Voice indices in the chosen view.
The Stage has the correct spine index and includes the Ray at every angle in this view. Its
Relation supports the signal of these Ray indices for the clock of Section 21.1. Thus for
every ordered pair of angles, including equal angles, the bit for their two indices and their
phase comparison is set.
In each layer there is a designated Link, by index. Its Ports give the designated Voice
indices and the actual changes from side to preferred coordinates on the participating sides.
Its row contains the index of every Ray occurring on this edge in the fixed view.

21 The Band invariant for nodes and active edges 115
In particular, the Link in a layer is chosen once for the whole edge. The allowed rows may
contain additional Rays. Even when several edges share a Link, the row must contain all the
Rays of each of them.
By preservation we mean that the same designations still work, following indices through
restrictions of lists and using the Link induced by the two designated Links of a split Choir when
we join its layers. For square coverage we may change representatives. In a fork, which makes a
copy of a Choir, we will explicitly specify which edges transfer to the copy. Their spine views
stay fixed.
We record the representation conventions used below. The array ord assigns the pipes of the
Dyads domain consecutive ordinals starting at 1. Ordinal 0 is reserved for pipes outside the
domain, where no support is required. Each matrix entry stores a bit set of gap codes. The
constructors enforce n ≤ 31, with dot using only the n low bits. The Stage list is sorted without
duplicates, its gap codes lie in {0, . . . , 11}, and each Link row is a bit set for this list with no
bits set outside its range. Restriction to a subsequence in increasing index order preserves the
ordering.
21.3 Two local reductions
The constructor Voice::bell presses a noncrown Voice, and Choir::new presses its Stage. We
check both reductions now, including the version of press used later on crown Voices.
Lemma 21.2. Voice pressing preserves the node conditions of Definition 21.1 for every node
using the Voice. Stage pressing preserves support for every actual edge signal on the Stage.
Proof. 
For a crown, Voice.press passes the Dyads test d ∈ A(p, q) to limit on the Sheet and
presses the Sheet. All occurrences pass this test. By Lemma 20.3 the Sheet still carries the
crown, and rebuilding Dyads from the Sheet by pairs restores all required occurrences.
At a node of type T or S we use every marked pipe r to test a pair. The direction of r may
coincide with either angle of the pair. Take oriented gaps in [0, 6). If two successive gaps have
codes d, e, the possible codes for their sum are
S(d, e) =
{
{d + e − 1, d + e, d + e + 1} if both codes are odd,
{d + e} otherwise,
with all entries reduced modulo 12, including when the sum wraps around the circle. Indeed,
two nonzero fractional parts can sum to less than, exactly, or more than one. If either gap is
integral, addition of the codes is exact.
For an occurrence (p, d, q) take the angle of r in tip. We can reach it from the first angle
either directly or through the second angle. The code of the resulting gap witnesses the test
A(p, r) ∩ 
⋃
e∈A(q,r)
S(d, e)̸ = ∅ for every r in tip.
The implementation sumset uses the mask 0xaaa to isolate the odd codes when d is odd, includes
their two neighboring codes, then rotates by d. The function roll rotates the low 12 bits by
combining a left shift by d and a right shift by 12 − d, then masking to 12 bits. Bits shifted past
the word on the left already contribute through the right shift. The test reads a copy of the
original table. Upon failure Dyads.limit deletes both (p, d, q) and (q, −d mod 12, p), since an
occurrence of either would give an occurrence of the other by reversing the angles.

116 The chromatic number of the plane
For both kinds of Voice, clean restricts the domain to pipes with 0 ∈ A(p, p) and copies the
corresponding submatrix. Taking the same angle twice shows that every occurring pipe survives.
Hence a Voice for which live is false, meaning that its domain is empty, can be cleared by kill.
For Stage.press, make a Pulse with one arc for each Ray. Let L
r
, R
r 
be the left and right
letters of its pipe on side r, let u be its slot and let ϵ be the indicator of the end phase. The arc
carries the Ray index and goes from
(u, L
0
, L
1
) to ((u + ϵ) mod 6, R
0
, R
1
).
Its end flag is ϵ and it is vital exactly for u = 0. The two side frames agree with the spine
orientation. For any prescribed finite set of phases take a joint trajectory at the two nodes
through those phases and the end phase, as in Section 17. Reading the arcs in angular order
matches both letters at each step and advances the slot exactly on leaving the end phase. This
gives a cyclic walk, including the transition from slot 5 back to slot 0. Thus the arcs of the actual
Rays give a serial performance. Applying the Column Lemma (Lemma 19.1) to each batch of
the Relation and then taking meet preserves support.
21.4 Construction of the Band
Lemma 21.3. Given a valid Source and Sheet coverage for both crown types, Band::new produces
a Band satisfying Definition 21.1.
Proof. The Source supplies square coverage directly. We first choose Voices for all nodes, and
then choose Choirs using these fixed node choices.
Voices. For each crown take a carrying Sheet. The constructor Voice::crown takes its marks
and uses Dyads::sheet to form the domain from its Labels and the gap sets from pairs. These
cover all occurrences by Section 20.
A node of type T or S can spend any given token at most once by Lemma 13.3. Thus a pipe
spending a token occurs at most once. Any two distinct such pipes occurring at the node are
compatible at some nonzero gap. The function fans starts with the mask active of spending
pipes admitting a partner at gap zero in the Source pair table. This includes every spending
pipe that occurs, by pairing its angle with itself. For each p the mask compat is the union of
its allowed partner sets over the eleven nonzero codes. The recursion grow emits the current
list, beginning with the empty one. It tries the remaining pipes in increasing order, and after
appending p keeps only later candidates belonging to its compatibility mask. Thus for each
standardization the recursion generates, among other lists, exactly the spending pipes that occur
in those coordinates, in increasing order.
Choose a standardization minimizing that list lexicographically. The signature stabilizer
permutes pipes and preserves the spending predicate, so the minimum passes the comparison
with every sorted image in fans. With that list as tip, Voice::bell uses as its domain the
listed pipes and all nonspending pipes passing the gap-zero test. Restriction of the Source pair
table to this domain gives the required Dyads. Each mark occurs once by token uniqueness, and
the initial press is valid by Lemma 21.2.
Choirs. Initially the Choir index equals the spine index. On a reversible spine we can swap
sides to respect the required order of Voice indices. Indeed, we can carry the pivot at the proposed
side 0 to the required pivot by the stabilizer, and matching one pivot already matches the linked
pair by Section 16.

21 The Band invariant for nodes and active edges 117
We must still choose a view for each edge. On side 0, Choir::new keeps only one map g for
each image of the pivot under the stabilizer. Let p
∗ 
be the pivot in the already fixed preferred
coordinates of that node. Choose the retained g with gp
0 
= p
∗
. Applying g
−1 
to these preferred
coordinates gives side coordinates with the correct pivot, hence a spine view of the edge, since
the pivot specifies the full linked tuple. This choice may reverse the angular order in the view,
but it leaves the numbering of the endpoints and thus the order of their Voice indices unchanged.
Once the view is chosen, the required map on side 1 is available because the code uses the whole
stabilizer there. We make this choice independently for each edge at construction time, keeping
all preferred node coordinates fixed.
By Lemma 16.3 all Rays in that view occur in the list from Source.rays. Given two actual
Ray occurrences, their phase comparison passes permits and the code given by diff is the gap
between their angles on both sides. Both Source pair tests in Stage::new therefore pass. This
initializes a supporting Relation, which stays supporting under Stage pressing by Lemma 21.2.
Each Choir initially has two layers. Each required Port is included since the transformed pivot
occurs and so admits itself at gap zero in its Voice. For any actual Ray, the triple in (21) is an
occurrence at the indicated node. This is exactly the Dyads test for the row bit in Choir::new.
The resulting Links therefore meet all the requirements simultaneously.
21.5 Propagation between nodes and edges
Lemma 21.4. The operations tidy, receive, play and fork of band.rs preserve the Band
invariant.
Proof. We follow the designations of an arbitrary node or active edge through each operation.
Restricting a Choir. The operation tidy keeps a Ray index x exactly when the Relation
contains (x, x, EQ) and in each layer some Link row contains x. For an occurring Ray, pairing
its angle with itself gives the diagonal bit and the designated Links supply all the row bits. The
increasing list of retained indices restricts both the Ray list and the Relation. Its inverse on
the retained indices reindexes every row, discarding deleted indices. No designated Link has an
empty row, so removing such Links is also valid.
From nodes to edges. For each participating side of a Link, receive retains the Rays whose
triples (21) pass the current Dyads test. All occurring Rays of an edge pass each test on its
designated Link. The remaining row of that Link displays every mark on the side being tested
and all twelve values of the side-0 gap code. Indeed, the actual Rays include one at every angle,
hence at each angle carrying a mark and at each of the six integer offsets and in each of the
six open intervals between them. The masks accumulated by union therefore equal 2
n 
− 1 and
2
12 
− 1, respectively, since even extra entries have bits in range. This holds also on testing the
second side of a joined Link after the first. Thus the test can clear any failing row and then
apply tidy.
From edges to nodes. For each live Voice the operation play starts a blank Dyads table yes
on the same domain. Every Link using this Voice on a participating side contributes (21) for
each Ray in its row whose transformed pipes are both in the domain. If a previous restriction
removed either pipe, the write to yes has ordinal zero on at least one axis. It cannot affect any
entry tested by Dyads.limit, which iterates only over the domain. Take an occurrence (p, d, q)
at a node using the Voice, with p active. At the edge of this first pipe use its designated Link on

118 The chromatic number of the plane
our side and the Ray in the direction of the second angle. Its contribution is exactly (p, d, q).
Thus Dyads.limit can demand a contribution whenever the first pipe is active. Reverse deletion
is valid as in Lemma 21.2, and the subsequent Voice press preserves all node conditions. The
jobs for distinct Voices read the same Choir tables and write to distinct Voices.
Partitioning the Links. The operation fork copies a Choir and partitions the first layer’s
Links according to whether the side-0 pivot, transformed by the Port, displays a mark at the
indicated Voice. The copy keeps the marked part and the original keeps the other part. Transfer
an edge to the copy exactly when its designated first Link goes there. All other data needed by
the edge are present in either copy, for both split and joined Choirs.
22 Consistency tests on a single active edge
Fix a Band satisfying Definition 21.1. At an active edge, the two endpoints see the same family
of Rays, one for each angle. We use this fact twice in chordal.rs. First we test whether two
Links, one at each end, can describe the same edge. Then, within a Link, we test whether each
Ray can coexist with witnesses for all required marks and gap codes. Each test can constrain
the rows even when the Choir stays split.
22.1 Joining the two sides
Write R(L) for the set of Ray indices in the row of a Link L. For a Ray of index x, write d
x 
for
its gap from the pivot on side 0 and q
x,r 
for its pipe on side r. If a Link has Port (i, g) on side r,
we say that x exhibits a mark of Voice i there if the corresponding bit of dot is set at the pipe
gq
x,r 
in preferred coordinates.
Suppose a Choir is split. The operation tie considers every pair (L
0
, L
1
) of Links, one from
each layer. Put
R
01 
= R(L
0
) ∩ R(L
1
).
For each side r and each mark at the Voice of L
r
, we require some x ∈ R
01 
exhibiting that mark.
We also require {d
x 
: x ∈ R
01
} = {0, . . . , 11}. The witnesses may differ from one requirement to
another. Finally, on a reversible spine we impose the order i
0 
≤ i
1 
on the two Voice indices from
Definition 21.1.
For each L
r
, needs forms a list of subsets of R(L
r
), one per mark and, on side 0 only, one per
gap code. It keeps the nonzero words of each mask with their word indices. Thus fills tests
exactly that the opposite row intersects each subset, even when some subset is empty. Testing
both lists implements the conditions on R
01
.
Lemma 22.1 (Joining Links). For any limit on the number of pairs to store, tie preserves the
Band invariant. With a limit at least the number of passing pairs, it produces a joined Choir
from a split one.
Proof. For any actual edge assigned to this Choir, the designated pair passes. All occurring Rays
belong to both rows. Every mark occurs at an angle, and all twelve gap codes occur as the angle
varies. The designated spine view already satisfies the order condition.
If the count is within the limit, the new layer has a Link for each passing pair, with its
two Ports and row R
01
. Use the Link of the designated pair. Otherwise the two layers remain

22 Consistency tests on a single active edge 119
separate and each row is replaced by
R(L) ∩ 
⋃
L
′ 
on the opposite side
L,L
′ 
pass together
R(L
′
).
The code accumulates these unions for both sides even after it stops storing pairs. The designated
partner contributes every occurring Ray. Thus in either case tidy can be applied by Lemma 21.4.
An already joined Choir is left unchanged.
22.2 Support for a Ray within a Link
We next apply the idea of arc consistency, testing a candidate by requiring compatible choices
elsewhere [26, Section 6]. Here the candidate is a Ray in a Link row. The tests also give
information in the reverse direction, since each comparison occurring on an actual edge must
have support in every layer of its Choir.
Fix a layer and write H(x, y, k) for the Stage Relation, with k the comparison of the two
phases in the spine clock. Let δ(x, y, k) denote the coded gap given by diff, so that, for slot
numbers s
x
, s
y
,
δ(x, y, k) = (2s
y 
− 2s
x 
+ 1 − k) mod 12
by (18). A warrant from x consists of y, k with H(x, y, k) set and δ(x, y, k)̸ = 0. We allow y = x.
Two distinct angles in the same slot can have the same Ray and different phases.
For each participating side r the warrant carries a query, called an ask in the code. If the
Link’s Port on that side is (i, g), the query asks for the Dyads bit of Voice i at
(
gq
x,r
, g · δ(x, y, k), gq
y,r
)
.
Here g acts on gap codes by its orientation sign. We say that the Link supports the warrant if
both Ray indices are in its row and, for each query, the two transformed pipes are in the Voice’s
domain and the requested bit is set.
What one occurrence requires. Suppose x occurs at angle α on an actual edge assigned to
this Choir. Every other angle β gives a warrant from x supported by the designated Link. Indeed,
distinct angles have nonzero coded gap, even when their phases agree. The Stage Relation
supplies the comparison, and each participating Voice contains the two pipes with the indicated
gap. Both side coordinates have the same orientation before applying the Ports.
We can therefore impose the following two tests on a candidate x in a Link row. Each
requirement can use its own supported warrant.
• Gap codes. For each code other than d
x 
require a warrant with d
y 
equal to that code.
If neither Ray is at the end phase, require also k = EQ. To see why this works, take
for each even code the corresponding end-phase angle β. For an odd code take β in the
corresponding slot at the phase of α if α is interior, and at any interior phase otherwise.
These choices all give β̸ = α since the codes differ.
• 
Marks. For each mark on each participating side require a warrant whose partner y exhibits
the mark, unless x already exhibits it and its twice bit is clear. Indeed, if α misses the
mark then some other angle displays it. If α displays a doubled mark then a second angle
displays it too. Even when α misses a doubled mark, one witness suffices for this test.
A warrant also gives information in the opposite direction. If no Link in this layer supports it,
its comparison with nonzero gap can be deleted from the Stage Relation.

120 The chromatic number of the plane
Testing many Links at once. The structure Score lists warrants in w by starting index x.
Each ask receives an index keyed by the side, the two ordered pipes in side coordinates and the
gap. Index zero is reserved for a vacuous query on a side outside the layer. In packet the Links
of a batch occupy the columns of a bit matrix. Let C
x 
be the column set for x in the transposed
rows cols, and Z
a 
the set of affirmative answers to query a in z. The support set for a warrant
with query indices a
0
, a
1 
is
C
x 
∩ C
y 
∩ Z
a
0 
∩ Z
a
1 
. (22)
To fill Z, on each participating side the code partitions columns by Port. For a group with Port
(i, g) it enumerates the allowed in-domain Dyads of Voice i and sends their pipes back by g
−1 
to
find the queries. The inverse acts on gaps by the same sign as g. For an allowed triple with no
registered query the code also writes to index zero. This has no effect since Z
0 
already contains
every column. In particular every support required by an actual edge is present in (22) as long
as its row bits remain.
For the mark tests we use a goal (r, A), where A is the set of pipes in side coordinates
exhibiting a particular mark through a particular Port on side r. Thus A is obtained by applying
g
−1 
to the pipes carrying the mark. For each goal j let W
j 
(want) consist of the columns requiring
it and T
j 
(twice) of the columns requiring it twice. The list hits for x contains the goals (r, A)
with q
x,r 
∈ A. The code uses a separate dictionary of sets A on each side, with indices allocated
consecutively across both sides. When it first inserts a set, it registers the goal at every pipe in
that set. It unions the column groups for all marks giving the same goal, separately recording
the groups for doubled marks. Thus T
j 
⊆ W
j 
, and membership in T
j 
implies that some mark
giving this goal requires two distinct angles in that column.
Lemma 22.2 (Ray support). The operation ac on any selection of Choirs preserves the Band
invariant.
Proof. Fix an actual edge assigned to a selected Choir and its designated column in a layer.
As the code filters the C
x 
in place, assume inductively that every occurring Ray still has this
column. Suppose x occurs at angle α. For every other angle β, the set (22) for the resulting
warrant contains our column. We check that the bit operations implement the two tests above.
Gap codes. The code gives every column credit in slots for d
x
. For each warrant it adds
its support set to the bucket indexed by d
y 
if either Ray is at the end phase or k is equality.
Otherwise it adds the set to the extra bucket 12, which is ignored in the test. Thus the witnesses
for the first test put our column in all twelve required buckets.
Marks. For a goal j the set saw starts as the complement of W
j 
, replaced by the complement
of T
j 
if x hits j. Since T
j 
⊆ W
j 
, this gives credit to every column with no requirement and to
every column in which x alone suffices. For each warrant the code adds its support set to every
goal hit by its partner y. If our column still needs a witness for j, the second test supplies one,
even if several marks share the goal.
Intersecting C
x 
with all these sets therefore retains our column. This proves the induction for
the in-place updates of the C
x
, which are then copied back to the Link rows.
Votes for comparisons. Before the intersection for x, each warrant with nonempty support
receives a vote. Votes accumulate across batches. In particular, the designated column supplies a
vote for every comparison arising from distinct angles on our edge. The operation apply deletes
only unvoted warrants from the Relation. A comparison of an angle with itself has gap zero
and never entered the warrant list. The reverse comparison also survives in each case, so meet
preserves support.
After each layer the code applies tidy and uses the resulting Ray indices to build the next
score. After all layers it presses the Stage and tidies again. These operations preserve the

23 Combining performances in a Sweep 121
invariant by Lemmas 21.2 and 21.4. Different Choirs read the same Voices and modify only their
own tables.
23 Combining performances in a Sweep
At an active edge, the Ray at an angle records a pipe at each end. We can therefore test
a proposed pair of Rays in several ways. The letters at the two ends must fit into a serial
performance around the circle. At each end that is a crown, the pipes must also occur in a
parallel performance on its Sheet. When both ends are crowns, their clocks can have different
end phases and even opposite orientations.
A Sweep puts these tests on a common clock. In an edge trial we begin with the Rays allowed
by one Link. We keep a column of the Ray Relation fixed, using any occurrence of its Ray as an
anchor. For the serial test we read the pair of letters at the two ends. For a test at one node we
project each row to the pipe there and its position on the clock. Each performance can use its
own walk through the prescribed phases. All the tests compare with the same anchor.
We give the construction in sweep.rs for a general signal, so that we can also apply it to
four nodes in Section 25.
23.1 Data for a Sweep
Fix a clock, including its orientation, as in Section 17. Partition its ordered phases into a positive
even number n of nonempty layers, numbered from 0 to n − 1. Even layers are open intervals
and odd layers are single phases, the last being the end phase. The Zone of an angle is the pair
(ℓ, s) of its layer and its slot, with 0 ≤ s < 6. These layers describe the clock and are independent
of the layers of a Choir.
Let ξ be a signal in the sense of Section 19. We call its symbols shots. In the edge trial
these are the Rays, with two layers for the open interval and the end phase. A Walk stores a
Pulse together with either an empty list or one tag per arc. We use the Voices and preferred
coordinates of the Band invariant of Section 21. The following data specify a Sweep for ξ.
1. The list
 old consists of distinct external shot indices and includes every occurring shot.
The internal index of a shot is its position in this list. The array z gives a Zone in range for
each listed shot. At every occurrence of a shot the entry must equal the Zone of the angle.
2. The serial Walk path has an empty tag list and the Pulse constructed by serial. Its input
lr associates to each shot a left and a right key in a totally ordered set. We require that
for some fixed finite list of nodes, on every trajectory for those nodes, the right key of each
shot equals the left key of the next shot when we read the angles once around the circle,
including the closing step.
3. Each Track concerns one node. To Track::new we give its Voice and a Port with that
Voice index. The sign σ of the Port’s coordinate change g must be positive if the sweep and
preferred orientations agree and negative otherwise. In shot order we supply Notes, each
consisting of a Zone in range and a pipe index for the node’s type. At each occurrence these
must be the actual sweep Zone and the actual pipe at the node in preferred coordinates.
The resulting map via from shots to Note indices may identify several shots. Composing ξ
with via gives the Note signal at this node. Once the Notes have been supplied, only the
sign of g enters this construction.

122 The chromatic number of the plane
23.2 Changing clocks and preserving the performances
Lemma 23.1 (Sweep Lemma). Given the data of Section 23.1, each of the following operations,
on successful completion, replaces old by a sublist still containing all occurring shots.
1. Apply trim with a live set containing every occurring shot. It returns the increasing list of
retained internal indices in the indexing before the operation.
2. Apply
 turn for any nonnegative number of rounds. Its initializer must, for any sublist of
old containing all occurring shots, give a Relation of the corresponding size supporting ξ
in the sublist’s internal indices. The returned Relation supports ξ in the resulting internal
indices.
Throughout, each crown Track has a tagged Walk w giving a parallel performance of its Note
signal. At every phase its designated arc has end set exactly at the sweep end phase. Its tag
records the index of the designated Staff arc on the crown’s Sheet at that phase and the offset o
taking local slot i of the preferred harp clock to sweep slot
s ≡ o + σi (mod 6). (23)
Proof of the Sweep Lemma. 
We first construct the performances and establish the tag formula,
which will let us return the results of the trial to the original Sheet. We then check that the
deletions in both operations preserve the designations and the required pair information.
Serial performance. Group each open layer with the singleton that follows it. Write q(ℓ) =
⌊ℓ/2⌋ for the number of the pair and ℓ
+ 
= (ℓ + 1) mod n. For a shot in Zone (ℓ, s) with left and
right keys L, R, let e indicate ℓ = n − 1. Up to the use of even indices 2q for the pairs, the arc of
serial is
(q(ℓ), s, L) −→ (q(ℓ
+
), s + e mod 6, R).
Its symbol is the internal shot index, its end flag is e, and its vital flag indicates s = 0.
Given any finite set of phases, take a trajectory for the given nodes containing those phases
and all singleton layers (Section 17.1). From a sampled phase in an open layer we either stay in
that layer or reach its terminating singleton. On leaving a singleton we advance to the next pair,
even if the entire open layer of that pair is skipped. The slot advances precisely on leaving the
end phase. Hence Zone.next gives Zone.start of the next angle. The key matching hypothesis
supplies the last state component, giving the cyclic walk required for a serial performance.
A crown Track. For every Track, Track::new identifies equal Notes by the address 6np+6ℓ+s
for pipe index p and Zone (ℓ, s). This address is injective on the stated ranges, and each new
Note receives a checked index distinct from the sentinel NIL. Thus via gives the projected signal
at every angle.
For a crown, fix a phase, viewed as a set of six angles, and its designated Staff arc from
Section 20. The two clocks may give this phase different coordinates. They number its six angles
in cyclic order, possibly reversed, so there is a unique offset o ∈ {0, . . . , 5} satisfying (23). This
offset can change with the phase. Put d = 6ℓ + o. For a Label on the Staff arc with local slot
i and pipe p, project looks up the Note with pipe p, layer ℓ, and slot (d + g · i) mod 6, using
the gap action of (21). Here the code applies the gap routine to a slot number. Reducing the
result modulo six gives σi mod 6, as required by (23). All six Notes occur. Consequently bit d is
present in each of the six lookup masks and survives their intersection. The code checks 6n ≤ 64

23 Combining performances in a Sweep 123
for these masks. We designate the arc generated at this bit. Its tag is the Staff arc index with
offset o. It carries the six projected Notes in local slot order, has vital set and uses the sweep
end flag.
It remains to match the states. Take a cyclic walk for the Staff performance including the
requested phases, the local end phase and all the sweep’s singleton layers. Read it in sweep order
by cyclically shifting the walk and reversing it if σ = −1. The paired layers match as in the
serial case.
Write e, f for the sweep and local end flags at the current phase. Use primes for the next
phase in sweep order. Follow one angle from the current phase to the next. Since we included
both end phases, its sweep slot increases by e, and the change in its local slot is determined as
follows.
• For σ = 1, the local slot increases by f , giving o
′ 
≡ o + e − f (mod 6) by (23).
• 
For σ = −1, the next phase is the previous one locally. We cross the local cut on arrival at
the local end phase, so the local slot changes from i to i − f 
′
. Thus
o
′ 
− (i − f 
′
) ≡ o − i + e (mod 6), o
′ 
+ f 
′ 
≡ o + e (mod 6).
For a local Staff transition A → B, the states in Track::new, omitting the paired layer, are
Sign Source Destination
+1 (A, o) −→ (B, o + e − f )
−1 (B, o + f ) −→ (A, o + e)
with offsets modulo six. The two congruences show that in each row the destination equals the
next source, including at the closing step. This proves the parallel walk condition.
Trimming the walks. Given live bits containing all occurring symbols, Walk.trim first retains
arcs all of whose symbols are live. To check the next filter, take any designated occurrence and a
cyclic walk through it and the end phase. Some arc of this walk is both vital and at the end,
using slot zero in the serial case. The procedure starts forward reachability at the destinations of
all such arcs and backward reachability at their sources. Following the cyclic walk shows that the
designated occurrence has a forward-reachable source and a backward-reachable destination. In
each direction more detects every new reachable state, so the loops reach closure. The final filter
therefore keeps all designated arcs, with their tags in the same order. The live bits recomputed
from the retained arcs still include all occurring symbols.
The loop of Sweep.trim applies this argument to the serial Walk, then to each crown Walk.
For the latter it takes the union of the live shot bits over each fiber of via, trims the Notes, and
keeps a live shot only if its Note survives. Every occurrence survives each pass. The live set can
only decrease, so equality of successive counts certifies that no further shot was lost in that pass.
In particular, when the loop stops the symbols still on the serial arcs are exactly the live shots.
All 6n Zones occur because every layer is nonempty. Also, every mark of every participating
Voice occurs at an angle whose shot is still present. By the mask bounds in Section 21 no extra
shot can set a bit outside the mark range. Thus even the equality test against the full mark
mask succeeds, and the branch for infeasibility cannot occur here. The serial Pulse now gives
the retained indices in increasing order by shrink. We use this same list to restrict via, old
and z. Renumbering the states of the walks by states preserves their incidence and arc order
(Section 19). Note indices remain fixed, and the arc filters retain the corresponding tags in order.

124 The chromatic number of the plane
Later rounds need only these projections and performances, even if rebuilding the walks from
the shorter list would give additional arcs.
Pair constraints from a Track. We have preserved the walks. We next show how to use a
Track to restrict a supporting shot Relation without losing any actual pair. First, Track.dyads
groups the columns of each batch by the second Note. For two angles in sweep slots i, j with
phase comparison k, let d be their coded gap in preferred coordinates at this node. Their two
pipes have the Dyads bit for d. As the action on gaps is its own inverse, (18) gives
1 + 2j − g · d ≡ 2i + k (mod 12).
For the one-based ordinal of the first pipe, the code places the column in ok at the residue on
the left, adding twelve before subtraction. This is exactly the residue on the right queried for
the row and comparison. This proves preservation under the Dyads intersection.
Next consider Track.press. Fix a shot column y and take as anchor the phase of any
occurrence of y. Write H(x, y, k) for the incoming bit and π for via. The Note rows for this
column are
D(u, k) = 
∨
x: π(x)=u
H(x, y, k).
The union merges rows only. For every Note occurrence, the corresponding shot contributes
the bit for its comparison with the chosen occurrence of y. At a crown we apply the Column
Lemma (Lemma 19.1) to the parallel performance just constructed. The resulting rows D
′ 
retain
all those bits. At other nodes we take D
′ 
= D. Each mark has a witnessing Note occurrence, so
taking the union over its Notes and all comparisons sets the column bit in hit for this mark.
Intersecting these sets over all marks gives keep, which contains the column also when there are
no marks. Hence intersecting H(x, y, k) with D
′
(π(x), k) and keep preserves every required bit.
The argument applies separately to every possible occurrence of the column shot.
At a crown the Column Lemma also gives an EQ output for the designated arc at the anchor.
This sets the bit in saw for the sweep slot of the chosen occurrence of y. For any phase we
can use each of its six angles in turn as the column occurrence. All six give votes for the same
designated arc. Since saw accumulates the votes across all batches before the filter is applied,
every designated arc retains its six bits and survives.
Combining the tests. The operation turn first trims with all shots live, calls the supplied
initializer and applies the Dyads intersections. This suffices for zero rounds. In each round it
tests the serial performance by the Column Lemma, applies the Track tests just proved, and
intersects with the reversed relation by meet. Taking the same angle twice shows that every
occurring shot x still has the bit (x, x, EQ). We may therefore trim with these diagonal bits as the
live set. If the list shrinks, restrict takes the submatrix in the new indexing. All the claimed
properties follow by induction on the rounds.
23.3 Trials on active edges
Proposition 23.2. For any selection of spines and any nonnegative number of rounds,
Band.trial preserves the Band invariant.
Proof. For each selected spine the operation tests all its Choirs with nonempty Stage list s.y.
Every Choir assigned to an actual edge has a nonempty list. We verify both the restrictions on
the Choirs and the resulting restrictions on Staff arcs.

24 Squares as paths and cycles of constraints 125
Links. Fix an actual edge of a selected spine and the designated Link in one layer of its Choir.
In Link.trial the shots are Rays and old lists the indices allowed by the Link row. The clock
is the Stage clock with two layers, the open interval and the end phase. The Zone is given by the
Ray’s end flag and slot. The left and right keys are the pairs of left and right letters at the two
ends. They match consecutively by the same trajectory argument as for the Stage in Section 21.
Both side orientations agree with the spine orientation. Hence on each participating side the
Port has the required sign and transforms the Ray’s pipe there to the preferred pipe. Even for
extra shots the resulting pipe index is in range, since the lookup uses a stabilizer permutation.
Finally, gather transfers Stage support to the current sublist. By Lemma 23.1 we may replace
the Link row by the returned old list.
Choirs. For each layer, Choir.trial forms a new Stage Relation by taking the union of the
contributions of its Links. Each designated Link contributes via deposit along the correspondence
from retained internal indices back to Stage indices. This supplies all bits needed for its edge by
(19). In particular the transposition and reversal of comparison in deposit give the desired bit
from the reversed ordered pair. The locked iterator assigns each Link to one worker, and the
workers combine their private Relations by union under a lock. Each layer thus leaves support
for every assigned edge, so a second layer can use the result of the first. The final tidy preserves
these designations by Section 21.
Votes for Staff arcs. Fix a crown, a phase, and a slot i of the designated Staff arc whose
pipe is active on a selected spine. The corresponding edge has just been tested. If our crown
is on side r ∈ {0, 1}, the designated Link in the layer for that side gave a Track for this crown.
The direction in question points to the other end of the edge. It is therefore at the sweep end
phase in sweep slot 3r. By Lemma 23.1, after turn there is still a designated end arc with the
correct Staff index and offset o. Solving (23) shows that Echo.ring sets the bit for precisely our
local slot,
i ≡ σ(3r − o) (mod 6).
The argument 3r + 6 − o passed to gap lies between 1 and 9. Reducing the result modulo six
therefore gives the displayed slot.
Here we vote for a slot in the local Staff. The offset in the tag accounts for the different sweep
clocks that can contribute to that Staff. Within a single Track, the six bits of saw were indexed
by sweep slots.
The Staff lists stay fixed until all trials have finished. Atomic fetch_or accumulates the
votes for each Staff index, and Echo.hear reads them after all workers have joined. It requires a
vote only in slots with an active pipe on a selected spine. We have supplied every such vote on
every designated Staff arc, completing the proof.
24 Squares as paths and cycles of constraints
The Band assigns a Voice to each node and a Choir to each active edge. On a square, two
incident active edges must agree on the Voice at their common corner. They must also induce the
same change from corner coordinates to preferred coordinates there. In shapes.rs we express
these agreements as equality of consecutive endpoint values along a path or cycle. We will use
the resulting assignments both to test square records and to restrict the rows of Links.

126 The chromatic number of the plane
24.1 From a square record to a Shape
Assume the Band invariant of Definition 21.1. Fix an actual square and a record representing
it in the Band’s square coverage, choosing the root, axes and coordinates accordingly. The
reached corners are the component of the root under active square edges (Section 13). We use
the abstract four corners even for a degenerate rhombus. Orient the edges by the order ROUND,
0 −→ 1 −→ 3 −→ 2 −→ 0.
The active edges in this component form a path, possibly empty, or the full cycle. To put a path
in order, shapes rotates the list at the break between consecutive edges if there is such a break.
A Bar is one of these oriented edges with a choice of Choir index id and a list v of possible
Maps. The Choir must have the spine of the edge. A Map records
• the side r at the source of the Bar,
• the Ray index x in that Choir for the outgoing direction of the other axis at the source,
and
• the two coordinate maps g
0
, g
1 
from the respective corners to their side coordinates.
The other-axis direction is the same at the two ends of this Bar. A Shape consists of the square
index and the ordered list of Bars, each with nonempty Map list. For each edge the procedure
tries every Choir with the required spine index, including any copies created by a fork. It obtains
the Maps by calling bar and looking up the resulting Rays by binary search in the Choir’s sorted
list. It extends every partial list of Bars by every available choice.
By Lemma 16.3, bar includes the designated spine view of the actual edge, and the Band
invariant supplies the Ray in its designated Choir. Consequently some Shape uses the designated
Choir at every Bar, and on each Bar we can choose the Map of this view. For an edgeless square
we have the empty list of Bars.
24.2 Frames, postings and Chords
We want to choose one Map per Bar and one Link per layer of that Bar’s Choir. Every chosen
Link must allow the Map’s Ray. On a split Bar both Links must use the same Map. At a shared
corner the incident Bars must yield the same Voice and the same coordinate change. The two
index tables of Quire let us express these conditions and record which row bits a choice uses.
At a corner X the square record already specifies a map C
X 
from corner to square coordinates
(Section 16). We need a second map h, from corner to preferred coordinates. We call the Port
(i, h) consisting of the Voice index and this second map a frame in the constraint graph. Since
both coordinate systems standardize the same signature, h belongs to its stabilizer. The table
frame numbers all such Ports globally by concatenating the stabilizers in Voice order. The
inverse index is the offset base of the Voice plus the position code of the group element in the
stabilizer of its type.
For each layer of each Choir a Roll numbers the postings
(x, L) with x ∈ R(L),
where x is a Ray index and L a Link index in the layer, with row R(L) as in Section 22. The
code counts the Links containing each Ray and uses prefix sums to give the Ray a consecutive
range span of posting numbers t. A second pass fills the Link numbers col in those ranges, once

24 Squares as paths and cycles of constraints 127
Joined
Split
F
X 
F
Y
Map m, posting t
F
X 
m 
F
Y
posting t
r 
posting t
1−r
Figure 15: A Bar from X to Y for a fixed Map m with source side r. Each arrow is a Chord. A joined
Link supplies both frames F
X 
, F
Y 
. In the split case, matching at m forces the postings t
r 
, t
1−r 
to use the
same Ray, each with a Link in its own layer.
per set row bit. For the Shape and Maps of an actual square chosen above, the Ray of each Map
has a posting with the designated Link in each layer of its Choir.
For a Shape, Poly.build constructs a path or cycle by subdividing each Bar with a split
Choir once. This gives k edges, one for each joined Bar and two for each split Bar. At each
corner the possible values are frames. At an inserted vertex the possible values are the Map
indices for its Bar. Equality at that vertex enforces the common choice of Map.
For each of the k edges the list edges contains choices called Chords. A Chord has an initial
value a, a terminal value b, and a Post (field post) giving its Bar, layer, Map index m and
posting number t. To construct it, fix a Map and a layer and enumerate the postings in the
span of the Map’s Ray. For each posting let the corresponding Link have Ports (i
j 
, h
j 
) on the
participating sides j. Its frame on such a side is
(i
j 
, h
j 
g
j 
),
since g
j 
takes corner coordinates to side coordinates and h
j 
takes side coordinates to preferred
coordinates. For a joined Choir we use the frame on side r as a and that on side 1 − r as b. For
a split Choir the layer on side r gives a Chord from its frame to m, and the other layer one from
m to its frame. On a split Bar the first Chord comes from the source side, whose layer number r
can vary with the Map. Figure 15 shows both cases.
An assignment chooses one Chord per edge with matching values at every shared vertex. We
retain the Post of each Chord, since Chords with equal endpoints can use different row bits.
Each corner uses a local numbering of frames, shared by all Chords incident there. The
Domain stores global numbers in key with inverse lookup. When the workspace is reused, the
procedure clears the inverse entries corresponding to the old keys and empties the Chord lists.
The size n at each corner is taken after all its frames have been entered. At an inserted vertex it
is the length of the Map list. A cycle has at most eight edges and a path at most six, so in either
case the eight entries available for vertex sizes suffice.
Lemma 24.1 (Designated assignment). For every actual square represented in the coverage,
the Shape and Maps obtained from its designated spine views and Choirs admit a choice of one
Chord per edge using the designated Links. The Chords agree at every common vertex, including
the closing vertex of a cycle.
Proof. 
Choose in each layer the posting of the Map’s Ray with the designated Link. The
construction includes these Chords. At an inserted vertex we used the same Map on both
sides. At a corner the two compositions give the same frame because the node has a single
designated Voice and preferred coordinate system, and both compositions start in the same
corner coordinates. If a degenerate square repeats a physical node or edge, we use its fixed
designation at every occurrence. The edgeless case has the empty assignment.

128 The chromatic number of the plane
24.3 Exact propagation along the path or cycle
We can test whether a single Chord extends to a whole assignment by propagation on a path.
For a cycle we cut at one vertex and keep track of its value. This is an instance of the use of
acyclic constraint graphs for propagation [5].
Lemma 24.2 (Trimming). For a Poly with any sublists of its Chords, trim returns true precisely
when there is an assignment. On success it retains exactly the Chords that occur in at least one
assignment.
Proof. 
An empty path succeeds immediately, and an edge with empty list precludes success.
Otherwise, for a cycle choose a vertex of smallest domain and cut there. Write the vertices of the
resulting path as 0, . . . , k, with 0 and k two copies of the cut vertex in the cycle case. Denote by
E
j 
the Chords from j to j + 1.
For a cycle give each possible cut value a distinct bit. For an ordinary path use one unrestricted
bit. Let F
0
(a) and B
k
(a) be the sets of bits available at the two ends for value a. On the cut
cycle each contains just the bit of a, and on an ordinary path every endpoint value receives the
unrestricted bit. Propagate in the two directions by
F
j+1
(b) = 
⋃
e∈E
j 
: b(e)=b
F
j 
(a(e)), B
j 
(a) = 
⋃
e∈E
j 
: a(e)=a
B
j+1
(b(e)).
By induction F
j 
(a) gives exactly the bits permitting a matching prefix ending at a, and B
j 
(a)
gives those permitting a matching suffix starting there. Hence a Chord e ∈ E
j 
extends precisely
if
F
j 
(a(e)) ∩ B
j+1
(b(e))̸ = ∅.
Indeed a common bit joins the prefix to the suffix through e, with the same cut value at both
ends when the path came from a cycle.
The code processes cut values in batches of 256, accumulating the intersection test by
disjunction in ok. On a path it uses all bits of a single batch interchangeably. The index function
at implements the cyclic shift to the cut and returns to it after k edges. The forward pass stores
the prefix masks and the reverse pass tests each Chord before moving the suffix mask back one
vertex. Thus the final filtering keeps exactly the stated Chords. When k > 0, a retained Chord
on the first edge is equivalent to the existence of an assignment.
In particular we may trim after any restriction preserving a designated assignment. The
exactness here concerns the finite path or cycle constraints. Only the forward implication from
an actual square to an assignment is needed for the geometry.
24.4 Returning votes to the Band
An assignment can certify more than the survival of a square. Each Chord in it records a Ray
allowed by a Link. A vote for that posting sets its flag yes in the corresponding Roll. The
operation Quire.apply deletes the row bits of unvoted postings, then calls tidy on each Choir.
To justify this operation we need a witness for every required row bit.
Lemma 24.3 (Voting). Suppose the Band invariant holds. For each geometric occurrence of a
square, choose any representative in the coverage and its designated assignment from Lemma 24.1.
For every active edge and every occurring Ray on it, the posting of this Ray with the designated
Link in each layer occurs in one of the chosen assignments. Thus retaining the chosen square
records and voting for all postings used by these assignments suffices to preserve the Band
invariant when the votes are applied.

25 A common sweep at the four corners of a square 129
Proof. Fix the edge and an angle giving the Ray. Form a square at one end of the edge using
the edge direction and this angle. In every representative allowed by the coverage, the edge
is still a Bar of the corresponding Shape, and the other axis there still points in the specified
direction after transforming coordinates back. Indeed, re-rooting and exchanging axes preserve
the outward edges at corresponding formal corners. The ends of the Bar differ only in its own axis
bit, so even traversing it from the opposite end leaves the other outgoing direction unchanged
(Lemma 16.3). Lemma 24.1 thus gives the required posting in every layer. Varying the edge and
angle accounts for every required row bit. Hence Roll.apply deletes none of them, and tidy
preserves the designations. Keeping the squares of the designated assignments ensures square
coverage as well.
Different geometric occurrences represented by the same square index can require different
assignments and votes. Finding a single successful assignment for that index could therefore miss
a required posting.
The argument allows intermediate row restrictions preserving the required bits, provided the
posting indices still refer to the same Links and Rays when votes are applied. The workers only
set atomic flags to true and join before the flags are read. Thus we can process the squares in
parallel. For each square we process all its Shapes, since different Shapes of one record may
supply different required votes. We retain the square on any success. One way to supply the
votes is to preserve every designated assignment during the tests and call Poly.vote on all
surviving Chords of each successful Shape. Sections 25 and 26 use this principle with additional
restrictions.
25 A common sweep at the four corners of a square
Fix a Band satisfying Definition 21.1. Consider one Bar of a square with a designated assignment
as in Lemma 24.1. The other axis of the square specifies a Ray x on the Bar, with a posting
(x, L) in each participating layer. As we sweep a common direction around the four corners, the
same edge displays a varying Ray y. We use the assignment to test which y’s can occur together
with x.
The key is that a report for a designated Chord must allow every Ray on its edge. A direct
vote leaves all Rays possible. We need not know which x occurs. Each mark at an endpoint must
have some witness x, so we can take the union over these alternatives and then intersect over the
marks. We prove that this restriction in scope.rs preserves the Band invariant.
As in the Sweep Lemma, our assertions about the operations in this section and Section 26
concern calls that complete successfully, including when we allow arbitrary selection predicates
or trial depths.
25.1 The signal of a square
We use the common sweep only on Shapes that are cycles of four Bars with all Choirs joined.
Equivalently, cycle holds and the edge count k of the Poly is four, since each split Choir would
add an edge. Fix an actual square represented by such a Shape, with a designated assignment.
Use the orientation of the square and the clock ending at its first axis at corner 0. Make the
phases of the two axes the singleton layers of the Sweep, counting a common phase just once.
Let D be the gap code from the first axis to the second at corner 0. Then Square.layers
gives n = 2 for even D and n = 4 for odd D. Write a Zone as (layer, slot) and write i = i
0 
+ 2i
1

130 The chromatic number of the plane
first axis
second axis
0 1
2 
3
θ
Phase in the square clock
−1 
−3/4 −1/2 
0
0 1 2 3
second axis 
θ 
first axis
Figure 16: On the Bar from 0 to 1, the two teal arrows show where to read the pipes of the fixed Ray x.
The rust arrows give the common direction θ. With the first axis at zero, the second axis is at 75
◦ 
(D = 3)
and θ at 30
◦
. In clock units 5/4 = 2 − 3/4 puts the second axis in slot 2, layer 1, and 1/2 = 1 − 1/2 puts
θ in slot 1, layer 2. The numbers above the interval index the layers. Layers 1 and 3 are singletons.
with i
0
, i
1 
∈ {0, 1} for a corner. Its outgoing axis Zones, in order, are
Z
i,0 
= (n − 1, 3i
0
), Z
i,1 
= 
(
1, (⌈D/2⌉ + 3i
1
) mod 6
)
.
Indeed, the second axis at the root is in slot ⌈D/2⌉ mod 6 by the clock convention of Section 17.1.
Its phase is either the end or the unique interior singleton. Reversing either axis adds three
slots and leaves the phase unchanged. This proves the formulas in Square.axis, including for
degenerate squares. Figure 16 shows the case of two distinct axis phases.
For two Zones, Zone.orders allows the comparison of their layers, or all three phase com-
parisons if both lie in the same open layer. In particular, for an axis Zone Z and any Zone z
the comparison is determined. Write δ(Z, z) for the resulting coded gap, computed by Zone.gap
using (16).
For each direction θ form a Shot consisting of its Zone z and a triple (p, m, y) for each Bar in
cyclic order 0, 1, 3, 2 of the source corners. Here p indexes the pipe at θ at the source in corner
coordinates, m indexes the assigned Map and y indexes the Ray at θ in the Bar’s Choir. In the
code, m.x on the chosen Map gives the fixed Ray index x, while shot.x[b] gives the varying
index y for Bar b in this order.
Lemma 25.1. For a Shape consisting of a cycle of four Bars with joined Choirs, the list returned
by Band.scope contains the Shot of every direction for every designated assignment of that Shape.
Proof. Use the iteration for the Zone z of the direction. Consider a Bar on axis j with source
i, and take its assigned Map. Let r be the source side and g, h the maps from corner to side
coordinates at source and destination, respectively. Both have the same sign since the maps from
corner to square and from side to spine preserve orientation (Figure 12). With the sign action
on gap codes of Section 21.1, the code computes
d = g · δ(Z
i,j 
, z), e = g · δ(Z
i,1−j 
, z).
For the Ray y at θ, the gap from the pivot on side r is precisely d. The Ray x of the Map uses
the other outgoing axis, whose direction is the same at the two ends of the Bar. Thus the gap
from x to y in spine orientation is e. The sign transports directed gaps. We must compare the
phases afresh in the spine clock, since even moving the clock cut can change their order. The
actual comparison k in that clock witnesses the test in Stage.carries. The Stage Relation
contains (x, y, k) and diff gives e.

25 A common sweep at the four corners of a square 131
Applying g
−1 
and h
−1 
to the respective pipes of y recovers the corner pipes. Consequently
the row for the source pipe contains the destination pipe together with the Map and Ray indices.
Each destination pipe agrees with the next source pipe, including at the last Bar. The four nested
loops of scope enumerate this closed chain. The argument also works for repeated physical
nodes in a degenerate square.
Choose one such list index at each direction. These indices form the signal for the Sweep. We
call the indices so chosen occurring. All listed Shots have Zones in range, whether or not they
occur.
25.2 Testing the assignments
A report specifies a joined Choir, a posting (x, L) in its sole layer and a mask indexed by that
Choir’s Rays. To construct the mask we test tuples of Chords, since even Chords with the same
endpoint frames can use different postings. Their common Shots must cover every Zone of the
sweep and every mark at every corner.
Lemma 25.2. Suppose a Poly built for a four-Bar cycle with joined Choirs in the current Band
and Quire retains a designated assignment. At any trial depth, Poly.test accepts the Shape and
issues, for each Chord of this assignment, a report for its posting containing every occurring Ray
on its edge.
Proof. For each Chord, rim marks the Shots with the same Map index and with Ray allowed in
the Link row. All occurring Shots are marked for each designated Chord. A Beam here is a tuple
of four matching Chord indices. To see that beams enumerates our tuple, write its successive
endpoint values as a, b, c, d, a. The last two Chords, from c through d to a, are stored in back at
a. While processing a the procedure groups these pairs by c and joins them to every first pair
from a through b to c. It retains the indices even for Chords with identical endpoints.
Consider the iteration for our tuple. The lookup ports uses the starting value of each Chord
in the Domain of its source corner to recover the four frames. The intersection of the four masks
in pick contains all occurring Shots. It passes both coverage tests. All 6n Zones occur, and after
applying each frame to the corresponding pipes we see every mark of that Voice. Extra Shots
cannot set bits outside the tested ranges. There are at most 24 Zones and at most 31 marks per
Voice, and the mark masks have the ban bit removed.
At depth zero we keep this list. At positive depth s we apply scan. We check that its inputs
satisfy the hypotheses of Lemma 23.1.
• 
The set bits just selected give distinct external Shot indices in old, including all occurrences,
with their Zones.
• The left and right keys of serial are the four left and four right letters, respectively, in Bar
order. Corner coordinates agree in orientation with the square. Hence a joint trajectory for
the four corners matches the keys componentwise, including at wraparound. Each six-bit
letter fits in the u8 used here.
• Each Track uses the source frame to obtain the Voice and to map the corner pipe into
preferred coordinates. Its sign is correct because the clock uses the square orientation. The
stabilizer acts by a permutation of the pipe list, so the Note pipe indices are in range.
• When a Relation is needed, zones uses the Zones of the current sublist. For each batch
of columns it tabulates the comparisons allowed by Zone.orders for each possible row

132 The chromatic number of the plane
layer, then assigns each row its entry. This supports the signal for any sublist retaining all
occurrences.
For s = 1 the procedure calls trim, and for s > 1 it calls turn with s − 1 rounds. In either case
the Sweep Lemma preserves all occurrences.
Thus the resulting list ix is nonempty, so the Shape passes. For each Bar, test sets the
Ray bit from every Shot in this list in the mask of the chosen Chord. These masks have the
respective Choirs’ Ray counts as their sizes. Further tuples can only add bits, and all nonempty
masks are reported.
25.3 Restricting the Link rows
Proposition 25.3. The operation Band.telescope preserves the Band invariant for any selec-
tion predicate want on Shapes and any nonnegative trial depth.
Proof. The procedure processes the square records in parallel, building and trimming a Poly for
every Shape. Lemma 24.2 preserves the designated assignments. For selected four-Bar cycles
with joined Choirs the procedure applies Lemma 25.2. In all other cases a successful trim gives
direct votes for the surviving Chords. The Boolean operation |= evaluates the test even when an
earlier Shape of the same square has passed. Thus we preserve square coverage and obtain a
direct vote or a report for every posting of every designated assignment. The workers join before
the votes and reports are used.
The procedure hear groups the reports by Choir and posting. It takes the union of the masks
in each group and gives the corresponding posting a vote. Only joined Choirs with reports
undergo the following further restriction. In such a Choir let M
x,L 
be the union for the pair of
Ray x and Link L, taking the full Ray set for a direct vote and the empty set if there is neither
a report nor a direct vote. This last convention covers pairs that have no posting. The code
groups the nonempty masks by Link in notes, using None for a direct vote.
Fix an actual edge E assigned to this Choir, let L be its designated Link and let A
E 
be its
set of occurring Rays. Then
x ∈ A
E 
=⇒ A
E 
⊆ M
x,L
. (24)
Indeed, for each occurrence of x we can use a square having that direction as its other axis on E.
Lemma 24.3 gives a designated assignment with precisely this posting. A direct vote gives the
inclusion immediately, and in the other case the report in Lemma 25.2 contains all of A
E 
. The
inclusion holds separately for every edge using the same Link.
For a mark on either side let X be the set of Rays whose pipe on that side displays the mark
after transformation by the Link Port. For this mark the procedure updates the Link row by
R(L) ←− R(L) ∩
( 
⋃
x∈X
M
x,L
)
.
If any such Ray has a direct vote, the code skips the intersection for this mark. By the Voice
invariant some direction exhibits the mark, so X ∩ A
E
̸
 
= ∅. Equation (24) shows that the
union contains A
E 
. This holds for every mark on both sides, so all required bits survive the
successive restrictions. The indices are unchanged until the votes are applied. We can now use
Quire.apply and the ensuing tidy by Lemma 24.3.

26 Visibility and distances between crowns 133
26 Visibility and distances between crowns
Suppose that two pairs of active directions at a crown X locate two further crowns Y and Z.
We can bound |Y − Z| by comparing the directions at X. We also have an independent test.
If Y and Z are less than two apart and their colors satisfy a condition we call facing, the two
intersections of their unit circles complete a square with all four edges active. The angles in this
square constrain the same distance |Y − Z|.
The operation flare in air.rs compares these two bounds. It collects records from squares,
discards records that fail the comparison, then tests the squares again using the surviving records.
We first prove the visibility assertion behind the second test and an arc estimate for the first.
26.1 Visibility and blocker arcs
Say that two crowns X, Y face if the colors missing at Y are contained in a pair of consecutive
colors in the sector order at X, and conversely. Missing colors are taken relative to all six colors.
The test faces uses standard coordinates at the two crowns, with its group element mapping
the second coordinates to the first.
Facing crowns are distinct, since each has at least one missing color. Every letter at X meets
M
Y 
. Indeed, by the Clean Arc Rule (Lemma 6.10) and the blocker classification of Section 12,
including Theorem 12.8, the letter is either a singleton outside M
X 
or a diagonal at X. Every
outside color belongs to M
Y 
, and a diagonal cannot be contained in a consecutive pair. It follows
by density of regular readings and closedness of the color sets that S(X) is covered by colors in
M
Y 
.
Lemma 26.1 (Visibility). If crowns X, Y face and |X − Y | < 2, both intersections of S(X) and
S(Y ) are joined to both centers by active edges.
Proof. At an intersection Z, take the left and right letters at X toward Z. Each color in either
letter that belongs to M
Y 
gives a contact at Y with Z. This contact is signed by Theorem 12.4.
Its sign confines this color near Z to one closed side of S(Y ) by Section 12.1. The two approaches
along S(X) lie on opposite sides of S(Y ) by transversality. By synchronization in Lemma 13.1,
each letter occurs at regular readings arbitrarily close to Z on its respective side. Hence the
contacts from the two letters have opposite signs. If the letters were equal, any color in their
common intersection with M
Y 
would have both signs. Such a color exists by the observation
above, so the letters differ.
If either is a blocker, XZ is active. If both are singletons, they are two colors missing at X
and hence consecutive at Y . By Seam Pinning (Corollary 12.5), an arc of S(Z) starting at Y lies
in both colors. A regular reading inside this arc must be exactly their pair, since all blockers are
pairs. This makes their union a blocker at Z, again giving activity of XZ by Definition 13.2.
The argument applies at each intersection and with the centers interchanged.
Two arcs in different blockers give an additional distance bound. We state it in a form that
separates the role of the arcs from that of the facing condition.
Lemma 26.2 (Oval). Let X be a crown of type D. Let A, B be nontrivial closed arcs on S(X),
each lying in both colors of a different blocker at X. Put
O = {X + p + q : X + p ∈ A, X + q ∈ B}.
If a crown Y ∈ O faces X, then |Y − Z| ≤ 1 for all Z ∈ O. More generally, the same conclusion
holds for any point Y such that S(Y ) is covered by colors in M
X 
and the open unit disk about Y
meets O.

134 The chromatic number of the plane
Proof. The two blockers at a crown of type D are the diagonals AC and BD in standard
coordinates. Together they partition M
X 
. First restrict X + p and X + q to the relative interiors
of the arcs. Then p and q cannot be parallel. Otherwise take a unit vector v perpendicular to
both. Since the points are interior to their arcs, we can choose X + p
′ 
∈ A and X + q
′ 
∈ B with
p
′ 
· v, q
′ 
· v > 0. For all sufficiently small t > 0 we have
|p
′ 
− tv|
2 
= 1 − 2t p
′ 
· v + t
2 
< 1 < 1 + t
2 
= |p − tv|
2
,
and likewise for q
′
, q. The Straddle Rule (Lemma 6.1) therefore excludes all four colors of M
X 
at
X + tv, whereas upper semicontinuity makes the nonempty palette there a subset of M
X 
for all
sufficiently small t.
Consequently the unit circle centered at X + p + q crosses the first arc transversely at X + p
and the second at X + q. Straddling excludes all colors of M
X 
at X + p + q. The sums from the
relative interiors thus form a connected set disjoint from S(Y ) whenever that circle is covered
by M
X 
. They are dense in O, so if the open disk meets O they all lie in the open disk. Taking
closures gives the bound. For a facing Y in the oval the two hypotheses hold by the coverage
observation and Y ∈ O.
Certifying a blocker arc. Consider the pipes at two angles at a crown of type D, with their
gap in preferred coordinates. Under the Band invariant, a nonzero return from arc gives a
blocker whose two colors contain the entire shorter closed arc between the corresponding points.
Indeed, interchange the endpoints if necessary as in the routine. A nonzero answer requires
gap code 1 or 2 and a first right letter equal to one of the two blocker masks 5, 10. The angular
interval thus has length at most one. Every interior pipe has gap code 1 from the first pipe and
gap code 1 to the last. Both entries must occur in the Voice’s Dyads table. The test excludes
every such pipe whose left letter is the blocker and whose right letter differs.
Choose any interior angle. Lemma 13.1 gives a finite chain from the first angle to this
chosen angle, with each right letter equal to the next left letter. If the preferred coordinates
reverse orientation, obtain the chain in the original orientation from the chosen angle to the
first, then reverse it and exchange left and right. At every step the next angle is interior to the
original interval. The exclusion just proved therefore propagates the blocker to both letters there,
all the way to the chosen angle. At regular interior angles these letters equal the reading by
synchronization. Density and closedness of the colors give the entire closed arc.
26.2 Recording the two ends of a square
Fix the simultaneous designations of the Band invariant. At a crown X, take an unordered pair
of angles with both pipes active, allowing the same angle twice. In the preferred coordinates of
X we record the two pipe indices and the gap code as a Bow. Of the two orders, bow chooses
one minimizing first the directed gap code and then the first pipe index. A remaining tie gives
the same record.
An Arm consists of the Voice index at X, its Bow, and in the following two cases data at a
far end Y .
Step. 
The angles coincide and the neighbor in their common direction is a crown Y . Use the
direction back to X twice at Y .
Face. The directions are nonparallel and the opposite corner Y of their square is a crown facing
X. Use the two directions of the square at Y . All four edges are active by Lemma 26.1,
since the sum of the two nonparallel unit vectors has length strictly between zero and two.

26 Visibility and distances between crowns 135
The far data are the Bow for the indicated pair at Y and a Port giving its Voice index and the
map from the preferred coordinates of X to those of Y . In all other cases the Arm has no far
end.
Call a record actual if it arises this way from some crown and pair of angles under our fixed
simultaneous designations. In particular the same unordered pair at the same crown always gives
the same Arm. With a far end, exchanging the two Bows and Voice indices and inverting the
map gives an actual Arm based at Y . This is rev, which fixes Arms with no far end. Conversely,
every pair of facing crowns at distance less than two gives a Face Arm in each direction. Indeed
the two circle intersections give the two directions at either crown by Lemma 26.1, and the four
points form the required rhombus. This holds even at distance one, when a Step may also be
available.
Lemma 26.3 (Arm coverage). Assume the Band invariant. Let ok be any test accepting every
actual Arm. On a Shape with a designated assignment as in Lemma 24.1, Poly.focus returns
true and retains every Chord of that assignment. At each reached crown corner with both pipes
active, it submits the corresponding Arm to ok. In particular, collect includes every actual
Arm.
Proof. The initial build and trim retain the assignment by Lemmas 24.1 and 24.2. Consider
each eligible corner u in turn. The position pos counts one edge per layer of each successive Bar.
Both incident edges at u are active, so this position has an outgoing Chord even on a path. Its
assigned initial value gives a frame, including a map F
u 
from corner to preferred coordinates.
Acting on the pipes and the gap by F
u 
gives the near Bow.
The routine spot locates the far corner v when present. For a Step it uses the neighbor across
the first axis. For a Face it uses the opposite corner, which by Visibility is reached and has both
pipes active. Write C
u
, C
v 
for the maps from corner to square coordinates. The test for facing
uses C
−1
u 
C
v
. With the assigned frame at v, the Port from near to far uses
F
v
C
−1
v 
C
u
F 
−1
u 
.
The far Bow uses F
v
. For a Step the two formal neighbors of u represent the same geometric
point. At the neighbor across the first axis we take the first-axis pipe twice, since only that
direction leads back to X along the chosen edge. The two outgoing axes there point in opposite
directions, since crossing the first axis reverses only that direction. Exchanging the axes selects
the other copy of the neighbor, but the displayed product still maps between the same two
preferred coordinate systems.
The list frames reads values from outgoing Chords, or from incoming Chords at a terminal
vertex of a path. This latter case can occur at the far end of a Step. Without a far corner the
test on the assigned frame at u passes, and trimming again preserves the assignment. With a
far corner the routine tries the near values separately. For the assigned near value, restriction
followed by trimming retains the assignment. The assigned far value is thus among those tested,
and the Arm computed from these values is actual. Filtering the far values and trimming again
therefore retains every assigned Chord in this trial.
Across all successful trials the routine takes the union keep of the surviving Posts, keyed by
Bar, layer, Map index and posting. It then restores the Chord lists from before the trials. Only
if a far value was rejected (dirty) does it restrict these lists to Posts in keep. The trial of the
assigned near value contributed every assigned Post, so all assigned Chords survive. This proves
the claim inductively over the corners.
Finally, collect calls focus on all Shapes of all retained squares with a test that records
its argument and always accepts. Every actual Arm comes from an actual square, and square

136 The chromatic number of the plane
coverage supplies a representative with its designated assignment. The use of preferred coordinates
and the canonical order of the Bow recovers the same Arm on that representative.
26.3 Comparing the far ends
Consider two actual Arms based at the same crown X, with angles x
0
, x
1 
and y
0
, y
1 
in their
respective Bow orders. We first explain why a finite table suffices for the angular comparisons
we need.
Four angles and their shifts. The six directed gap codes, one for each pair in this list,
determine the cyclic order and equalities among the four angles and all their integer shifts. Indeed
rotate x
0 
to zero and write each angle as i + t, with i ∈ {0, . . . , 5} and 0 ≤ t < 1. The codes
from zero give the integer parts. For a pair i + t, j + u, subtracting 2(j − i) from the gap code
modulo 12 gives 0, 1 or 11 according as u = t, u > t or u < t. This recovers the order of the
fractional parts for this cut at x
0
. Integer shifts only change the integer parts modulo six.
Replace each fractional part by its rank among the distinct fractional parts, starting with
rank zero, divided by four. This realizes all these comparisons on a grid of 24 angles modulo
one turn. The routine dirs4 enumerates the grid with x
0 
= 0, labels its points modulo 24,
and computes gap codes by dy. It keeps one example for each pair of Bow gap codes and each
2 × 2 matrix of cross gaps from x
i 
to y
j 
. These are precisely the six codes above. In particular
any representative preserves equality or inequality of the two ordered pairs of angles. The grid
represents order data only. We never evaluate a distance between far ends by substituting grid
angles for the original angles.
Caps. For a far end Y , its cap is the open arc
{U ∈ S(X) : |U − Y | < 1}.
Write e
t 
for the unit vector at angle t in units of 60
◦
. For a Face, the boundary angles of the cap
are the Bow angles. For a Step in direction t they are t − 1, t + 1. Figure 17 shows the common
geometry. In either case, if the boundary angles in positive order along the cap are s
0
, s
1 
and its
angular length is θ ∈ (0, 3), then
Y − X = e
s
0 
+ e
s
1 
, |Y − X| = 2 cos(πθ/6).
Indeed the two intersections of S(X) and S(Y ) are symmetric about the midpoint of XY . The
shorter open arc between them on S(X) lies inside the disk about Y . For a Face the Bow selects
exactly the positive traversal of this arc, since its gap code is in {1, . . . , 5} and the reverse code
is greater than 6. The routine cap uses the corresponding ordered endpoints on the grid, where
a unit shift takes four grid steps.
For a distance r ≥ 0 let its bit δ(r) be given by
r [0, 1) {1} (1, 2) [2, ∞)
δ(r) 1 2 4 8.
A mask is the bitwise union of the allowed bits. By the cap formula, δ(|Y − X|) is 1 for a Face
with Bow gap code 5, is 2 for code 4 or a Step, and is 4 for all other Faces.
Lemma 26.4 (Wind). Let two actual Arms based at X have far ends Y, Z. Given their near
Bows, the grid representative of their six gap codes and the Voice assigned to X, the mask
returned by wind contains δ(|Y − Z|).

26 Visibility and distances between crowns 137
X Y
X + e
s
0
X + e
s
1
Step
X Y
X + e
s
0
X + e
s
1
Face
Figure 17: The cap on S(X) is the heavy circular arc between the open dots. Solid straight segments
show the active edges required by the Arm. In a Step the repeated direction points to Y itself, and
the dashed quadrilateral serves only to construct the cap. In a Face the two directions point to the cap
endpoints.
Proof. We check each restriction of the mask. The positions of the cap endpoints relative to each
other and to the original angles are available from the order data, including the unit shifts for
Steps.
• If the two open caps overlap, a point in both has distance less than one from each far
end, excluding bit 8. The test less checks whether one start lies in the other’s interval,
including its start but excluding its end. This detects overlap of the two positive-length
open arcs, including when their starts coincide. Bit 8 is also excluded by the triangle
inequality if both distances from X are at most one and at least one is strictly smaller.
• For a Step the far end lies on S(X). Its position at an endpoint of the other cap, in its
interior, or outside its closure forces distance equal to, smaller than, or greater than one,
respectively.
• For two Steps the required distance is a chord length on S(X). If the two caps share a
boundary angle, the common vector cancels in the difference of their sums, leaving the
chord between the other two endpoints. In both tests the smaller of a gap code and its
reverse gives bit 1 for codes 0, 1, bit 2 for code 2, bit 8 for code 6, and bit 4 otherwise.
• For two Faces the routine tries both matchings of the first Bow’s angles to the second’s. If
the two arc masks have union 15, they certify arcs belonging to the two different blockers
of a crown of type D. Both Y and Z belong to the oval of these arcs, since each is obtained
by taking one endpoint from each arc. As Y faces X, Lemma 26.2 gives |Y − Z| ≤ 1,
leaving bits 1, 2.
Thus every restriction retains the true bit.
26.4 Narrowing and voting
We now have two ways to constrain |Y − Z|. The preceding test uses the geometry of Arms based
at X. If Y and Z face and their distance is less than two, their own Face Arm must occur in the
collection. Its Bow gives a second restriction on this distance. We compare the two restrictions

138 The chromatic number of the plane
repeatedly, keeping the remainder of the collection available even when only some Arms are
tested for deletion.
Lemma 26.5. Assume the Band invariant. In a successful call to narrow_air on the output of
collect, every actual Arm survives.
Proof. A pipe is marked if its Voice gives it at least one mark. The routine puts an Arm in the
core if both pipes of its Bow are marked or both pipes of the reverse Bow are marked. This
condition is invariant under reversal. The remainder stays fixed but contributes to the distance
table throughout. In each iteration an Arm in the core must have its reverse in the core and, for
each ordered pair of marks at its near Voice, a compatible core Arm witnessing that pair. The
witness may depend on the pair. The routine deletes all failures simultaneously.
Suppose inductively that all actual Arms are still present at the beginning of an iteration.
The table r is obtained by scatter on the remainder and the current core. Its key is a near
Voice index and a far Port. For every Arm with a far end and nonzero Bow gap it inserts the
distance bit given by the Face formula. Consequently every ordered pair of facing crowns less
than two apart contributes its true bit at the key determined by their preferred coordinates and
Voice indices. Even for distance one there is a Face Arm to do this.
Compatibility at a common crown. Take two actual Arms at X. If the records coincide,
compatible accepts immediately. Otherwise their unordered angle pairs are different, since the
record is intrinsic to the pair at X. The grid example for their actual gap data thus survives
the rejection of equal ordered angle pairs. All four cross gaps pass the Dyads test by the Band
invariant.
If a far end is absent or the far ends do not face, the distance mask is unrestricted and these
tests suffice. When both ends Y, Z exist, let g, h map the preferred coordinates of X to those
of Y, Z, respectively. The new Port y for Z relative to Y uses hg
−1 
from Y to Z. Since faces
takes a map from its second argument to its first, it tests Z first and Y second.
When they face, the allowed mask is the bitwise union of 8 and the entry of r keyed by the
Voice of Y and the new Port, taking a missing entry as zero. This mask contains δ(|Y − Z|).
Indeed, bit 8 covers distances at least two, including equality, and at any smaller distance the
Face from Y to Z supplies the bit in r. By Lemma 26.4, wind contains the same bit. Thus the
two masks intersect and the Arms are compatible.
Witnesses for the marks. An actual core Arm at X has its reverse in the core. Its Voice is
live since actual pipes occur there. For this Voice the routine forms a list in w for each ordered
pair of marks, then merges duplicate lists. Each list contains a compatible Arm. Indeed, choose
angles at X witnessing those two marks, using the same angle twice for a repeated mark. Distinct
marks may also share an angle. The Band invariant supplies the witnesses, and the assertion in
narrow_air checks that marked pipes at live crown Voices are active. These angles therefore
give an actual core Arm. The construction tries both orders of its Bow and accepts gap zero for
a repeated mark, so the Arm enters the required list. Compatibility follows from the preceding
paragraph.
Thus the simultaneous restriction of the core by reversal and all the lists preserves every
actual core Arm. Induction proves the assertion when the core stops shrinking and the two parts
are reunited.
Proposition 26.6. The operation flare preserves the Band invariant.

27 The Band Theorem and exclusion of fivefold points 139
Proof. By Lemmas 26.3 and 26.5, membership in the narrowed collection accepts every actual
Arm. Use this test in focus on every Shape of each retained square. Lemma 26.3 ensures success
for every designated assignment and retains its Chords. Keeping a square whenever any of its
Shapes succeeds therefore preserves square coverage. Voting for every surviving Chord on each
successful Shape supplies all required postings. After the parallel computations join, Lemma 24.3
gives the result.
27 The Band Theorem and exclusion of fivefold points
The computation in schedule.rs can concentrate a costly test on a small family of edges or
squares because each reduction preserves the Band invariant. The schedule also splits Choirs
according to whether an edge displays at least one Ray in a selected set. For these Choirs we
will retain this extra existence condition throughout the remaining commands.
Theorem 27.1 (Band Theorem). After open() reads the Book, the Band returned by solve()
satisfies the Band invariant of Definition 21.1. For every admissible choice of the geometric
data, including the free icon choices at all crowns and the corresponding preferred coordinates of
Section 18, the simultaneous designations exist in this same computed Band.
The Free Hit Lemma (Lemma 28.12) will use the quantifier over free choices. Exchanging one
free choice can change the designations, but the conclusions checked on this Band will still apply.
Proof. Fix any such choices. The function start obtains a valid Source from tables by
Proposition 16.2. For each of the two crown types it constructs the Pages of Proposition 18.1 and
applies develop. By Proposition 20.5 this gives Sheet coverage, and the two calls to cascade
and the last reflect preserve coverage and Source validity. Lemmas 21.3 and 21.4 now apply to
Band::new followed by receive, play and receive.
Commands. The following table groups the commands by operation. The order of execution
is given in solve.
Command Operation
a, i ac on all Choirs, or all except those on spines 27 and 29
k, K tie with limit zero
j tie with maximum limit on selected spines and zero elsewhere
d, D, t trial on selected spines for 2 or 4 rounds, or on all for 3 rounds
q telescope with no Shape selected, still trimming and voting
0–9 telescope on bright squares at the indicated depth
O, A, B telescope on a selection of other squares at depths 0, 1, 4 respectively
G flare
f fork Choir 27, apply tie with maximum limit on the new copy and zero elsewhere, then
receive
U, u pickfork (ending with must), or must alone
After each command except K, j, f, U and u, the program calls must, play and receive in that
order.
Preservation for tie and ac follows from Lemmas 22.1 and 22.2, and for trial, telescope
and flare from Propositions 23.2, 25.3 and 26.6. Lemma 21.4 covers play, receive and the
ordinary fork by first layer in f. The single j uses Choir indices as spine indices before any fork.
After f, several Choirs may share a spine. The edge trials select by spine index and test every

140 The chromatic number of the plane
selected copy with a nonempty Stage list, hence every assigned copy on that spine. The routine
shapes considers all matching Choirs.
Splitting on a set of Rays. The persistent map want in solve is separate from the Shape
selection predicate of the same name in telescope. The map is initially empty, so must has no
effect until the single command U, which calls pickfork. At entry the function forms a mask
for each current Choir by marking the Ray indices of Maps in Shapes of selected squares. The
proof works for any such masks. For each split Choir with a nonempty mask, let M be the set of
selected Ray values. The program makes a copy of this Choir before restricting either instance.
For each active edge e assigned to the Choir, write Y
e 
for the set of Rays over all angles in its
fixed view. Transfer the designation of the entire edge e, with all its occurring Rays, to the copy
exactly when
Y
e 
∩ M̸ = ∅.
Thus in the original we may delete the selected Rays from every Link row in both layers and
apply tidy. In the copy we may apply tie with the largest limit by Lemma 22.1. The copy is
appended at a fresh index j, and the program stores want[j] = M . Only Choirs present at entry
are considered for this split.
Retaining the information from the split. For each index j in want we now have the extra
invariant
Y
e 
∩ want[j]̸ = ∅ for every edge e assigned to Choir j.
Every designated Link for such an edge therefore has a row meeting that set. The operation
must discards first-layer Links failing the test and applies tidy, preserving the invariant. The
stored values include the gap code and both pipe indices, so they can be recognized by equality
even after the Ray list has been shortened and reindexed. There are no further forks or changes
to want. The spine views remain fixed, and all remaining reductions preserve the designated
rows on every occurring Ray. Hence the same argument applies at every later call to must. This
completes the induction over the commands.
Corollary 27.2. No point of the regular cover has multiplicity five. Every crown is of type D.
Proof. A point of multiplicity five would be a node of type P by Section 12. By Theorem 27.1
its designated Voice would be live, since its domain would contain the pipe at every angle. The
final assertion in solve checks that there is no live Voice of type P. This assertion passed in the
computation of Section A.
In the order D, P, T, S the final counts of live Voices were (15, 0, 68, 113), with 16 026 square
records. These counts describe table entries. They give no bound by themselves on the number
of crowns, since many crowns can share a Voice. In Section 28 we use the surviving pipe pairs
and the corresponding Choirs to constrain the geometry of these crowns.

141
Part IV
Chains and bodies of constant width
The crowns now give rise to chains. Each step along a chain joins two crowns at unit distance.
There is also a way to take two steps at once. A short arc of the unit circle about the middle
crown joins the two outer crowns. We will see how to select these arcs using the two diagonals of
the sector cycle at each crown. A crown with two such arcs gives two distinct knots in the chains.
The distinction between one step and two becomes important when we trace the arcs. Each
unit step has a sign. The last computation of the proof, in Section 29, helps show that the signs
are constant except possibly on cycles of length six. With constant signs, one color occurs along
every arc of the chain. We will prove that the chain is then an odd cycle and that following
the arcs two steps at a time traces the boundary of a convex body of constant width one. On
a six-cycle with both signs, the same procedure gives two curvilinear triangles. These are the
shapes along which we will cut and reglue the plane.
28 Narrow arcs and chains of knots
By Corollary 27.2, every crown now has type D. Its two diagonals are both blockers. Which
one gives the short arcs of the chains? We first distinguish the diagonals using the preferred
coordinates of the Band Theorem (Theorem 27.1). At the end of the section we will show how
to recognize them from the cover alone.
Keep the cover, samples and preferred coordinates fixed. From now on the signature of a
crown x is the ordered partition of the six colors into pairs
σ
x 
= (P
x
, R
x
, J
x
) = (BD, AC, EF ) in preferred coordinates with sector order ABCD.
We call P
x 
the narrow diagonal, R
x 
the wide diagonal and J
x 
the outside pair. Thus M
x 
= P
x 
∪R
x
.
Compared with the node signature of Section 13, this forgets the orientation of the sector cycle
and orders its two diagonals. We will refer to the earlier beam graph by name, reserving R
x 
for
the wide diagonal.
28.1 Unit distances between crowns
Call a pair of points at unit distance a tie. At a crown x, a direction is a tip if exactly one of the
left and right letters there is P
x
. Both colors of P
x 
then occur at the other endpoint, since every
letter is contained in its palette. As P
x 
is a blocker, the tie is active by Definition 13.2. We first
handle quiet ties, allowing the second point to be arbitrary.
Lemma 28.1 (Quiet Lemma). Suppose x is a crown, y ∈ S(x) and the tie is quiet. If a diagonal
d of x is contained in M
y
, then y is not a crown. If in addition d is live at y but is not an
interface edge there, then J
x 
is a blocker at y.
Proof. 
Use the two stars of mesh(1) from Section 15, centered at x and y with direction 0 from
x to y. We can label the sectors at x in cyclic order ABCD with d = BD, since this test does
not prescribe a narrow diagonal. In unit.py, quiet_test imposes this order, multiplicity at
most four at y, presence of BD there and inactivity of the tie. In the masks of the test BD = 10
and EF = 48. The conjunction of the last three clauses says that either y is a crown or the
following three conditions hold at y.
BD /∈ E
y
, BD is not a blocker, EF is not a blocker.

142 The chromatic number of the plane
For a pair present at a point, being live is equivalent to not being a blocker. Thus any failure of
the lemma gives a model, excluded by contradict.
Recall that an edge of the sector cycle at x consists of one color of P
x 
and one of R
x
. We say
that a pair is an edge at x in this sense.
Lemma 28.2 (Tie table). For a tie between crowns x, y, the quiet case has exactly two shared
colors. They form an edge at both crowns and have the same contact sign. The active cases are
as follows.
(i) Narrow (N). The direction to the other crown is a tip at both ends. Each narrow pair is an
edge at the other crown.
(ii) Crystal. After possibly exchanging x, y, we have
σ
y 
= (J
x
, P
x
, R
x
).
We call x the shaft. Neither direction is a tip.
(iii) Wide (W).
 Each wide pair is an edge at the other crown. Exactly three colors are shared.
Neither direction is a tip.
Whenever a diagonal of either crown is shared, one of its colors has near contact and the other
far contact.
Moreover, an active tie from a crown x to any point sharing P
x 
ends at a crown. No tip at x
is separated by one angular unit from a direction of an active tie to a crown.
Proof. Quiet ties. The two palettes share at least two colors. On a quiet tie they share no
diagonal by Lemma 28.1, hence only an edge at both ends. Opposite signs would pin a seam to
the unit circle about the other end by Corollary 12.5. An arc in the two colors there would make
them a blocker at that end by Lemma 6.10 and Theorem 12.8, contrary to their being an edge.
Active ties viewed from one crown. For these we use the checks in knots.rs, applied by
bandtest.rs to the Band returned by solve. The masks NAR, WIDE, OUT are respectively 10, 5, 48.
By the Band invariant of Definition 21.1, the designated Voice at x is live, since its domain
contains the pipe at every angle. Its Dyads contain the gap bit for every ordered pair of these
occurrences in the same preferred coordinates. The first loop over Voices checks that an active
pipe to any type other than D lacks a color of P
x
. In particular every tip leads to a crown. Recall
that a quiet pipe has neighbor tag 4 regardless of the actual neighbor type. For a tip pipe p the
loop also excludes all active pipes to D at gap codes 2, 10 from p, which are precisely the two
separations by one angular unit.
Comparing the two ends. For a given active tie of crowns, the designated Choir has both
sides of type D and contains Rays, so the second loop includes it. On a copy of the Choir, the
joining operation tie of Lemma 22.1 with limit I::MAX allows us to use a single designated Link
k for both sides. Its row still contains every occurring Ray. Let S
i 
be the side-to-spine map
sp[i].g and K
i 
the side-to-preferred map k.p[i].g. With x on side r and y on side s = 1 − r,
the code forms
h
i 
= K
i
S
−1
i 
, g = h
r
h
−1
s 
.
Thus g sends the preferred coordinates at y to those at x, and the masks n = g(NAR), w = g(WIDE)
give P
y
, R
y 
in the coordinates at x. The pivot pipe a at x is read in these same coordinates. For
later use, every Ray in the designated row gives two pipes by applying the respective K
i 
to its

28 Narrow arcs and chains of knots 143
side pipes. For an actual Ray the two pipes refer to the same physical direction, even if one of
the changes of coordinates reverses angular order.
The code runs the checks for both choices of r. It checks equality of the two tip predicates
and exactly one near color in each shared diagonal. In the tip branch n meets each of P
x
, R
x
once, giving the N rule in both directions. The next two branches recognize the two orders of a
crystal. In the remaining branch w meets P
x
, R
x 
once each, and n meets J
x
, R
x 
once each. This
gives three shared colors. Thus R
y 
is an edge at x, and the check with the sides reversed shows
that R
x 
is an edge at y.
At an N tie the shared colors contain the union of the two narrow pairs, so there are three
or four shared colors. In the four-color case we call it a portal. The sign of an N tie is + for
near and − for far on the unique color in P
x 
∩ P
y
. For a W tie use R
x 
∩ R
y 
instead. These signs
agree when read from either end by Section 12. With exactly three shared colors, the sign is + if
and only if just one shared color is near. Indeed the other two colors both have the opposite sign
to the distinguished color, by the shared-diagonal assertion of Lemma 28.2.
28.2 The arcs and their endpoints
We locate the tips by looking for equality in the half-plane constraints of the Sector Theorem
(Theorem 12.4). For a fixed choice of which color of P
x 
is near and which is far, consider the
directions n in which the corresponding sectors satisfy
u · n ≥ 0 on the near sector, u · n ≤ 0 on the far sector.
Each condition gives a closed interval shorter than a semicircle, since the sector has positive
width less than a semicircle. Their intersection is an interval, and reversing the signs gives its
antipodal interval. Both intervals have positive length. Indeed P
x 
occurs on an open arc of
regular readings, with opposite signs on its two colors by Lemma 13.3. Every occurrence of P
x 
as
a letter lies in the union of the two intervals, by taking limits. These intervals are disjoint, and
throughout either one the signs, when both colors occur with opposite signs, are determined.
We write ℓ
x 
without an angle argument for an angular length, measured in units of 60
◦
. The
left sample in Section 13 was denoted by ℓ
x
(θ).
Lemma 28.3 (Narrow arcs). One or both of these intervals carry P
x 
readings. On each such
interval both letters are P
x 
in its interior, and at either endpoint exactly the letter directed into
the interval is P
x
. There are no other P
x 
letters. The corresponding closed arcs on S(x) are
precisely the closure of the regular readings of P
x
. Each has angular length ℓ
x 
satisfying
0 < ℓ
x 
< 1.
Their endpoints are exactly the tips and are crowns. No interior point of such an arc is a crown.
Proof. Every tip gives an N tie xy by Lemma 28.2. The pair P
y 
consists of a narrow color and a
wide color at x, with opposite contact signs. By seam pinning their common sector boundary is
perpendicular to y − x. The sector of this narrow color therefore attains equality in its half-plane
constraint. Rotating the radius slightly to one side makes the constraint fail at this boundary
direction. Hence the tip is an endpoint of the interval containing it.
Throughout the interior of either interval the indicator of a P
x 
letter cannot switch. Inter-
polation by Lemma 13.1, subdividing into steps of at most one angular unit if necessary, thus
makes the indicator constant there, including the letters into the interval at the two ends. By

144 The chromatic number of the plane
synchronization, each outward letter at an endpoint comes from regular readings outside both
intervals, where P
x 
is impossible. This proves the claim about letters and tips. Regular readings
are dense, and at a regular direction both letters equal the reading. This gives the closure
assertion and puts each entire arc in both narrow colors. By Lemma 13.3 these colors have
opposite contact signs from x at every point of the arc, including the endpoints.
A connected set in one color has diameter at most one by Lemma 6.1. On a unit circle an arc
shorter than a semicircle therefore has angular length at most one in our units. Equality would
give two tips separated by one unit, contrary to Lemma 28.2. Finally, at an interior point of the
arc, each of its colors has opposite through tangents. At a crown every through hull has width
strictly less than a semicircle.
We call these intervals, or their arcs on S(x), the narrow arcs at x. A crown with both arcs
is double, and one with just one arc is single. A knot consists of a crown and one of its narrow
arcs. Thus a double crown supports two knots with the same position and signature.
To find the neighbors of a knot at x, use its chosen arc. At each of its two tips we follow
the N tie to the knot there whose arc in turn has x as a tip. This knot is unique, since the two
possible arcs are disjoint. The two neighbors are distinct and the relation is symmetric. Thus
the graph of knots has degree two everywhere. We call its components chains. Each is a finite
cycle or a bi-infinite path.
Lemma 28.4 (Chain rules). Orient the plane and use the positive sense to distinguish the start
and end of each arc. Suppose x has sector order ABCD and consider its narrow arc for BD
with B near. For a neighbor y via this arc the possibilities for P
y 
are
+ −
start at x BC DA
end at x 
BA DC
A positive tie is a start at one end and an end at the other. A negative tie is either two starts or
two ends. At a double crown all four ties at the tips are positive, and the neighbors’ narrow pairs
are the four different sector edges.
Proof. Let y be the start of the arc centered at x, write n = y − x and let n
⊥ 
be its positive
quarter-turn. For sign + the pair P
y 
consists of B and a far adjacent color. Their common sector
boundary is perpendicular to n. It must be n
⊥
, since rotating n slightly forward into the arc
keeps the whole sector of B in the near half-plane and would put −n
⊥ 
strictly outside it. The
sector following B is C, so P
y 
= BC.
The arc centered at y extends from x along this same boundary direction. Indeed it supplies
a through tangent of both colors, and their through hulls contain the boundary direction and
have width less than a semicircle, excluding the opposite tangent. Since the radius at x from y is
−n, the arc centered at y ends at x. For sign − the shared narrow color is D, whose sector must
stay on the far side. Now the boundary is −n
⊥
, the adjacent color is A, and the arc centered at
y starts at x. Figure 18 shows the two orientations. Reflecting and exchanging A, C restores the
sector order ABCD and gives the two end rules.
At a double crown a negative tie would give a far narrow color and a near adjacent color.
That narrow color is near in the antipodal direction, contradicting seam pinning for these
consecutive colors. Thus all signs are positive. Apply the positive column also to the opposite
arc, interchanging B, D and A, C, to get the four different pairs.

28 Narrow arcs and chains of knots 145
1
P
y 
= BC
P
x 
= BD
x 
y
sign +
1
P
y 
= DA
P
x 
= BD
x 
y
sign −
Figure 18: The two start rules with B near. The teal arc centered at x starts at y in both panels. The
rust arc centered at y ends at x on the left and starts there on the right. Arrows show increasing angle.
The arc lengths are schematic.
28.3 Legal triples and crossing circles
We next ask when a crossing of two unit circles must lie on a narrow arc. First we give a condition
on the colors at a point of S(x) that puts it on such an arc. We then apply this condition at the
crossing of two circles whose centers carry complementary triples of colors.
A legal pair at x is a live pair there or, at a crown, the additional pair P
x
. A legal triple is a
three-element subset of M
x 
all of whose pairs are legal. At a crown it consists of P
x 
and one
wide color, since the only forbidden pair is R
x
. Elsewhere it is exactly a live triple, since all
blockers are pairs.
Lemma 28.5 (Arc rule). Let x be a crown. If y ∈ S(x) and P
x 
is legal at y, then y lies on a
narrow arc centered at x.
Proof. For a crown y, Lemma 28.2 leaves only an N tie. Indeed the only other possibility sharing
P
x 
is a crystal with shaft x, and then P
x 
= R
y 
is not legal at y.
Suppose now that y is not a crown. The blocker R
x 
gives opposite beams at x using only P
x
,
with both colors used since x is hard. If P
x 
is an interface edge at y, the Probe Lemma 7.3 gives
nontrivial arcs on S(x) in both colors arbitrarily close to y. Every regular reading on these arcs
is P
x 
by the Clean Arc Rule and the absence of triple blockers. Apply Lemma 28.3.
It remains to consider P
x 
live at y but not an interface edge there. Lemma 28.2 forces the tie
to be quiet, so Lemma 28.1 makes J
x 
a blocker at y. Thus M
y 
= P
x 
∪ J
x
. On a sufficiently small
arc of S(x) through y, regular readings can only be singletons in J
x
. Indeed R
x 
is absent, and a
regular reading of P
x 
would give an arc in the common locus, which is dust near y.
By Lemma 12.6, we can shrink this arc so that it contains no crown. At any switch between
the two singletons both colors of J
x 
occur. By Lemma 11.2 the pair is still a blocker there if
the arc is sufficiently short. The switch makes the tie active. A blocker requires multiplicity at
least four, so the entire palette M
y 
occurs at the switch, in particular P
x
. Lemma 28.2 would
then make the switch point a crown. Thus no switch occurs, and interpolation gives one color
on a whole arc through y. Its contacts at y must be normal to this arc by straddling. Yet this
color belongs to the blocker J
x 
at y, so has contacts in nonparallel directions. This contradiction
finishes the proof.
Lemma 28.6 (Pinwheel Lemma). Suppose x, y carry complementary legal triples X, Y and
0 < |x − y| < 2. For either z ∈ S(x) ∩ S(y) at least one of the following holds.

146 The chromatic number of the plane
(i) The point z lies on a narrow arc centered at x or y.
(ii) The point z is a crown and, after possibly exchanging (x, X) and (y, Y ), the point x lies in
the interior of a narrow arc centered at z with P
z 
⊂ X.
If both x and y are crowns, (i) always holds.
Proof. Assume (i) fails. We will show that X and Y each contribute a blocker at z, making z a
crown. The Arc Rule will then apply with z as center.
A small arc of S(y) through z is covered by colors of X. Indeed, if Y is live, this holds on all
of S(y) by definition. If y is a crown, the only regular reading contained in Y could be P
y
, and
the arc can be chosen disjoint from the closed narrow arcs at y. The claim follows by density of
regular readings and closedness.
At least two colors of X occur at z. Otherwise a single color of X would cover this crossing
arc near z. As it also occurs at x and S(x) crosses the arc transversely, this violates straddling.
Likewise at least two colors of Y occur at z. Since multiplicity is at most four, the sets
U = M
z 
∩ X, V = M
z 
∩ Y
are both pairs. We show that U is a blocker at z.
Suppose first that U is an interface edge at x. Take a short closed subarc I of S(y) with
z in its interior. We can assume that U covers I, since the third color of X is absent near z.
The distances from x to the ends of I lie strictly on opposite sides of one. Choose a nontrivial
continuum K in both colors of U close enough to x that the same holds uniformly on K. The
two relatively open subsets of I given by
min
p∈K 
|p − q| < 1, max
p∈K 
|p − q| > 1 (q ∈ I)
are disjoint by straddling, since each q carries at least one color present throughout K. Each set
contains an endpoint. They cannot cover I. At a point z
′ 
left over, the entire continuum K lies
on S(z
′
). It contains a nontrivial arc, so the Clean Arc Rule and the absence of triple blockers
make U a blocker at z
′
.
We may take I arbitrarily short. If we do not obtain z
′ 
= z directly, take distinct z
′ 
tending
to z. The blocker forces multiplicity four at z
′
, and for z
′ 
close enough we have M
z
′ 
= M
z 
. Local
finiteness of crowns gives just one blocker at each such z
′
. By Theorem 11.1 at least one blocker
exists at z, and by Lemma 11.2 it persists at these z
′
. It must be U .
Suppose next that U is not an interface edge at x. There are three possibilities for x.
• 
At a crown the only such pair in X is P
x
. By Lemma 28.5 and failure of (i), this pair is
not legal at z. In particular it is not live, so is a blocker there.
• 
At multiplicity three, the remaining color of X would be the cut vertex in the connected
interface graph with missing edge U . By the Articulation Lemma (Lemma 6.13), this
remaining color has two antipodal contacts, and each leaf color covers an arc through x
centered at one of these contacts. Any contact of that leaf must lie on the normal line
there, hence at one of the same two points. The contact at z would give the remaining
color there as well, a contradiction.
• At a point of type S, both colors in its blocker have degree at least two in the interface
graph by Corollary 6.14, and cannot be adjacent to each other. Thus all four pairs mixing

28 Narrow arcs and chains of knots 147
a blocker color with a color outside the blocker are edges. Since X is live, U must be the
pair K
x 
complementary to the blocker in M
x
, in the terminology of Section 15.
This pair has opposite beams at x from the blocker there. If U were an interface edge at z,
the Probe Lemma would again give arcs in both colors on S(x), making U a blocker at x.
It is therefore a nonedge at z. If z is of type S, its pair K
z 
cannot be U by Lemma 15.1.
At either type S or type D all remaining possibilities for this nonedge are blockers.
We have proved that U is a blocker at z. The same proof applies to V , so z is a crown. Say
P
z 
= U . As U is legal at x, Lemma 28.5 puts x on a narrow arc centered at z. An endpoint
would give an N tie, hence a narrow arc centered at x containing z, contrary to our assumption.
Thus (ii) holds. By Lemma 28.3 its interior point x cannot be a crown.
Corollary 28.7. Two points carrying complementary live triples are at distance at least two.
Proof. 
They are distinct by the multiplicity bound, and neither is a crown. At distance less than
two the Queen Lemma 15.2 would make all four ties to the circle intersections active. Yet at
either crossing z, Lemma 28.6 puts one of the two points in the interior of a narrow arc centered
at z. Both letters there from z equal P
z 
, and the point at the other end is not a crown. Neither
end can make this tie active.
Call crowns x, y crossed if all six off-diagonal entries in the matrix of intersections of the
three parts of σ
x 
with the three parts of σ
y 
in signature order are nonempty.
Lemma 28.8 (Crossed Lemma). Crossed crowns are at distance at least two.
Proof. Each row and column has total cardinality two, so each off-diagonal entry is a singleton
and each diagonal entry is empty. In particular each outside pair is an edge at the other crown.
Thus the two crowns face, and at distance less than two there would be a Face Arm in collect
by Lemma 26.3. Its Bow gap is nonzero, and its far Port map carries each of the three pairs into
a pair meeting both differently indexed pairs at the other end. The final assertion in knots.rs
excludes precisely this simultaneous condition.
Remark 28.9 (Geometric proof of the Crossed Lemma). The chain rules also give a proof
independent of this last assertion. Label the signatures
σ
x 
= (AB, CD, EF ), σ
y 
= (CE, AF, BD).
If the distance were below two, consider either crossing z. Both ties to it are active by Lemma 26.1.
Apply Lemma 28.6 to ABD at x and CEF at y. The crossing is on a narrow arc at one center,
say x. Indeed the permutation (A C)(B E)(D F ) exchanges the two signatures and the chosen
triples, so we may interchange the centers. The crossing cannot be interior to this arc, since A
also occurs at y and S(y) crosses this arc transversely. Thus xz is N.
Now P
z 
is an edge at x and AB ⊂ M
z 
. A crystal tie yz with shaft z would force P
z 
= AF ,
and one with shaft y would give M
z 
= BD ∪ CE. Both are impossible. For a W tie, R
z 
⊂ M
y
would force B ∈ P
z 
since B /∈ M
y
. Also R
y 
= AF would be an edge at z, so P
z 
would meet AF .
Since P
z 
⊂ M
x
, this would give P
z 
= AB, again impossible. Thus for either crossing both ties
are N, whichever center we used first. In the original labeling the only edge common to the two
sector cycles is AC. Consequently both distinct crossings are N neighbors of x with the same
narrow pair AC. This contradicts Lemma 28.4, since the start and end lists there are disjoint
and at a double all four pairs are distinct.

148 The chromatic number of the plane
28.4 Restrictions on neighbors of a tie
The next two results compare N neighbors of crowns joined by another kind of active tie. They
convert the remaining gap and Ray tests in knots.rs into strict distance inequalities.
Lemma 28.10 (Crystal lever). Let xy be a crystal tie with shaft x. Then x has no portal tie and
is not double. The direction x − y belongs to the angular narrow arc at x. For every N neighbor
u of x and every N neighbor v of y,
|u − y| > 1, |u − v| > 1.
Proof. 
In the shaft branch of knots.rs, let p be the pivot pipe at x. For every pipe q leading
to a D with the full palette of x, the checked mask gaps(p,q) is zero. No actual such pair of
occurrences is possible, so x has no portal.
The point y is neither an interior point nor an endpoint of a narrow arc centered at x, by
Lemmas 28.3 and 28.2. But P
x 
is shared with opposite contact signs, so y − x belongs to one
of the two allowable sector intervals. This interval carries no narrow readings. Hence only its
antipode carries them, and x − y belongs to the unique angular narrow arc at x.
The unit vectors x − y and u − x both lie in this interval of length less than one. Their sum
is u − y, so |u − y| > 1. The closed set of unit directions e with |y + e − u| ≤ 1 is the shorter arc
between these two vectors, reduced to one point if they coincide. Indeed the sum bisects the
angle and has length twice the cosine of its half-angle. The entire set lies in the angular narrow
arc at x. On the other hand, the Ray in direction v − y displays a tip at y. The shaft branch
checks throughout the designated row that in such a direction neither letter at x is P
x
. Thus
v − y is outside even the closed narrow arc, giving |u − v| > 1.
Lemma 28.11 (Wide lever). For a W tie xy, neither crown is double. The two N neighbors of
x are either both at distance less than one from y or both at distance greater than one. If the N
ties at x have the same sign and the two neighbors’ palettes together contain J
x
, both distances
are greater than one and the W sign is opposite to the common N sign.
Proof. At a double crown every sector edge has already had its seam pinned to a unit circle by
the corresponding neighbor’s narrow pair, by Lemma 28.4. A W tie would pin one such seam to
a different circle by the opposite signs on the neighbor’s wide pair. Two distinct circles cannot
share an arc. This excludes doubles at both ends.
One color of P
x 
occurs at y. Therefore the distances to y along the narrow arc centered at x
cannot straddle one. Neither endpoint can be at unit distance from y, by the gap exclusion in
Lemma 28.2.
For the last assertion take the pivot p of the W tie and let q, l denote the pipes at the start
and end of the narrow arc in preferred coordinates. Each N neighbor supplies at most one
outside color, so in the stated case each supplies exactly one and they are different. All three ties
therefore share exactly three colors with x. The two gap masks from p to q, l are nonzero, the
gap from q to l has code 1, and the union of the palettes of x and its two N neighbors has mask
63. The two tip pipes agree on whether the near set is a singleton. These are the hypotheses of
the W check in knots.rs. It gives the opposite singleton test at p, hence the opposite sign, and
excludes gap codes 1, 11 from p to q. The directions are distinct, and codes 2, 10 were already
excluded. Thus the shorter angular separation exceeds one, so the distance from the start tip to
y is greater than one. The same holds at the other tip.

28 Narrow arcs and chains of knots 149
28.5 Detecting the two diagonals from the cover
We finish by finding a witness for each outside color at a crown. This will allow us to recognize
the wide diagonal without making any of the choices used to construct the Band.
Lemma 28.12 (Free Hit Lemma). For a crown x and any f ∈ J
x 
there is a point y ∈ S(x) with
M
x 
∩ M
y 
= R
x
, R
x 
∪ {f } legal at y.
If y is a crown, it is the shaft of a crystal tie to x. Otherwise y is not interior to any arc of S(x)
in both colors of R
x
.
Proof. For every live D Voice, knots.rs checks that the free mask on the Sheet’s profile is 5.
By the Sheet invariant of Definition 20.1 this holds for the preferred profile of x. Thus the free
icons are 0, 2, namely ACE, ACF in the notation of triple in harpnotes.rs.
Each of these icons must have a hit, even though the definition of a free icon imposes no
lower bound. Otherwise, in the complementary pair containing an unhit free icon, both icons
are unhit by the definition of the free choice. Exchange the free designation in that pair alone.
This is a valid choice before standardization, since hits and free choices transform exactly under
changes of coordinates by Lemma 17.4. Theorem 27.1 applies for every such choice, allowing
new preferred coordinates but using the same final Band. After the exchange the two free triples
intersect in just one color, whereas the checked mask 5 requires an intersection of size two. A
change of coordinates preserves this size, a contradiction.
Take a hit for R
x 
∪ {f }. The predicate pay requires this triple in M
y 
and a zero wall mask.
If a narrow color at x also belonged to M
y
, the three consecutive colors consisting of it and the
two wide colors would all have the same contact sign, by the two adjacent wall tests. Their
sectors have total width greater than a semicircle, since the remaining sector is shorter than a
semicircle. They cannot all fit in the half-plane for that sign. Hence M
x 
∩ M
y 
= R
x
.
At a crown y the hit test in knots.rs gives P
y 
= R
x 
and R
y 
= J
x
, as required for a crystal
with shaft y. In particular the triple is legal there. If y is of type T, its triple is live. At type S,
pay specifically excludes containment of the blocker in the triple, so again it is live. In these
two cases only x can initiate the activity required by pay and its two letters must differ. In the
interior of an arc in both wide colors, every nearby regular reading would be R
x
, precluding the
switch.
Lemma 28.13 (Intrinsic test). A diagonal d at a crown x is wide if and only if some y ∈ S(x)
satisfies one of the following conditions.
(i) The point y is not a crown, d is live there and y is not interior to any arc of S(x) in both
colors of d.
(ii) 
The point y is a crown with d also a diagonal there, and neither heat bit at x in this tie is
set.
Proof. 
A common pair that is a diagonal at both crowns forces a crystal by Lemma 28.2. The
heat rule in Section 13 then depends only on accumulation of regular readings at the two offsets
by one angular unit. In knots.rs the heat mask is checked to be 3 at the shaft and 0 at the
other end. Thus (ii) detects exactly the wide end of such a shared diagonal. Lemma 28.12
supplies a witness of type (i) or (ii) for the wide diagonal. For d = P
x
, condition (i) would put y
on a narrow arc by Lemma 28.5, and in its interior because the endpoints are crowns. This is
impossible.

150 The chromatic number of the plane
The two diagonals are therefore intrinsic, and so are the narrow arcs by their description as
closures in Lemma 28.3. In particular the chains and their signs can now be studied entirely in
terms of the cover.
29 The signs along a chain
Each knot has two neighbors, one at each end of its narrow arc. The signs on the corresponding
N ties determine how the narrow pairs of colors change as we follow the chain. We will show
that a change of sign is possible only on a short cycle.
Theorem 29.1 (Ribbon Theorem). On every chain other than a cycle of length six, all N ties
along the chain have the same sign.
The proof studies a ribbon of ordered pairs of knots around the diagonal in the product of
the chain with itself. We first derive geometric restrictions on short strings of knots and on
the relative positions of two such strings. If the signs change on a sufficiently long chain, the
restrictions force an alternating marking of its knots. We then widen the ribbon by induction
on the separation along the chain. For suitably separated knots of opposite markings, their
distance compared with one, together with the contact signs in case of equality, will detect which
knot comes first. This leads to contradictory comparisons on a cycle and to a violation of local
finiteness on an infinite chain.
29.1 Skips and distance comparisons
We use the same symbol for a knot and its position when taking distances. The two knots of a
double crown remain distinct throughout. A neighbor of a knot always means a neighbor along
its chain. Thus an N tie between the positions of two knots gives an adjacency only if it uses the
chosen arc at both ends. We measure angles in units of 60
◦ 
and write e
a 
= (cos(πa/3), sin(πa/3))
in oriented coordinates.
Consider three successive knots. By the Chain Rules (Lemma 28.4), up to naming the colors
there are two possibilities for their narrow pairs.
• Equal signs give a star AC, AB, AD, with A, B, C, D distinct and C, D the wide colors at
the middle knot.
• Opposite signs give a hairpin AC, AB, BC, with C wide at the middle knot.
In either case the two outer knots are joined by the narrow arc centered at the middle knot. We
call this arc a skip. It lies in both narrow colors of its center.
Lemma 29.2 (Distances along a chain). Two steps along a chain give distance strictly between
zero and one. Three steps give positive distance, less than one for a positive middle tie and
greater than one for a negative middle tie. Four steps give distance at most one. In particular
every cycle has length at least five.
Proof. The two-step distance is the chord of a skip of angular length strictly between zero and
one by Lemma 28.3. For three steps, take the middle step to be e
0 
and the other two to be
−e
a
, −e
b
, respectively. The distance is
|e
a 
+ e
b 
− e
0
|, 0 < |a|, |b| < 1. (25)

29 The signs along a chain 151
Indeed |a|, |b| are the lengths of the narrow arcs at the two inner knots. A positive middle tie
joins an arc start to an arc end, so a, b have opposite signs. A negative tie joins two starts or
two ends, so their signs agree. The horizontal component of e
a 
+ e
b 
− e
0 
is positive, and
|e
a 
+ e
b 
− e
0
|
2 
− 1 = 2(e
a 
− e
0
) · (e
b 
− e
0
) = 8 sin 
πa
6 
sin 
πb
6 
cos 
π(a − b)
6
has the sign of ab.
Four steps are covered by two skips meeting at the middle knot. The narrow pairs at their
centers share a color in both the star and the hairpin. The skips therefore lie in a single component
of that color, of diameter at most one by Lemma 6.1. A three-cycle or four-cycle would give
distance one in two or three steps, respectively.
For a color shared by two knots, its near bit is true if their distance is less than one and false
if it is greater. At distance one we use the sign of the contact in that color, taking near to be true.
This is well defined by Theorem 12.4. All distances between the two components in that color lie
weakly on the same side of one, and a sign at a tie witnesses a strict distance on that side.
Here is the resulting skip comparison. Let u, v be the ends of the skip centered at x, and let
y be a knot whose position differs from x. The comparisons of u and v with y have a common
near bit on all colors in P
x 
∩ M
y
, provided that intersection is nonempty. Indeed some point of
the skip has distance different from one to y, since S(x) and S(y) are distinct circles. This same
strict distance determines every indicated bit.
29.2 Distances between neighbors of complementary triples
We need two additional restrictions before passing to the finite tests. The first translates the
Pinwheel Lemma into inequalities between positions. At a double crown, we call the arc of the
other knot the backside arc of the given knot.
Lemma 29.3 (Pinwheel distance). Suppose knots x, y have complementary legal triples and
|x − y| ≤ 1. If either knot is double, require both its neighbors to be at distance at most one from
the other knot. Then every neighbor of x is at distance greater than one from every neighbor of y.
Proof. The centers are distinct since their palettes together contain six colors. By Lemma 28.6
each crossing of S(x) and S(y) lies on a narrow arc of one of the two crowns. At a double, the
endpoints of the selected arc lie in the closed cap cut out by the other unit disk. The cap is
shorter than a semicircle, so it contains the whole selected arc. Its antipodal arc misses the cap
and cannot account for either crossing.
Take y − x horizontal to the right. The crossings are separated by at least two angular units
on each circle, so they cannot lie on the same narrow arc. Choosing the orientation, we may
write the crossing on the arc at x as x + e
β 
and the other as y − e
β 
, where
cos(πβ/3) = |x − y|/2, 1 ≤ β < 3/2.
The neighbors in question have the form x + e
u
, y − e
v
, with u, v interior to I = [β − 1, β + 1],
since each arc has length less than one.
We minimize the distance over I × I. For fixed v, put h = y − x − e
v
. The squared distance is
|y − e
v 
− (x + e
u
)|
2 
= |h|
2 
+ 1 − 2h · e
u
.
If h̸ = 0, an interior maximum of h · e
u 
would require e
u 
to point along h, since the opposite
direction gives a minimum. But h lies in the lower closed half-plane, whereas e
u 
lies strictly

152 The chromatic number of the plane
in the upper half-plane for u interior to I. Initially 0 < v < 3, so h̸ = 0 and moving u to a
suitable endpoint strictly decreases the distance. We can then move v to an endpoint by the
same argument without increasing the distance. At opposite endpoints e
u 
+ e
v 
= e
β 
, giving
distance one. At equal endpoints the distance is at least 2 − |x − y| ≥ 1. The original distance
was therefore strictly greater than one.
29.3 A restriction at a change of sign
Say that u mixes q if P
q 
has one color in R
u 
and one in J
u
. The second restriction concerns the
two skips on either side of a hairpin. If both mixing conditions below held, each skip would leave
very little freedom for readings on the circle at the opposite end of the string.
Lemma 29.4 (Hairpin Lemma). Let u, p, x, q, v be five successive knots, with a hairpin at x.
Then u cannot mix q while v mixes p.
Proof. Suppose both mixing conditions hold. Reverse the string if necessary to give ties px, xq
signs +, −, respectively. Write
P
p 
= AC, P
x 
= AB, P
q 
= BC.
A hairpin at p would give P
u 
= BC, whereas mixing requires P
u 
∩ P
q 
= ∅. Likewise P
v 
∩ P
p 
= ∅.
We thus have stars at p, q and the signs along the string are +, +, −, −. The N tie rule and
mixing now give
P
u 
= AD for some D, C ∈ R
u
, B ∈ J
u
,
B ∈ P
v
, C ∈ R
v
, A ∈ J
v
.
In particular the positions of u, v differ, and |u − v| ≤ 1 by Lemma 29.2. The negative tie at v
precludes a double there.
We compare the regions cut out on S(u) and S(v) by the unit disks about the other knots.
The mixing conditions will bound the lengths of certain arcs that lie inside just one of two disks.
These bounds first force a double at u, then force D to occur at v. A tie from v to a tip of the
other arc at u will then put q too close to two antipodal points.
Put a = ℓ
p
, b = ℓ
x
, c = ℓ
q
. Choose coordinates in which p = x + e
0 
and q = x + e
b
. The tie
xp is a start at x, hence an end at p. The tie xq is an end at both x and q. Applying the Chain
Rules once more gives
p − u = e
−a 
at the arc end at u, q − v = e
b−c 
at the arc start at v.
Comparing caps. For 0 < |z − z
′
| ≤ 1, the open cap for z
′ 
on S(z) consists of angles θ with
|z + e
θ 
− z
′
| < 1. Its angular length belongs to [2, 3). Its start and end angles α, γ, in that order
around the shorter interval, satisfy e
α 
+ e
γ 
= z
′ 
− z. This follows by resolving the two vectors
along the line of centers. Interchanging the centers adds three to both angles, modulo six.
On S(v) compare the caps for x and u. In an open interval inside one cap and strictly outside
the other, the distances to the two ends of the skip centered at p straddle one. Hence both colors
of P
p 
are absent throughout this interval. Call such an interval a stripe. If it misses the narrow
arcs at v, the Clean Arc Rule (Lemma 6.10) and Lemma 28.3 leave only R
v 
and the singletons
in J
v 
as possible regular readings. Since C ∈ R
v 
and A ∈ J
v
, excluding P
p 
= AC color by color
leaves only the singleton in J
v 
\ {A}. That color covers the stripe, first on the dense set of regular
readings and then by closedness everywhere. Its component has diameter at most one, so the
stripe has angular length at most one. On S(u) the same bound holds for the caps for x, v, using
the skip centered at q and the other mixing condition.

29 The signs along a chain 153
On S(v) the cap for x starts at 3 + b and ends at b − c, since x − v = e
3+b 
+ e
b−c
. Its start is
more than one angular unit from the whole narrow arc at v. Indeed the forward gap to that
arc is 3 − c and the backward gap is 3 + c − ℓ
v
. Consequently the cap for u must start within
one unit of 3 + b. To see this, take open intervals of length 1 + ϵ immediately before and after
3 + b, with ϵ > 0 small. The first must contain a point outside both closed caps and the second a
point inside both open caps. Otherwise one of the intervals would be a stripe longer than one,
since a cap endpoint in the interior of an interval separates its two sides. Moving in increasing
angle from the first point to the second, we enter the cap for u and hence pass its start. Letting
ϵ decrease to zero gives the assertion. Write this start as 3 + t, where
b − 1 ≤ t ≤ b + 1. (26)
On S(u) the cap for x starts at 3 and ends at −a, whereas the cap for v starts at t by
antipodality. If u were single, its narrow arc ending at −a would again be more than one unit
from the start 3, in both directions. The same stripe bound would bring the two starts within
one unit of one another. This is impossible since −1 < t < 2.
Locating the crossing at a double. Thus u is double. Write the cap for v on S(u) as
(t, 3 + s), with t − 1 ≤ s < t by its length. We claim that
0 < s < 2 − a. (27)
If s ≤ 0, the cap ends at or before 3 and its next translate starts at 6 + t > 5. Then (3, 4 + ϵ) is
a stripe for small ϵ > 0. It misses both narrow arcs, since one ends at 3 − a and the other ends
at 6 − a and has length less than one. This contradicts the stripe bound.
If s ≥ 2 − a, use v − u = e
t 
− e
s 
and the positions of p, q to obtain
e
b−c 
= e
b 
− e
0 
+ e
−a 
+ e
s 
− e
t
.
By (26), [s, t] ⊆ [2 − a, b + 1], and every angle in the latter interval is strictly between b − c and
b − c + 3. Projection of the unit vector onto e
b−c 
decreases with angle there. Replacing s, t by
2 − a, b + 1, respectively, can therefore only increase the right-hand projection, which already
equals one. Yet the resulting vector is
e
b 
− e
0 
+ e
−a 
+ e
2−a 
− e
b+1 
= e
b−1 
+ e
1−a 
− e
0
.
It has norm less than one by the calculation in Lemma 29.2, since b − 1 < 0 < 1 − a. This proves
(27).
For clarity, call the arc ending at p the front arc of u. Write w, w
′ 
for the starts of the backside
and front arcs, respectively, taking at each start the knot that uses this tie. These positions are
antipodal on S(u).
Now the crossing u + e
3+s 
= v + e
3+t 
belongs to no narrow arc of either center. At u its angle
lies between 3 and 5 − a, strictly between the two arcs as in Figure 19. At v it lies within one
unit of 3 + b by (26), while the entire narrow arc is farther than one unit from that angle.
It follows that D ∈ M
v
. Indeed otherwise P
u 
= J
v 
= AD. We could then complete P
u
by C and P
v 
by the other color of R
v
, giving complementary legal triples in contradiction to
Lemma 28.6.

154 The chromatic number of the plane
0 3 − a 3 5 − a 6 − a 6
backside
w 
front
w
′ 
p
Cap for x
Range of 3 + s
Figure 19: Angles on S(u) in the double case of the Hairpin Lemma. The narrow arcs have length
ℓ
u 
< 1 and their starts w, w
′ 
are antipodal. By (27) the end of the cap for v lies strictly between the two
arcs, since the front arc starts at 6 − a − ℓ
u 
> 5 − a.
A forced tie. The knot w is a neighbor of the other knot at the crown of u. Since the front arc
ends at p with P
p 
= AC, the Chain Rules give P
w 
= DC. The backside end, at angle 3 − a, lies
in the cap for v, as t < 2 < 3 − a < 3 + s. This arc carries D and D ∈ M
v
, so straddling gives
|w − v| ≤ 1. On the other hand the backside arc lies strictly outside the closed cap for x. Hence
|w − x| > 1. The skip centered at q joins x to v and carries C, also present at w, so |w − v| ≥ 1.
This tie shares P
w
, leaving only an N tie or a crystal tie with shaft w by Lemma 28.2. The
Crystal Lever (Lemma 28.10) excludes the latter because u is the position of an N neighbor of w
and |u − v| ≤ 1. In the N case w, q have different narrow pairs, DC, BC, and so occupy distinct
positions. Since v is single, these are the positions of its two neighbors, giving |q − w| < 1, even
if the tie uses the other knot at the position of w. At u, the front arc has endpoints p, w
′
. Thus
the four steps q, x, p, u, w
′ 
give |q − w
′
| ≤ 1, contradicting |w − w
′
| = 2.
29.4 The finite model for a ribbon
We can now test configurations of knots using only their signatures, the signs and types of ties,
and comparisons of distances with one. We need only show that every actual configuration gives
an assignment satisfying the model. Distinct knots can occupy the same position, and a unit
distance need not correspond to a step along the chain.
For each test we have an ordered list of distinct knots inducing either a path, a cycle, or two
disjoint paths. For two paths the list breaks just before the zero-based index cut. Inducedness
means that all adjacencies of knots in the list are exactly the specified ones, even when the two
paths come from the same chain.
Lemma 29.5 (Ribbon model). For any such list of knots of the sizes used below, the observations
on the knots, after a permutation of the colors, extend to a satisfying assignment of the constructor
Ribbon in ribbon.py. The auxiliary bit gray at each knot is free at this stage.
Proof. 
We describe the assignment and verify its constraints. The program uses Logic from
Section 8. Here one asserts that exactly one literal is true, ban forbids a conjunction, diff gives
exclusive or and meet detects a nonempty intersection.
Knots and normalization. The vectors p, r, j encode the signature P
x
, R
x
, J
x
. They partition
the six colors and each has size at least two, hence exactly two. The complement m of j is the
palette, and double records a double crown. The routine runs lists consecutive strings, wrapping
around a cycle and respecting any cut. In particular nb lists just the neighbors present in the
chosen graph.
The pair x, y selected for normalization starts at the middle index of the list, or of the first
path when there is a cut, rounding down half the relevant size. In every test this is an adjacent

29 The signs along a chain 155
pair. The N tie permits the choices
P
x 
= AB, R
x 
= CD, P
y 
= AC, F ∈ J
y
.
Indeed P
y 
uses one narrow and one wide color at x, and at least three colors are shared, so at
least one outside color at x is absent at y.
Unordered pairs. The same cell represents both orders of a pair x, y. Use lt, eq, gt for the
three distance comparisons with one and same for coincidence of positions. Coincident knots are
the two knots of one double crown, so their signatures agree. We set same to false at distinct
positions even if the signatures agree. On shared colors assign near the near bits defined above.
The mutually exclusive cases in the cell are as follows.
• Use n for an N tie and w for a W tie. In either case s denotes positive sign. For N, P
x
meets both P
y 
and R
y
. The color in the first intersection has near bit s and the color in
the second has the opposite bit. For W the same statements hold with P, R interchanged.
These rules in both orders follow from Lemma 28.2. In W, P
x 
also meets J
y
, and neither
end is double. In N, a double at either end forces positive sign.
• 
Set shaft[x] for a crystal tie with shaft x, and likewise for y. We have P
x 
= R
y
, P
y 
= J
x
when x is the shaft, and x is single by Lemma 28.10.
• Use even for a non-unit distance or a quiet tie. The shared near bits are unanimous. Assign
this same value to all remaining entries of near in this case. For a quiet tie neither diagonal
at either end is wholly shared, as imposed by the tests against the opposite outside pair.
In every case except even the nonshared near bits may be chosen freely. For even or W, set
plus to the majority near bit, the value taken by more than half of the shared colors. For even
all shared colors agree. In W the majority is the opposite of s, since exactly three colors are
shared and two have the opposite bit. In the other cases plus is free.
Set back[x] when the N tie uses the backside arc at x, and similarly at y. An adjacency
uses neither backside. An N tie between nonadjacent knots must use at least one backside, since
using the selected arcs at both ends would define an adjacency.
Strings and crossed pairs. For a string u, x, v, the bit hair detects a change of sign. For
c ∈ P
x
, membership of c in P
u
, P
v 
differs exactly in the hairpin case. For c ∈ R
x 
it differs
exactly in the star case. These are the two exclusive-or tests in runs(3). For each other knot
y whose position differs from x, use the common skip comparison for the literal l whenever
any comparison is required. If P
x 
∩ M
y 
is empty or x, y coincide in position, the literal is
unconstrained. Lemma 29.2 supplies all the distance clauses on strings of three, four and five
knots. The last clause on five knots is Lemma 29.4. The six off-diagonal intersections in cross
detect crossed signatures. Lemma 28.8 gives distance at least two, so a third point at distance
less than one from one end has distance greater than one from the other.
Ordered nonadjacent pairs. It remains to check the last loop of the constructor, for a pair
x, y in the indicated order.
• For W, use dir to indicate that both neighbors of x are at distance less than one from
y. The alternative is that both distances exceed one, by the Wide Lever (Lemma 28.11).
When both neighbors are listed, exit tests whether they supply distinct colors of J
x
, one

156 The chromatic number of the plane
each. If so and both N signs at x agree, the same lever gives the greater distances and the
opposite W sign.
• If x, y coincide in position, the neighbors of x use the backside at y. If the tie to y uses the
backside at x, the direction of y is separated from either endpoint of the selected arc by
at least 3 − ℓ
x 
> 2 angular units. Thus the neighbors of x have distance greater than one
from y.
• For a crystal tie with shaft x, Lemma 28.10 gives the required strict lower bounds for the
distances from neighbors of x to y and to neighbors of y.
• In pin, disjointness of P
y 
and M
x 
gives P
y 
= J
x
. When R
x 
∩ R
y
̸
 
= ∅, complete P
y 
by a
common wide color and P
x 
by the other color of R
x
. These are complementary legal triples.
The test visible at a double requires both neighbors to be listed and both to be within
distance one of the other center. Thus whenever pin holds, the distance test |x − y| ≤ 1
and both visibility tests allow Lemma 29.3 to be applied.
In these comparisons gt correctly returns false if handed the very same knot twice. This completes
the verification.
29.5 Propagation along the chain
The last computation of the proof consists of the following ordinary SAT tests in ribbon.py.
Each call of no changes only the search priorities before asking the solver with no assumptions.
The successful assertions and Proposition 8.1 give unsatisfiability in all 29 tests.
Test Parameters Induced graph
short(n) 5 ≤ n ≤ 20, n̸ = 6 cycle of length n
local() path on 16 knots
step(d) 5 ≤ d ≤ 16 path on d + 9 knots
outer() two paths on 13 knots each
We explain the additional clauses of the tests as we use them.
Proof of Theorem 29.1. 
Suppose the signs on a chain are nonconstant and the chain is not a
six-cycle. On a finite cycle we can start with a positive tie followed by a negative one. These are
exactly the signs prescribed by short, so Lemma 29.5 and the first row exclude all cycle lengths
through twenty.
An alternating marking. We can now take any window of sixteen successive knots as an
induced path. The test local requires at least one of the sign strings
− + +−, − + + + +, + + + + −, + + + − −−
or one of their sign reversals, at prescribed central indices in the window. Sliding the window
puts any occurrence at its prescribed index, so all these strings are forbidden. Every maximal
run of one sign has length one or three. Indeed a run of two gives the first forbidden string up to
sign reversal, and a run of four or more gives the second or third at a transition. This also rules
out a constant infinite tail. The fourth string excludes consecutive runs of three.
Flip the middle sign in each run of three. The resulting baseline alternates, and the flipped
positions are at least four apart. In particular a finite cycle now has even length n ≥ 22. Fix a

30 Wheels and their label cycles 157
forward direction and mark a knot gray if its outgoing baseline sign is positive, white otherwise.
The clauses of pattern hold on every forward path in our list. Adjacent markings differ, and the
bit flip comparing the marking with the actual outgoing sign cannot hold twice at separations
one, two or three. These are precisely the comparisons made on strings of three through five
knots.
Recovering order from comparisons. For a pair with neither an N tie nor a crystal tie
the majority near bit is defined and is the same in both orders. We will show that for opposite
markings this bit detects the forward order over a range of separations. On a cycle the range
must reach far enough to include both orders of some oppositely marked pair.
Call an ordered pair (x, y) good if it has neither an N tie nor a crystal tie, and its majority
near bit is true except when x is gray and y is white, in which case it is false. This is good(x,y).
To widen the ribbon of good pairs, we claim that every pair with forward separation d is good
when
d ≥ 5, d ≤ n/2 + 1 in a cycle.
We argue by induction on d. For 5 ≤ d ≤ 16, extend the string from x to y by four knots at
each end. In a cycle this is an induced path since d + 9 ≤ n/2 + 10 < n. The test step assumes
goodness for every forward pair in this window at separation at least five and less than d. These
assumptions hold by induction, with none required for d = 5. The final clause asserts failure of
goodness at indices 4, 4 + d. Unsatisfiability therefore proves the claim at this separation.
For d ≥ 17, use two windows x
−6
, . . . , x
6 
and y
−6
, . . . , y
6
, indexed in the forward direction
with x
0 
= x, y
0 
= y. The forward gap from x
6 
to y
−6 
is d − 12 ≥ 5. In a cycle the reverse
separation of the centers is n − d ≥ d − 2, leaving a gap of at least three on that side. Thus the
two windows together induce exactly the two paths used by outer. Both paths are read forward,
and no test on the spacing of flips crosses the cut.
Within either window outer assumes goodness for forward separations from five to twelve.
Across windows, the difference of list indices for x
i
, y
j 
is 13 + j − i, and the test assumes goodness
precisely when this difference is less than thirteen. As Figure 20 shows, these pairs satisfy
5 ≤ d − 12 ≤ d + j − i < d.
Thus all assumptions hold by induction. The remaining clause denies goodness for x
0
, y
0
, and
the last negative test proves the claim.
The contradiction. On a cycle choose an odd d within one of n/2. Both d and n − d are in
the proved range. The two knots have opposite markings, so goodness in the two orders requires
opposite values of the same majority bit. On a bi-infinite chain, fix a white knot. All knots at
least five steps ahead have majority near bit true with it, hence lie in its closed unit disk. This
contradicts local finiteness of the crowns (Lemma 12.6), since a crown supports at most two
knots.
30 Wheels and their label cycles
By the Ribbon Theorem (Theorem 29.1), the signs on a chain are constant unless the chain has
length six. We first treat a chain of constant sign. Its unit ties give one ordering of the knots,
and its skips will give a second ordering, around the boundary of a convex body of constant
width one. We will then show that in knot order the narrow pairs repeat with period three or
five.

158 The chromatic number of the plane
−6
−6
0
0
6
6
Index i in the first window
Index
 
j
 
in the second window
Induction applies, j < i
Target pair (x
0
, y
0
)
Separation d, j = i
Figure 20: The pairs across the two windows in outer. For the target (x
0
, y
0
) at the center, the shaded
cells supply the induction hypotheses. Moving one column to the right subtracts one from the forward
separation d + j − i, and moving one row up adds one. No goodness assumption is made on or above the
diagonal.
30.1 From a chain to a convex body
Consecutive narrow pairs have just one color in common. At three successive knots the pairs
form a star, so this common color is the same along the whole chain. Denote it by a and call it
the center color. Write the knots in order as p
i
, using indices in Z and repeating cyclically in
the finite case. Write γ
i 
for the skip from p
i−1 
to p
i+1 
centered at p
i
. Thus γ
i 
is a closed unit
circular arc of angular length strictly between zero and one, in both narrow colors of p
i
. Recall
that one angular unit is 60
◦
.
Proposition 30.1 (Shape of a wheel). Every constant-sign chain is a positive odd cycle with
distinct vertices. Its skips trace the boundary of a convex body K of constant width one. In fact
K = 
⋂
i
B(p
i
, 1), S(p
i
) ∩ K = γ
i
.
Two vertices are at unit distance precisely when they are consecutive in knot order.
Proof. Follow the skips, increasing the knot index by two at each step. The even walk visits the
even indices, going from p
2j 
to p
2j+2 
along γ
2j+1
. The odd walk starts one index later. Their
images E, O are connected subsets of H
a
, each of diameter at most one by the Straddle Rule
(Lemma 6.1). Thus the knots are bounded. Local finiteness of crowns and the bound of two
knots per crown force the chain to be a cycle. If its length n is even, each walk closes after n/2
skips and the walks use disjoint sets of skips. If n is odd, each walk uses all n skips once and
E = O.
The distance from p
0 
to p
3 
is strictly less than one for positive sign and strictly greater than
one for negative sign, by Lemma 29.2. Since p
0 
∈ E and p
3 
∈ O, the component comparison in
Lemma 6.1 makes all distances between E and O at most one in the positive case and at least
one in the negative case.
Suppose the sign is negative. Then n must be even. Consider all unit vectors u = p − q from
an odd knot q to a point p on the skip it centers. For any two of them,
2(p − q) · (p
′ 
− q
′
) = |p − q
′
|
2 
+ |p
′ 
− q|
2 
− |p − p
′
|
2 
− |q − q
′
|
2 
≥ 0.
Here the first two distances are at least one and the last two at most one. There is a vector h
with h · u > 0 for every such u. Indeed the open hemispheres with poles u cover this compact set

30 Wheels and their label cycles 159
of directions, so we may sum the poles of a finite subcover. By the Chain Rules (Lemma 28.4),
for negative signs the sense of traversal of γ
i 
alternates with i. Hence the skips centered at odd
knots are traversed in one common sense. Let J be the quarter-turn in this sense. At radius u
the unit tangent is Ju, and (Jh) · (Ju) = h · u > 0. The projection onto Jh therefore increases
strictly all along the even walk, contradicting its closure.
The sign is therefore positive and E ∪ O has diameter one. Its convex hull K has the same
diameter and has nonempty interior, since one skip already contains three noncollinear points.
Every skip lies on ∂K, since its points are at distance one from its center and K is in the closed
unit disk about that center. The skips of distinct knots have no common subarc. Even for two
knots at the same crown their arcs are antipodal and disjoint. The boundary of K is a topological
circle, so arcs on it with no common subarc can meet only end to end. At each junction of a
closed skip walk the incoming and outgoing arcs occupy the two local sides of the junction on
this circle. There is no third incidence. Thus the walk is open as well as closed in the boundary,
and it goes around just once since it uses no arc twice. In particular it cannot revisit a vertex
before closing. An even cycle would supply two such walks with disjoint sets of arcs. Thus the
cycle is odd, with one simple boundary walk, and all the p
i 
are distinct.
At an interior point of a skip the inward unit normal points to the centering knot. At p
i 
the
two one-sided inward normals point to p
i−1 
and p
i+1
. The inward unit normals there fill the
shorter interval between them, precisely the directions of γ
i 
seen from p
i
. Thus from each point
of support the unit step along any inward normal ends in K. The opposite supporting line must
be at least one unit away, and the diameter bound makes the width exactly one.
Every boundary point lies on at least one of the defining circles S(p
i
). A ray from an interior
point of K leaves at least one of the closed disks as soon as it leaves K, proving the intersection
formula. If w ∈ S(p
i
) ∩ K, the disk about w contains K and is tight at p
i
, so w − p
i 
is an inward
normal there. This proves the formula for γ
i
. Its only vertices are its two endpoints.
We call this body together with its chain a wheel. We use neighbor for adjacency in knot
order, so the neighbors of p
i 
are the endpoints of the arc it centers. In boundary order a step
changes the knot index by two. The wheel is strictly convex, as a finite intersection of strictly
convex disks with nonempty interior.
Lemma 30.2 (Boundary and Backside Tests). If z is not a wheel vertex, S(z) meets ∂K in at
most two points. For any z satisfying dist(z, K) ≤ 1 and 0 < |z − p
i
| < 2, the two intersections
of S(z) and S(p
i
) cannot both lie on the backside arc at p
i
, the antipodal image of γ
i 
on S(p
i
).
Proof. For the first assertion, each closed vertex disk cuts out on S(z) an arc shorter than a
semicircle, a singleton, or the empty set. Their intersection is again of this form, and only its
endpoints can be tight for any disk. For the second claim, the unit vectors from p
i 
to the two
intersections sum to z − p
i
. If both lie in the backside directions, their angle is less than one unit
and their sum is an outward normal of length greater than one. The supporting line at p
i 
then
separates z from K by more than one.
30.2 The labels in knot order
The label of p
i 
is its narrow color other than a. The opposite arc γ
i 
inherits the label of its center
p
i
, so the whole arc carries that color and a. By the star rule the neighbors’ labels are the two
wide colors at p
i
. In particular the sequence of labels never backtracks.
Theorem 30.3 (Wheel Theorem). In knot order the labels on a wheel are repetitions of a simple
cycle on three or five distinct colors. We call this cycle the link of the wheel and the two types
wheel-3 and wheel-5.

160 The chromatic number of the plane
Proof. Form the graph on the labels used, joining two when they occur consecutively in knot
order. This connected graph on at most five vertices supports a closed nonbacktracking walk of
odd length. If its maximum degree is at most two, it must be an odd cycle and the walk repeats
it. It remains to exclude a label with three or more neighbors in this graph.
Suppose e is such a label. At a wheel vertex x labeled e let the neighbors have labels b, c.
Choose a further neighbor d of e in the label graph, realized by consecutive knots p, q labeled
e, d. Thus M
x 
= {a, e, b, c} misses d, and neither p nor q is x or a neighbor of x. In particular
|x − p| < 1, |x − q| < 1.
Write f for the sixth color. The Free Hit Lemma (Lemma 28.12) supplies z ∈ S(x) with legal
triple bcf and M
x 
∩ M
z 
= {b, c}. Hence a is absent at z, so z is not a vertex of this wheel. If z
is a crown it is the shaft of a crystal tie to x.
Our aim is to force three points of S(z) on ∂K. One is x itself. We claim that S(z) also meets
the wheel arcs centered at p and q. By Proposition 30.1 these are arcs of a simple boundary
walk. They are disjoint, since adjacent knots have no common knot neighbor on a cycle of length
at least five, and neither arc contains x. The claim will therefore contradict the Boundary Test
(Lemma 30.2).
Fix t ∈ {p, q}. Since 0 < |t − z| < 2, the circles S(t) and S(z) cross twice. The triple aed is
legal at t and complementary to bcf at z. We first show that each crossing u lies on a narrow
arc centered at t or at z. Otherwise the Pinwheel Lemma (Lemma 28.6) puts one of t, z in the
interior of a narrow arc centered at u, with both arc colors from the corresponding triple. A
crown such as t cannot lie in such an interior. An arc through z would cross S(x) transversely
there, since 0 < |u − x| < 2 by |u − t| = 1 and |t − x| < 1. At least one of its two colors from bcf
occurs at x, contradicting the Straddle Rule.
Suppose neither crossing lies on the wheel arc centered at t. Each must then lie on its backside
arc or on a narrow arc centered at z. The Backside Test excludes two backside crossings, since
dist(z, K) ≤ |z − x| = 1. On S(z) the closed unit disk about t cuts out a cap of angular length
less than three. Its endpoints are the two crossings, and x lies in its relative interior. We bound
the lengths of the two pieces into which x divides this cap.
For a crossing on a narrow arc centered at z, the Crystal Lever (Lemma 28.10) puts z − x, the
direction directly away from x, in the unique narrow interval at z. This interval has length less
than one, so the crossing has angular distance greater than two from x on S(z). For a backside
crossing u, the radius u − t is an outward normal to K at t. Since x ∈ K and x̸ = t, we have
|u − x|
2 
≥ 1 + |t − x|
2 
> 1. Its angular distance from x on S(z) therefore exceeds one. At least
one piece of the cap has length greater than two and the other has length greater than one, a
contradiction. This proves the claim for both p and q.
Figure 21 illustrates the distinction between the link length and the number of knots. The
cycle length is odd, so the number of repetitions is odd as well.
31 Paired triangles and the arrangement of shapes
The chains with a change of sign produce pairs of curvilinear triangles. We determine which
sides of their circular arcs are interior, and how these triangles and the wheels of Section 30 can
meet. Once we discard triangles strictly inside wheels, we will have a locally finite collection of
closed shapes with disjoint interiors. We also prove a distance constraint on triples of colors near
a wheel-5.

31 Paired triangles and the arrangement of shapes 161
0
1
23
4
Wheel-5 with 5 knots
0
1
2
0
12
0
1
2
Wheel-3 with 9 knots
Figure 21: Regular Reuleaux polygons illustrating the two orderings. Numerals give color labels. In the
left panel the neighbors of 0 are 1, 4 in knot order and 2, 3 in boundary order. In each panel the straight
segments are unit ties. The two radii from the top vertex and the skip it centers are highlighted.
31.1 The two triangles of a six-cycle
Consider a chain on which both signs occur. By Theorem 29.1 it is a six-cycle. Its knots p
0
, . . . , p
5
have distinct positions. Indeed two steps apart we have the distinct endpoints of a narrow arc,
and three steps apart the distance is positive by Lemma 29.2. Write s
i 
for the sign from p
i 
to
p
i+1
, with indices modulo six. The comparison of |p
i−1 
− p
i+2
| with one determines the middle
sign s
i
. Traveling the other way gives the same comparison for s
i+3
. Thus the signs have period
three.
There are two mixed patterns up to cyclic shift. Put x = p
0 
and y = p
3 
as in Table 1. To see
the color entries, take the star at x with narrow pairs BC, AB, BD in order. The hairpins at
indices 1, 2 give AD, AB for indices 2, 3, and those at 5, 4 give AC, AB at 4, 3. The star at y
gives its two wide colors. At each hairpin only one wide color is specified.
Index i 0 (x) 1 2 3 (y) 4 5
s
i
, type I + − + + − +
s
i
, type II − + − − + −
Narrow pair AB BD AD AB AC BC
Wide pair CD A∗ B∗ CD B∗ A∗
Table 1: Forward signs and pairs on the mixed six-cycle. Each asterisk denotes a color left unspecified at
that vertex.
The skips joining the even vertices are centered at the odd vertices, and conversely. The two
resulting walks bound shapes called pods. We prove below that each bounds a Jordan domain
and include the boundary in the pod. The two pods are partners. The even pod has root x, ears
p
2
, p
4
, and center color B, common to all three boundary arcs. Its arcs from x to p
2
, from p
2 
to
p
4
, and from p
4 
to x carry BD, AB, BC, respectively. They are centered at p
1
, y, p
5
, respectively.
The odd pod has root y, ears p
1
, p
5
, and center color A. In fact the change i 7 → 3 − i together
with A ↔ B interchanges the two descriptions. A double can occur only at a root in type I, since

162 The chromatic number of the plane
both incident signs must be positive.
The three vertices of either pod serve as centers of unit circles that cut out its partner. For
the choice of a fill in Section 32 we will need to test both patterns of inequalities against the
same three vertices.
Lemma 31.1 (Pod chambers). The odd pod is the closure of a connected component of the open
set specified in the corresponding row below, where w is the variable point.
|w − x| |w − p
2
| |w − p
4
|
I >1 <1 <1
II <1 >1 >1
We call these the two strict XOR patterns against the even vertices. For either type of chain, the
type I open set is connected whenever it is nonempty. If both patterns occur for these same three
test vertices, the type II open set is connected as well. The analogous assertions hold with the
two pods exchanged. No pod contains a crown in its interior.
Proof. All three even vertices have color A, which occurs on the whole odd boundary walk. The
three-step comparisons of x, p
2
, p
4 
with their respective opposites y, p
5
, p
1 
use the middle signs
s
1
, s
3
, s
5
. These give precisely the strict inequalities in the corresponding row. Straddling gives
the matching weak inequality throughout the walk. Each arc has equality for its own centering
vertex. Since the even vertices are pairwise at distances strictly between zero and one, their unit
circles intersect transversely. A second equality in the interior of an arc would therefore violate
a weak inequality. At each odd vertex exactly two equalities hold. For example, p
1 
is at unit
distance from x, p
2 
and satisfies the strict comparison with p
4
. Consequently the three arcs form
a simple closed curve. Along each arc the strict region lies locally on the prescribed side. At the
vertices the two active constraints meet transversely, giving a single sector of angle less than π
on the region side.
We verify that this local description gives the whole boundary of one chamber. The unit
disks centered at the ears p
2
, p
4 
both contain x in their interiors. On a ray from x, let r
2
, r
4 
be
the distances to the respective circle boundaries. These are continuous positive functions of the
angle. The radial interval for type I is
1 < r < min(r
2
, r
4
),
and for type II it is max(r
2
, r
4
) < r < 1. The directions for type I form the intersection of the
two open caps cut on S(x) by the ear disks. Each cap is shorter than a semicircle. The directions
for type II are outside both closed caps. Each connected interval of allowed directions has length
less than a full turn. At either end the two radial graphs bounding the region come together.
Thus every chamber has a Jordan boundary. The simple closed curve of skips locally bounds the
same chamber as one follows it through the corners, so it is that entire Jordan boundary. The
intersection of two open caps shorter than semicircles is an interval if nonempty, giving the type
I connectivity assertion. When both patterns occur the caps overlap, since a type I point gives
a direction in both caps. The union of their closures is then a single arc, so its complement is
connected, giving the type II assertion.
At an interior point of the odd pod, the comparisons with x and with each of p
2
, p
4 
are
strictly opposite. The two even arcs from x to the ears carry BD and BC. Straddling along
them excludes B, C, D from the point. This leaves at most three colors, so the point cannot be a
crown. The same proof applies to the even pod after exchanging partners.

31 Paired triangles and the arrangement of shapes 163
1 5
4 2
p
3 
= y
p
0 
= x
B
A
foot
Type I
1 5
2 4
p
3 
= y
p
0 
= x
B
A
Type II
Figure 22: Model configurations of partner pods, with roots x, y and indices from Table 1. Dashed
unit segments give the six-cycle. Each colored arc is centered at the knot skipped between its endpoints.
The letters A, B identify the colors common to the three arcs of the respective boundaries. The shading
indicates the domains. In type I the marked point on the even pod is the first intersection of the segment
from x toward y with the opposite side.
Figure 22 illustrates the reversal of the three comparisons. For example, the two roots are
farther than one apart in type I and closer than one in type II.
Lemma 31.2 (Confinement). At a boundary point of a pod or wheel, all sufficiently nearby
occurrences of its center color lie in the closed shape.
Proof. Each incident arc gives a contact with the crown centering that arc. At the crown the
contact in the shape’s center color is signed. Its sign confines occurrences near the boundary
point to one closed side of the circle, by Section 12.1. To determine the side, the entire shape
boundary is connected in the center color and has a strict comparison somewhere with the
centering crown. For a wheel this comparison is near, and for a pod it is the one in Lemma 31.1.
Thus the prescribed side is the interior side of the arc. At a corner both constraints hold, and
their intersection locally gives the closed shape.
Lemma 31.3 (Foot of a type I pod). In type I let L = |x − y| − 1. Then 0 < L < 
√
3 − 1.
Starting at x and traveling distance L toward y, one passes through the interior of the even pod
to a point in the relative interior of its arc centered at y. We call this point the foot.
Proof. 
The lower bound follows from the three-step comparison. In Equation (25) the two angles
a, b have absolute values less than one. Thus |2e
a 
− e
0
|
2 
= 5 − 4 cos(πa/3) < 3, and likewise for b.
The vector e
a 
+ e
b 
− e
0 
is the midpoint of those two vectors, proving the upper bound. The root
x is on both circles centered at the partner ears p
1
, p
5
, and y is strictly inside both disks. Along
the segment, both ear inequalities are therefore strict immediately after x, and the distance to y
stays greater than one until the foot. The type I chamber is unique by the cap description in
Lemma 31.1. The strict ear inequalities at the foot exclude its being an endpoint of the arc.

164 The chromatic number of the plane
31.2 Contacts between shapes
For the moment include all pods and wheels. Every crown is a vertex of one shape, or of two if
it is double, since each knot occurs exactly once as a vertex in the construction from its chain.
Each shape has diameter at most one. Its boundary is connected in its center color and the
shape lies in the convex hull of its boundary. Thus the shapes are locally finite by Lemma 12.6.
Lemma 31.4 (Wheel isolation). If a point outside a wheel has its center color, it is at distance
at least one from every point on the wheel boundary.
Proof. By Proposition 30.1 some vertex is at distance greater than one. Apply the Straddle Rule
to the connected boundary.
Lemma 31.5 (Meetings of shapes). At each corner the interior angle is the sector of the shape’s
center color. At a double vertex the two center colors are its two narrow colors. Shape boundaries
do not cross. The only possible nesting is a pod strictly inside a wheel. A wheel vertex cannot
be double. After discarding nested pods, all interiors are disjoint, and at a meeting of two open
boundary arcs their colors other than their respective centers agree.
Proof. Corner sectors. At a vertex the incident arcs carry two different edges of the sector cycle
with the shape’s center color in common. For wheels this follows from the two different neighbor
labels. For pods it follows from Table 1, including at the ears. At p
2
, for instance, the edges
are BD, AB and the common color B is wide. Each incident arc carries the narrow pair of its
centering crown. The N tie to that crown gives opposite contact signs for the pair by Lemma 28.2.
Seam Pinning (Corollary 12.5) makes their common sector boundary perpendicular to the radius.
The tangent ray into the arc lies in both through hulls, which contain the boundary ray and
are shorter than a semicircle. Thus it is the boundary ray. The two rays delimit the center
sector, and the interior angle is the shorter angle between them, by convexity for a wheel and by
Lemma 31.1 for a pod.
At a double vertex, both incident N ties of each knot are positive. The shared narrow color
in those ties is the center color of the shape having that knot as vertex. It differs between the
two knots, since otherwise the same color would be near in antipodal directions, impossible for
its positive-width sector. Thus the center colors are the two narrow colors. Their sectors are
separated by the wide sectors, so the shapes meet locally only at the vertex.
Noncrossing and nesting. An open boundary arc contains no crown. At an interior point of
an arc, each arc color can have contacts only in the radial direction or its opposite, by straddling.
Thus neither color can belong to a blocker, which would give contacts in an interval of directions.
Two arcs crossing transversely would have disjoint color pairs, giving multiplicity four with no
blocker, contrary to the Parity Theorem (Theorem 11.1). Distinct arcs cannot overlap, since
the only two skips with a common center are antipodal. Thus each pair of boundaries has only
finitely many contacts, all tangencies away from the vertices. At a tangency, as at a shared
vertex, neither curve changes sides. Hence each Jordan curve stays on one closed side of the
other. Their interiors are disjoint or one shape contains the other.
Nothing can be nested in a pod, since no vertex can be in its interior, and a shared vertex
precludes nesting. Two wheels cannot nest either. Inclusion and equal widths would give equality
of both supporting lines in every direction, hence equality of the bodies. If a pod is contained in
a wheel, even an internal tangency of their open arcs is impossible. Near such a tangency the
pod would have to lie inside the unit disk bounding the wheel there. But distinct tangent circles
of the same radius bound externally tangent disks, and coincident circles would give overlapping
arcs. Thus the containment is strict.

31 Paired triangles and the arrangement of shapes 165
Excluding double vertices on wheels. A wheel and pod cannot meet at a double vertex. Such a
vertex would be the pod root, and both ears would lie outside the wheel, since the shapes do not
nest and the ears are single. In the even-pod notation the wheel center color would be A. Both
ears carry A by Table 1 and lie at distance less than one from the root, contrary to Lemma 31.4.
We next exclude two wheels of center colors A, B meeting at a double vertex v. Strict
convexity and disjoint interiors imply that all other vertices on wheel A are outside wheel B.
Among those vertices only the two neighbors of v are at unit distance from it. All the rest are
closer, so by isolation they cannot carry B. The two neighbors have labels different from that of
v. Thus the label B of v cannot repeat. By Theorem 30.3 the link occurs just once. A cycle of
length three is impossible by Lemma 29.2. Thus both wheels have length five.
Order the link of wheel A as BCDEF . Its wide pair at v is CF , so the link on wheel B
contains F AC in a suitable orientation. Take on each wheel the arc incident at v with label C,
and denote their other endpoints by u on wheel A and w on wheel B. They are connected in C,
so |u − w| ≤ 1. Their palettes are ACDE and BCDE, each with C wide. Indeed u has label D
with neighbors C, E. On wheel B the two remaining labels D, E may occur in either order.
The next boundary arc from u on wheel A carries E and ends at the vertex t labeled F . This
vertex has B wide and is tied to v. By isolation its distance to wheel B is one, attained at v.
Since a convex body has a unique nearest point to t, we have |t − w| > 1. Now w also carries E,
so distances from w along the E-arc from t to u cannot straddle one. This gives |u − w| ≥ 1,
and the earlier bound from color C gives equality.
The tie shares three colors and neither narrow pair is present at the other end. It is therefore
a W tie by Lemma 28.2. Its common wide color C is near, since u, w belong to the same
C-component. But the two N ties at u are positive and the neighbors labeled C, E have wide
pairs BD, DF , respectively. Together they supply the two colors B, F missing at u. The Wide
Lever (Lemma 28.11) forces the W sign to be negative, a contradiction.
Colors at a tangency. Discard the nested pods. At any tangency of open arcs of the remaining
shapes, neither center color can be a color of the other arc. Otherwise it would occur just off
the point of contact outside its shape, contrary to Lemma 31.2. The two arcs together thus
have at least three colors. Four are impossible, since none of them can belong to a blocker there.
Consequently their noncenter colors agree.
We call the remaining shapes outer shapes, and the noncenter color of an arc its exterior color.
We retain the original partnership relation, even when one partner has been discarded.
31.3 A geometric constraint near a five-label wheel
For a wheel-5, two successive labels and the center color form a legal triple at either of the
corresponding vertices. We will use the Pinwheel Lemma to keep the complementary triple away
from the wheel under the following condition.
Definition 31.6. A legal triple at y is exposed if y is not in the relative interior of any narrow
arc whose pair belongs to the triple.
Lemma 31.7 (Neighbor Test). Let K be a wheel-5 of center color a and link 01234. If y /∈ int K
has exposed legal triple 234, then dist(y, K) ≥ 1.
Proof. 
Suppose dist(y, K) < 1. The point y cannot be a vertex of this wheel, since every legal
triple at a vertex contains a. Thus 0 < |p − y| < 2 for every vertex p, by the diameter bound.
The crossings force a double. We show that y is double and that for every vertex p labeled 0
or 1 whose wheel arc misses S(y), we have |p − y| < 1. Fix a vertex p of either label. It has legal

166 The chromatic number of the plane
triple a01, complementary to 234. By the Pinwheel Lemma, each crossing of S(p) with S(y) lies
on the wheel arc centered at p or on a narrow arc centered at y. Indeed p is a crown, the triple
at y is exposed, and the wheel vertex p is single.
First suppose every such p contributes a crossing on its own wheel arc. Choose neighboring
vertices with labels 0 and 1. Their two arcs are disjoint and therefore each contains just one
crossing by the Boundary Test (Lemma 30.2). For either vertex p, if b is this crossing and c the
other, then c − y = p − b. Thus the direction from y to the other crossing is antipodal to the
direction from p to b. The two chosen arcs each have angular length less than one and include
the directions from their respective centers toward each other. Those directions are opposite, so
the two other crossings have angular separation greater than 3 − 1 − 1 = 1 at y. They require
two narrow arcs at y, so y is double in this case.
Otherwise some p has both crossings off its wheel arc. Both must then lie on narrow arcs
centered at y. Thus in either case y is a crown. Since no crown lies in an open boundary arc and
y is not a wheel vertex, y lies outside K.
By the disk description of K, some vertex is at distance greater than one from y. By
assumption K also contains a point at distance less than one. Both strict inequalities are attained
in its connected interior, so S(y) meets int K.
Consider any p of label 0 or 1 for which both crossings are off its wheel arc. Both crossings
are exterior to K, since S(p) ∩ K is precisely that arc. Yet the shorter arc of S(y) between them
meets int K, since it is the part inside the disk about p. If the crossings belonged to a single
narrow arc at y, it would contain this shorter arc, meeting both the exterior and interior of K.
But every narrow arc is part of a shape boundary, and Lemma 31.5 gives noncrossing even for
the discarded shapes. Thus the two narrow arcs at y are both needed. They are antipodal and
shorter than one, so the angular separation of the crossings exceeds two. Equivalently |p − y| < 1,
since the separation in radians is 2 arccos(|p − y|/2).
Propagating the comparison along the boundary. Since y is exterior, its nearest point in K
lies on the boundary, at distance less than one. Wheel isolation (Lemma 31.4) therefore excludes
a at y. As y is double, its palette consists of 234 and one of 0, 1. Reflecting the link to exchange
0 and 1 and also 2 and 4, we may take M
y 
= {1, 2, 3, 4}.
Delete the relative interiors of the wheel arcs labeled 0. Each boundary step advances two
places along the link, so the remaining strings have the following form up to reversal, with arc
labels above the arrows between successive vertex labels.
1 
2
−−→ 3 
4
−−→ 0 
1
−−→ 2 
3
−−→ 4.
Every remaining arc shares its label with y. Thus along each arc the distances to y cannot
straddle one.
At an internal vertex t the two incident arc labels form its wide pair. Both occur at y, whereas
its narrow pair contains the absent color a. A tie to y would therefore have to be a W tie or a
crystal tie with y the shaft, by the Tie Table (Lemma 28.2). Both are impossible for a double by
Lemmas 28.11 and 28.10. Thus no internal vertex is tied to y, so successive arcs have the same
weak comparison with one throughout the string.
The arc centered at any vertex p of label 1 has endpoints labeled 0 and 2, internal vertices
of a string. Neither endpoint is tied to y, and an interior crossing would be transverse since
0 < |p − y| < 2, giving a forbidden straddle in color 1. Thus neither crossing is on this wheel
arc. By the first part of the proof |p − y| < 1. Every string contains a vertex labeled 1, so all its
vertices lie at distance at most one from y. This contradicts the existence of a vertex at distance
greater than one from y.

31 Paired triangles and the arrangement of shapes 167
31.4 Recurrence of the finite patterns
In Section 37 we will need the same color data at widely separated locations. We ask for exact
repetition of finite patterns, without prescribing the lengths or directions of their arcs.
Lemma 31.8 (Recurrence of wheels and doubles). We may take the fixed cover so that each
wheel recurs arbitrarily far away with the same center color and cyclic sequence of labels and
signatures, and each double recurs arbitrarily far away with the same signature. Here we consider
all chains before discarding nested pods.
Proof. We specify countably many events for recurrence as in Section 5.4. In each rational ball
we ask for the first vertex of an ordered wheel cycle with the prescribed data, or for a double
of a prescribed signature. The Intrinsic Test (Lemma 28.13) will let us express these events as
analytic sets of covers, independently of the auxiliary choices used to build the Band. The tests
need only have their stated geometric meanings on the covers to which the preceding arguments
apply.
Membership in a color is a closed condition on the point and the cover. Thus we can test
palettes and multiplicities by Borel conditions. Use angular intervals on the real line projected
modulo six. For a regular reading at a given angle on a unit circle, require a closed angular
interval with rational endpoints containing the angle in its interior. Require the prescribed colors
to be present throughout and all others absent. Presence throughout is closed, and absence on
the compact interval is open. These countable tests also detect which regular readings occur
in any given open angular interval. In particular we can test blockers, hence crown type and
liveness, by the Clean Arc Rule.
For each signature include a point witnessing its wide diagonal in the Intrinsic Test. In the
first case we must exclude the interior of an arc carrying both diagonal colors. Require that
there be no rational closed interval containing the given angle in its interior and carrying the two
colors throughout, with no restriction on other colors. In the second case the shared diagonal
is a blocker at both crowns, hence an interface nonedge at both. The tie is active by the Tie
Table. The first heat rule of Section 13.3 therefore applies. At each offset by one angular unit it
asks whether some blocker pair at the first crown, disjoint from the second palette, occurs as a
regular reading arbitrarily close to the offset angle. This is a countable neighborhood test. Thus
all the conditions on a proposed witness are Borel.
By Lemma 28.3, the union of narrow arcs at a crown is the closure of the regular readings of
its narrow pair. This closure meets a rational open angular interval exactly when the readings
do. Such hits determine a closed set. Include the angular endpoints as witnesses and compare
these hits with those of one closed interval or of two antipodal intervals. This detects doubles
and allows us to specify a finite knot cycle by matching endpoints to successive vertices in both
directions. We require distinct knots. Since both neighbors of each knot are specified, the cycle
exhausts its chain. For a wheel we also require each narrow pair to consist of the prescribed
center color and the label at that position. The common color excludes a hairpin, so every
successive triple forms a star and the signs are constant.
These conditions on the cover and finitely many witnesses are Borel, and projection gives
analytic events, measurable for the completed stationary law. There are only countably many
balls and patterns. As in Section 5.4, apply recurrence under translation by (1, 0) to all these
events simultaneously. The tests use fixed axes and angles relative to the chosen centers, so a
pattern in a returning frame is a pattern in the original cover at the translated location.

168 The chromatic number of the plane
Part V
From the cover to a plane map
Recall the conflict in Figure 1. Two interfaces involve the same pair of colors. The two components
of one color are near, while the two components of the other color are far. We seek a plane map
in which these comparisons agree except at prescribed pairs of interfaces.
We change the incidences at pods and keep track of opposite spokes at wheels. The changes
can bring two components of one color together even though a third component distinguishes
them. We therefore allow transitions within a color. A second source of conflicts, away from
crowns, can be confined to arbitrarily small neighborhoods of a fixed dust set.
The carrier realizes the new incidences on a plane while retaining a projection to the original
points. Sampling its palettes produces locally finite tiles. Keeping the large-scale adjacencies
of the tiles gives the skeleton, a plane map in which only the opposite-spoke exception remains.
Without a wheel-5, we use all three levels to find the two holes of Part VI. For the icosahedral
transport of Part VII, the skeleton and the survival of one chosen wheel-5 suffice.
32 Surgery on color components
Suppose colors i, j occur together at x and again at y. If the two i-components contain points less
than one apart, must the same hold for the two j-components? For the legal pairs of Section 28,
when x is a crown, we can describe all exceptions. Each involves the narrow diagonal of a crown
and an arc centered there. At pods we shall change the incidences to eliminate these exceptions
for edges between distinct colors. The new edge joins two components of one color at a single
root and components of different colors at a double root. At wheels we keep the exceptions in
explicitly paired transitions.
There are two tasks. We first decide which components to join, then which component to use
throughout each shape. The second choice must preserve the distance bound for components
that compare near.
32.1 Tokens and the near bit
The angular payments of Section 13.3 will play no further role. From now on a token consists
of a color i and a connected component of H
i
. Its original occurrences are all points of that
component.
We shall need locally constant comparisons even when components accumulate. Give the
tokens of each color the component quotient topology, and take the disjoint union over colors.
The token space is locally compact, metrizable and zero-dimensional. In each color the
quotient map from H
i 
to its tokens is proper. Indeed, the components have diameter at most
one by the Straddle Rule (Lemma 6.1). In the one-point compactification of H
i
, infinity is still a
singleton component. Otherwise, in the component containing infinity and a finite point p, the
Boundary Bumping Theorem [31, Theorem 5.6] would give a continuum from p to the boundary
of an arbitrarily large closed ball about p. In a compact Hausdorff space, components coincide
with quasicomponents. Thus the component quotient of the compactification is the image under
the map recording membership in all clopen sets. There are only countably many such sets, since
each is a finite union of basic open sets from a countable base. The image is compact, metrizable
and zero-dimensional. Removing the class of infinity gives the assertions. In particular, the

32 Surgery on color components 169
preimage of any compact set of finite classes in the compactification is compact and misses
infinity.
Call a token firm if it occurs at a crown. For tokens s, t of the same color, at least one of
them firm, define the near bit ν(s, t) to be 1 if some pair of original occurrences has distance less
than one and 0 if some pair has distance greater than one. In the first case we say the tokens are
near, in the second far. The Straddle Rule excludes having both signs.
In fact, fix a firm s occurring at a crown x. For every occurrence y of t some occurrence of s
has distance different from one to y. We may take x itself unless |x − y| = 1, in which case we
use the signed contact at x from Theorem 12.4. This proves that the bit is defined. The strict
comparison persists in a neighborhood of y within the color, so t 7 → ν(s, t) has clopen level sets
by the quotient topology.
32.2 Conflicts between legal pairs
A pre-edge is a legal pair at a point, viewed as an edge between the two tokens there, with
the point retained as its location. Recall from Section 28 that the legal pairs are the live pairs
together with the narrow pair at each crown. Call this last edge a jump. An arc edge is the pair
carried by a narrow arc, taken at any point of that arc, including either endpoint. The arc makes
this pair live even at its endpoints, by the Dust Rule (Lemma 6.3). Its two tokens are constant
along the arc and are firm.
For edges e = (s
i
, s
j 
) and f = (t
i
, t
j 
) of the same pair of distinct colors i, j, we compare ν(s
i
, t
i
)
with ν(s
j 
, t
j 
) whenever both are defined. A conflict means that they disagree. Equivalently, the
conflict indicator is
κ(e, f ) = ν(s
i
, t
i
) + ν(s
j 
, t
j 
) in F
2
.
Lemma 32.1 (Conflict Rule). Let two pre-edges have the same color pair. Suppose that one is
at a crown or is an arc edge. The comparison is defined, and there is a conflict exactly when
one edge is a jump and the other lies on a narrow arc centered at that jump and carries its pair.
Each arc edge can conflict with just one jump.
Proof. First suppose one edge is at a crown x, and write y for the other location. Both tokens at
x are firm. A conflict requires |x − y| = 1, since a strict inequality would settle both comparisons
the same way. If neither edge is a jump, the colors are consecutive at x. Opposite signs would
pin their seam to S(y), giving a nontrivial arc in both colors by Corollary 12.5. The Clean Arc
Rule (Lemma 6.10) and the exclusion of triple blockers (Theorem 12.8) would give a blocker pair
at y, contrary to liveness of the pair there.
If one edge is a jump, take its location as x. At unit distance the Arc Rule (Lemma 28.5)
puts the other edge on a narrow arc centered at the jump. The two colors have opposite signs
along this arc, including its endpoints, proving the converse as well.
If neither location is a crown, one edge is an arc edge. Move it to an endpoint of its arc,
which is a crown. Its tokens are unchanged, so both comparisons remain the same and the case
of two live edges applies.
Finally, if a jump conflicts with an arc edge, the entire arc must be at distance one from
that jump, since the tokens are constant along it. A nontrivial circular arc determines its center
uniquely.
32.3 Deleting center occurrences and adding transitions
We use the outer shapes of Lemma 31.5. Henceforth a pod means a kept pod unless otherwise
specified. Write P 
∗ 
for the partner of a pod P on its six-cycle. This partner may be nested in a

170 The chromatic number of the plane
wheel. If the root of P is double, write Q for the other pod at that same root. Both P and Q
are then kept.
An exterior occurrence is an original occurrence outside all kept shape interiors, with the
center color of each shape erased along its boundary. This is a closed condition on original
occurrences. Indeed, for each shape the intersection of its closed region with its center color is
clopen in that color by Lemma 31.2, and the shapes are locally finite. The center token, which
occurs all along the boundary, is therefore confined to the shape and has no exterior occurrences.
The same confinement holds for the center of a nested pod, which lies strictly inside a wheel.
The post tokens are the tokens having exterior occurrences and the wheel center tokens. We
first include two kinds of post-edges.
• An exterior edge is a pre-edge with both occurrences exterior at its location.
• The spokes of each wheel are its arc edges and its jumps, all incident to the center token.
The noncenter color of a boundary arc of any kept shape is exterior throughout the arc. At a
tangency the two noncenter colors agree. At a double root the two erased centers are the narrow
colors and the exterior arc colors are wide.
We next specify the transitions replacing the deleted pod centers. Use the notation of Table 1
and Figure 22 with root x, center color B, narrow pair AB and wide pair CD. The pod P gives
an exchange between two tokens of the fill color A. Write R for the A-token at the root and E
for the A-token at both ears, joined by the AB arc. Each companion color B, C, D supplies a
common neighbor u of R, E by pre-edges. The sides of P ensure that the same token u occurs at
both indicated locations.
Companion token u Pre-edge Ru Pre-edge Eu
B along ∂P AB jump at x AB arc edge of P
C along the BC side AC live at x AC jump at p
4
D along the BD side AD live at x AD jump at p
2
• At a single root both R, E are exterior at the indicated occurrences. Add the AA step
joining them.
• At a double root there are exchanges in A and B. Each root token is the center of the other
pod and is erased. Add the virtual edge joining the two ear tokens, denoted by E
A
, E
B
according to color.
These additions complete the post-edges. We retain the realization of each edge, for instance
the location of an exterior edge or the pod that supplies an AA step. This records which local
construction produced the edge. Whenever the comparison of two edges is defined, it depends
only on their endpoint tokens.
In both cases the new edge is a diagonal of a quadrilateral whose other corners are the wide
tokens at x. Its four sides are exterior edges at the root or ears. Figure 23 shows the two
diagonals and the paths they replace.
32.4 Comparisons after surgery
Call a post-edge special if it is a spoke, one of the new diagonals, or an exterior edge at a crown.
Its endpoints are firm. A wheel jump and the arc spoke centered at that jump are opposite
spokes.

32 Surgery on color components 171
B
AA step
Single root
R E
C
D
B A
Virtual edge
Double root
E
A 
E
B
C
D
Figure 23: Pod surgery in the graph of tokens. The solid perimeter edges survive. The dashed paths
through the erased center tokens have colors A, B, A on the left and A, B, A, B on the right. The latter
path lets us compute conflicts of the virtual edge by parity. The diagram records incidence only.
Lemma 32.2 (Post Rule). For two post-edges of the same pair of distinct colors, at least one
special, the comparison is defined. The edges conflict if and only if they are opposite spokes of
one wheel.
Proof. First suppose neither edge is virtual. By the Conflict Rule we need only inspect the arcs
centered at retained jumps. Wheel jumps give exactly the pairs of opposite spokes. The other
retained jumps are at pod ears. The arc centered at such an ear lies on the partner pod. If the
partner is nested the arc disappears altogether, and otherwise its center color is erased.
For a virtual edge use the three pre-edges in the right panel of Figure 23. From E
A 
take the
AB arc edge to the B-center, the root jump to the A-center, then the other AB arc edge to E
B 
.
We may take the arc edges at ears, so all these tokens are firm. If both edges are virtual, use
both paths. For an ordinary edge take the single edge as its path. Write γ
e
, γ
f 
for the paths
representing e, f . Every path edge has colors A, B, so we can compare any edge of one path with
any edge of the other. We have
κ(e, f ) = 
∑
a∈γ
e
∑
b∈γ
f
κ(a, b) in F
2
,
with sums over edge occurrences. Indeed each comparison of two same-color vertices occurs as
many times as the product of their degrees on the respective paths. Internal vertices have degree
two, so only the two endpoint comparisons remain.
Let P, Q be the pods at the root of a three-edge path. Its root jump conflicts precisely with
the AB arc edges on P 
∗
, Q
∗
. The arc edge on P conflicts only with the root jump on P 
∗
, and
likewise for Q. None of these edges on the partners is exterior or a spoke, since the partner’s
center is erased even when the partner is nested. This excludes a nonzero summand against an
exterior edge or a spoke. For two virtual edges, each partnership between pods at the two roots
contributes twice, once for the jump at each root against the arc at the other. These are all
contributions, so their sum vanishes.
32.5 Witnesses of exchanges
The Post Rule concerns distinct colors. For an AA step we need to know which tokens can detect
the change from R to E. More generally, for any exchange in A, call an A-token w a witness if
ν(w, R)̸ = ν(w, E). We allow original tokens here, including erased ones.

172 The chromatic number of the plane
Lemma 32.3 (Exchange Lemma). Fix a pod P of center color B at x, with exchange in A and
companions B, C, D. For a witness w, every pre-edge from w to a companion color has one of
the following forms.
1. On P 
∗
, the witness is the center token. The edge is an arc edge or the root jump there.
2. The root x is double. Write Q for the other pod at x. On Q
∗
, the witness is the ear token
of color A. The edge is one of its ear jumps or its AB arc edge.
The partners in this statement may be nested.
Proof. 
For the companion color in question take the common neighbor u of R, E specified above,
using pre-edges at crowns. If the witness edge is wv, then
κ(wv, Ru) + κ(wv, Eu) = ν(w, R) + ν(w, E) = 1 in F
2
.
The two comparisons with u cancel. Exactly one of the two pre-edges therefore conflicts with wv.
For B the edge Ru is the root jump. Its centered arcs are the AB arc of P 
∗ 
and, at a double
root, the AB arc of Q
∗
. The edge Eu is the AB arc edge of P , which conflicts only with the
root jump of P 
∗
.
For C the edge Eu is the ear jump at p
4
, which can conflict only with the corresponding AC
arc on P 
∗
. The edge Ru is live at x. For a conflict it would have to be an arc edge. The only
arcs through x are incident sides of shapes there, since no crown lies in the interior of a narrow
arc. Thus Ru can be an AC arc edge only on Q at a double root. Its conflicting jump is an ear
jump of Q
∗
. The argument for D uses ear p
2 
in place of p
4
.
In particular R̸ = E. Indeed the partner’s root jump conflicts with the AB arc edge from E
to the center token of P , but not with the jump from R to that same token. Thus the partner’s
center token witnesses the exchange.
Corollary 32.4 (AA Rule). A post token witnessing an AA step has no post-edge to any of its
companion colors. It cannot even have pre-edges to three distinct other colors. In particular it
cannot be an endpoint of any AA step.
Proof. The first case of the Exchange Lemma requires a confined center token, which is erased
even if the partner is nested. The second case requires a double root, whereas an AA step has a
single root. Hence no pre-edge to a companion is possible. This also excludes a virtual edge to a
companion, since each endpoint has a pre-edge to the other color along the three-edge path. Of
the five colors other than A, only two remain. Each endpoint of any AA step has pre-edges to
its three companions.
Lemma 32.5 (Protected tokens). A post token cannot witness any exchange if it occurs at a
wheel vertex, is a wide token at a pod root, or is a surviving root token R.
Proof. It suffices to exhibit pre-edges to three distinct other colors that cannot have the second
form in the Exchange Lemma. Only two colors lie outside the exchange color and its three
companions, so one of the edges goes to a companion. The first form is already excluded for post
tokens.
At a wheel vertex each narrow color has all three neighbors there. For a wide color use the
two ends of its incident wheel arc. It has edges to the center and to both vertex labels, which
are distinct by the absence of backtracking in knot order. No wheel vertex is a pod ear or lies on
a pod’s ear-to-ear arc.

32 Surgery on color components 173
For a wide token at a pod root, say C, use its edges to A, B there. No root is an ear or lies
on an ear-to-ear arc. The BC side takes the same token to ear p
4
, where it has an edge to the
wildcard color. This edge is neither a jump nor an arc edge, since the incident arcs carry BC
and AB. Finally a surviving R has all three required edges at its root.
32.6 Positions and distance control
We shall now fill each deleted region with one post token. A post token has all its exterior
occurrences as positions. A wheel center token also has the entire closed wheel as positions. For
a pod we choose one of R, E, called the low option, and give it the entire closed pod as positions.
Call the other option high. A position added in this way need not be an original occurrence. To
control distances to the whole pod, we want every post token near the low option to be near the
high option as well. It will then compare near at all three vertices.
Use the even indexing for the pod as in Section 31. The two strict XOR patterns for a point
compare its distances to the root and to both ears with one. In the first pattern the point is
farther than one from the root and closer than one to both ears. The second reverses both
inequalities. In type I take E low. In type II take R low if both strict patterns occur in the
plane, and E low otherwise. This always selects a post token, since at a double root both pods
have type I.
Lemma 32.6 (Monotonicity). If a witness is near the low option, all its original occurrences
belong to the closed partner pod. In particular, for a post token of the fill color, being near the
low option implies being near both options.
Proof. 
Approximate any occurrence of the witness by interior points of its color. The two
comparisons persist since the bits against the firm tokens R, E have clopen level sets. The
approximating points cannot be at unit distance from any of the three vertices. They therefore
realize the strict XOR pattern with the low option near.
In type I this is the first pattern. Its region is connected by Lemma 31.1, so it is the partner
interior. In type II the partner interior realizes the second pattern. If both patterns occur, that
second region is connected, and we chose R low. Otherwise we chose E low and the required
first pattern is absent. Taking limits gives the claimed confinement. On the partner boundary
the witness color is the center color, so there are no exterior occurrences, also when the partner
is nested. Nor could a whole wheel boundary lie in the partner pod. The witness thus cannot be
post.
To transfer distance estimates from vertices to positions we use the following two elementary
bounds. The quantitative version of the second bound will also allow a small error in the vertex
distances.
Lemma 32.7 (Spindle tests). Let K be a closed pod or wheel and d < 1 the maximum chord
length of its boundary arcs.
1. If z is within distance one of every vertex, it is within distance one of every point of K.
2. If z /∈ int K and its distances to all vertices are at least r ≥ d/2, then
dist(z, K) ≥
√
r
2 
− d
2
/4 +
√
1 − d
2
/4 − 1.
In particular for r = 1 the distance is at least 
√
3 − 1.

174 The chromatic number of the plane
Proof. The boundary arcs are minor unit arcs of angular length less than 60
◦
. The part of a unit
circle in the closed unit disk about z is empty, a point, a minor arc or the whole circle. Thus if
both endpoints are in the disk, the entire minor arc is in it. The disk is convex, so it contains
the entire region bounded by the arcs.
For the second assertion let u, v be endpoints of a boundary arc. For 0 ≤ t ≤ 1,
|(1 − t)u + tv − z|
2 
= (1 − t)|u − z|
2 
+ t|v − z|
2 
− t(1 − t)|u − v|
2 
≥ r
2 
− d
2
/4.
Passing from the chord to its arc costs at most the sagitta 1 − 
√
1 − d
2
/4 in distance. A nearest
point of K lies on its boundary, proving the bound.
Lemma 32.8 (Reach). If a post token is near a firm post token of its color, every position of
one is within distance one of every position of the other. Among post tokens of its color a wheel
center is near only itself.
Proof. 
By the disk description of a wheel (Proposition 30.1), every occurrence of its center
color outside the wheel is farther than one from some vertex, as in the proof of Wheel Isolation
(Lemma 31.4). Any other post token of that color has such an outside occurrence, either an
exterior occurrence or a point of another wheel boundary. The wheel center token itself has no
exterior occurrence, so it cannot fill a pod. Its positions have diameter one.
For the remaining tokens the bound holds within a single fill by the diameter bound on shapes.
It holds for exterior occurrences by straddling. If one token fills a pod, the other token is near
both options by Monotonicity. Its exterior occurrences are thus within one of all three vertices,
so the first spindle test applies.
It remains to compare the fills of two distinct pods P
1
, P
2 
of the same fill color. Each vertex
carries one of its pod’s two options. To apply the spindle test twice we seek all four near
comparisons between the options of the two pods. Write l
1
, l
2 
for the low options and h
1
, h
2 
for
the high options. From ν(l
1
, l
2
) = 1, Monotonicity gives
ν(l
1
, h
2
) = ν(h
1
, l
2
) = 1.
Only the comparison between the high options remains. If ν(h
1
, h
2
) = 0, each high option would
witness the other exchange while near that exchange’s low option. Neither high could then be
post. Thus both roots are double. At the root of P
i
, let Q
i 
be the other pod, whose center token
is h
i
. Write P 
∗
i 
for the partner of P
i
. By Monotonicity,
∂Q
1 
⊆ P 
∗
2 
, ∂Q
2 
⊆ P 
∗
1 
.
A closed Jordan disk containing the boundary of another contains the whole disk. Since pods
cannot nest, Q
1 
= P 
∗
2 
and Q
2 
= P 
∗
1 
.
The two fill pods cannot share a root, since at a double root their fill colors would differ. We
would therefore have two partnerships with the same two roots. By Lemma 31.3, the segment
from one root toward the other, up to the common foot and excluding endpoints, would be interior
to both pods at the first root. Their interiors are disjoint. Thus all four option comparisons are
near. Every vertex of either pod is within one of every vertex of the other, and applying the first
spindle test twice proves the result.
32.7 Topology after surgery
Lemma 32.9 (Post topology). The post tokens form a closed subspace of the token space. The
relation between post tokens and their positions is closed and has both projections proper. The

33 Synchronizing comparisons outside a sanctuary 175
positions of each post token have diameter at most one. Post adjacency is also closed with both
projections proper.
Proof. The exterior occurrences form a closed set in each color and their image in the component
quotient is closed by properness. The wheel center tokens form a locally finite set, since a compact
set of tokens has a compact set of original occurrences and the shapes are locally finite. This gives
closedness of the post space. The graph of exterior occurrences is closed. The extra positions are
added in a locally finite family of closed shapes, so the position relation remains closed. The
diameter bound follows from Reach for the firm tokens by comparison with themselves. All other
tokens have only original positions.
Over a compact set of tokens the original occurrences lie in a compact set. Each added
position is within one of an original occurrence, since the fill token occurs at a vertex of the
shape. Conversely a compact physical window meets only finitely many added shapes and the
original tokens occurring in the window form a compact set. Together with closedness this proves
properness in both directions.
Finally the live pairs form a closed relation on physical points, and jumps occur at a locally
finite set of crowns. Thus the exterior edges over any compact window form a compact family.
A compact set of incident tokens bounds the window needed for these edges by properness of
the original occurrence map. For spokes and the added diagonals an original occurrence of each
endpoint lies on the corresponding shape or on one of the two shapes at a double root. Hence
only finitely many such shapes are needed over a compact set of incident tokens. Their edge
families are compact. This proves the assertions for adjacency.
33 Synchronizing comparisons outside a sanctuary
The Post Rule of Section 32 leaves open the comparison of two nonspecial exterior edges with
the same color pair. The difficulty is at unit distance, where the strict distance comparison can
change sign. We shall assign a locally constant near bit to all same-color token pairs, allowing
an arbitrarily small error in distance. We can then confine any new conflicts to a prescribed
neighborhood, called a sanctuary, of a closed set of unit pairs whose ends form dust.
33.1 Live pairs at unit distance
A joint for ab is a pair of points x, y at unit distance with ab live at both. Liveness at each end
forces some color other than a, b at the other end. Thus both ends have multiplicity at least
three. By Sections 12 and 27, the possibilities are now T, S and D. At an S point v recall that
K
v 
is the pair left in M
v 
after removing its unique blocker.
The next exclusion will matter when we replace a point of type S by an interval in Section 34.
Along the open interval only colors of K
v 
can remain together.
Lemma 33.1. At a joint for ab, neither end can be an S point v with K
v 
= ab. In particular,
no two points at unit distance have the same live triple.
Proof. 
Suppose x is such a point. The blocker at x gives opposite beams using only a, b. By the
Probe Lemma 7.3, if ab were an interface edge at y, then S(x) would contain an arc in both a, b.
A regular reading on that arc would have to be ab, by the Clean Arc Rule (Lemma 6.10) and the
absence of triple blockers (Theorem 12.8). This contradicts liveness of ab at x.
At D every live pair is an interface edge. At S each color of the blocker has degree at least two
in the interface graph, by Corollary 6.14, and the two blocker colors are nonadjacent. Thus each

176 The chromatic number of the plane
is joined to both remaining colors. If y were of type S, the only possibility would be K
y 
= ab,
contrary to the Kings Lemma (Lemma 15.1).
It remains to consider M
y 
= abc. Since ab is missing from the connected interface graph, c is
a cut vertex. By the Articulation Lemma (Lemma 6.13), c has two antipodal contacts at y, and
a covers an arc through y centered at one of them. The contact of a with x must be normal
to this arc by straddling. Thus x is one of the two contacts of c. Now abc is live at x, since it
contains K
x 
and just one color of the blocker. This contradicts M
y 
= abc.
Finally, if a triple is live at both ends of a unit pair, each palette must contain an additional
color. D admits no live triple, so both ends are of type S. Every live triple there contains both
colors left after removing the blocker. Taking K
x 
at the first end therefore gives a joint of the
excluded kind.
33.2 The exceptional ends
Away from crowns, we would like to assign the far bit in both colors of a joint. Since each bit
compares individual components, we must watch for nearby pairs at distance less than one even
in one of those colors. We also set aside the ends of type S, which will require separate treatment
on the carrier.
Call a joint for ab exceptional if neither end is a crown and at least one of the following holds.
1. One of the ends is of type S.
2. For some i ∈ {a, b} there are p
n
, q
n 
∈ H
i 
with (p
n
, q
n
) → (x, y) and |p
n 
− q
n
| < 1.
In the second condition neither approximating point needs to carry the other color.
First we determine the direction of a joint at a T end. The following use of the Persistence
Principle (Proposition 5.7) requires one more countable family of events. Include in our list, for
all rational closed balls B
1
, B
2 
and color sets A
1
, A
2
, the event
∃ x
1 
∈ B
1
, x
2 
∈ B
2 
|x
1 
− x
2
| = 1, A
i 
⊆ M
x
i 
(i = 1, 2).
These events are local and closed by compactness of the balls.
Lemma 33.2 (Alignment). Let x, y form a joint for ab, with M
x 
= abc and y not a crown.
Then c has a contact at x. Every such contact is at y or 2x − y. Consequently, for fixed x, a, b,
the partner y is unique up to antipodes on S(x).
Proof. Suppose c has no contact at x. By compactness, in a sufficiently small open ball about x
of diameter less than one, we can freely use c. No point there is at unit distance from H
c
.
Choose disjoint rational closed balls about x, y, with the first inside this open ball. Take
them small enough that palettes in each are contained in the palette at the corresponding
end. Moreover, wherever the full palette M
y 
occurs in the second ball, ab is live there. This is
automatic for T by Corollary 6.12. For S the blocker persists wherever both its colors occur
sufficiently close to y, since liveness of that pair is closed. There are no crowns nearby to supply
a second blocker.
Use the event just described with the sets M
x
, M
y
, and let F be the compact set of all possible
first points witnessing the event. Fill a shrinking open neighborhood of F with c, staying inside
the free ball and away from the second closed ball. We use the perturbation of Section 6.3,
coloring on a dense open set and taking closures. These changes have common bounded support
in the free ball. The resulting covers converge to the original since F ⊂ H
c
. Yet any first witness
in a new cover must already have had a, b, as only c can have gained points. Its partner in the

33 Synchronizing comparisons outside a sanctuary 177
unchanged second ball has ab live, so originally the first witness also had a third color, necessarily
c. It therefore belonged to F , where only c remains. This contradicts persistence.
Finally, near x the circle S(y) is covered by c, since ab is live at y and only a, b, c are available
near x. Every contact of c at x must be radial to this circle by straddling. The existence of one
such contact fixes the line of the joint.
Lemma 33.3 (Dust Lemma). The exceptional joints form a closed set, and the set of all their
ends is closed dust.
Proof. For a fixed pair, the set of points where it is live is closed. Among points of multiplicity
at least three, every crown is isolated by Lemma 12.2, since only D crowns remain. Thus the
restriction to joints without crowns is closed. On this set the S condition is closed by upper
semicontinuity of palettes, and the second exceptional condition is a finite union of closure
conditions. The projections from the unit-distance locus to either factor are proper, so the
exceptional ends also form a closed set.
Reduction to paired continua. Suppose the ends contain a nontrivial continuum. The
fourfold points form closed dust by Lemma 6.5, so we can find a nontrivial continuum X of T
ends for one fixed pair ab, with fixed palette abc, and with partners having one fixed palette.
We may also require that the two ends range over respective patches of diameter less than
one, separated by a horizontal line after a rotation, with the partners above. To justify these
reductions, cover the exceptional joints with first end T by countably many compact pieces with
the indicated restrictions. This is possible because fixing an exact palette is a locally closed
condition and we can use a countable choice of small patches. Project these pieces to the first
factor and apply the Baire theorem on the given continuum, including the closed fourfold set
in the cover. Every nonempty relatively open portion contains a nontrivial subcontinuum by
boundary bumping (Section 6.2), so one projected piece contains such an X.
Within this compact piece the partner y of each x ∈ X is unique by Lemma 33.2, since the
partner patch of diameter less than one cannot contain antipodes. It depends continuously on x
by compactness. Its image Y is a nontrivial continuum. Indeed, a constant partner would put X
on one circle, giving an arc there in all three colors a, b, c, contrary to the Clean Arc Rule and
the absence of triple blockers. Thus the fixed partner palette is also of size three, by fourfold
dust. Reverse alignment shows that the pairing is bijective.
Separation by reflection. We claim that
|u − v| ≥ 1 (u ∈ X, v ∈ Y ),
and each point on either side has a strict inequality against some point on the other side. Fix a
pair of partners x, y. The palette at y has size three and contains a, b. It cannot also contain c,
since abc is live at x. Hence the contact in Lemma 33.2 is
z = 2x − y.
For y
′ 
∈ Y close to y, the portion of S(y
′
) in a fixed small neighborhood of x lies in H
c
, since ab
is live at y
′
. It follows that
|y
′ 
− z| ≥ 2. (28)
Indeed, if the distance were less than two, the circles S(y
′
) and S(z) would cross transversely
near x. An arc of S(y
′
) in H
c 
would then straddle unit distance from z ∈ H
c
. Their intersections

178 The chromatic number of the plane
x
y
z
y
′
S(z)
S(y
′
)
X
Y
p
q
u
v
u
′
v
′
Figure 24: Two steps in the Dust Lemma. Left, the forbidden crossing if |y
′ 
− z| < 2. The dashed
segment joins z to y
′ 
and the dashed arc belongs to S(y). Right, a schematic view of the final distance
comparison. The graphs X, Y are drawn straight and the horizontal scale is exaggerated. Comparing p
with the partner u
′ 
of u, and q with the partner v
′ 
of v, gives |p − q| ≥ |u − v| ≥ 1. Only the projections
p, u and q, v need be vertically aligned.
must be near x because the limiting circles are tangent there. See Figure 24. Since |x − z| = 1,
the triangle inequality gives |y
′ 
− x| > 1 for such y
′
̸
 
= y, with equality possible only on the ray
from z through x at y. There are distinct y
′ 
arbitrarily close to y. Now Y is connected and lies
in H
a
, so straddling excludes every distance less than one from x to Y . Interchanging the two
ends gives the remaining strict comparisons.
Ordering nearby occurrences. It follows that horizontal projection is injective on X. Of
two points on one vertical line the higher would be strictly closer than one to the partner of
the lower, since that partner lies above both. The same argument applies to Y with the order
reversed. Thus X, Y are continuous graphs over nondegenerate closed intervals. Choose partners
x, y with both projections interior to these intervals, avoiding at most four pairs.
Every p ∈ H
a 
∪ H
b 
sufficiently close to x has distance at least one from all of Y . Indeed, the
strict far comparison of x with some point of Y persists at p, and Y is connected in both colors.
Let u ∈ X have the horizontal coordinate of p. Comparing p to the partner u
′ 
of u shows that p
lies on or below u, since p is below the separating line. Similarly every q ∈ H
a 
∪ H
b 
sufficiently
close to y lies on or above the point v of Y at its horizontal coordinate. Hence
|p − q| ≥ |u − v| ≥ 1.
This contradicts exceptionality at the T–T joint x, y.
Remark 33.4. The reflected contact also gives a quantitative form of alignment. Consider two
nearby T–T joints (x, y) and (x
′
, y
′
) for ab, with the same respective palettes and M
x 
= abc.
Write y = x + n, y
′ 
= x
′ 
+ n
′
, d = x
′ 
− x. The crossing argument for (28) uses only the two
joints. It applies in either order, uniformly after restricting to sufficiently small patches around a
fixed joint, since one fixed neighborhood of the first end uses only a, b, c. Thus
|n + n
′ 
+ d| ≥ 2, |n + n
′ 
− d| ≥ 2.
Squaring and using |n + n
′
|
2 
= 4 − |n − n
′
|
2 
gives
|n − n
′
|
2 
+ 2|d · (n + n
′
)| ≤ |d|
2
.
In particular the unit normal n is locally 1-Lipschitz in x, and |y
′ 
− y| ≤ |d| + |n
′ 
− n| ≤ 2|d|.
Reversing the roles of the two ends gives |x
′ 
− x| ≤ 2|y
′ 
− y| for the inverse partner map.

33 Synchronizing comparisons outside a sanctuary 179
33.3 A clopen comparison on tokens
For each color pair ij let L
ij 
be the closed set of points where ij is live. We take a sanctuary to
be a symmetric open neighborhood of the exceptional joints in
∐
i<j
(L
ij 
× L
ij 
).
The label ij is retained in this space. Symmetry means invariance under interchanging the two
points.
Lemma 33.5 (Synchronization Lemma). Given a sanctuary U and a continuous symmetric
tolerance ε : R
2 
× R
2 
→ (0, ∞), there is a symmetric, locally constant bit b on all same-color
token pairs with b(s, s) = 1 for every token s and the following properties. Write 1 for near and
0 for far.
1. For every pair of original occurrences p, q of the respective tokens s, t,
b(s, t) = 1 =⇒ |p − q| ≤ 1 + ε(p, q),
b(s, t) = 0 =⇒ |p − q| ≥ 1 − ε(p, q).
The near bound holds also for post positions of post tokens.
2. Whenever at least one token is firm, b agrees with the firm comparison of Section 32.1.
3. For two post-edges of the same distinct-color pair, if either is special, a conflict occurs
exactly for opposite spokes. Every other conflict is between two exterior live edges whose
points, with their color pair, belong to U .
Proof. We shall prescribe each bit on a closed class of token pairs, then separate the two classes
by a clopen partition. Replacing ε by min(ε, 1/2) only strengthens the required bounds. Make
the following prescriptions.
1. For original occurrences
 p, q with 
∣
∣
|p − q| − 1
∣
∣ 
≥ ε(p, q) use the strict distance sign, near for
|p − q| < 1 and far for |p − q| > 1. Taking p = q gives b(s, s) = 1.
2. Keep all firm comparisons.
3. For
 (x, y) ∈ L
ij 
× L
ij 
outside U , prescribe a common bit for the comparisons in colors i
and j between their tokens at x and y. For |x − y|̸ = 1 use the strict distance sign. At
a joint with a crown end take the firm comparisons. They agree by the Conflict Rule
(Lemma 32.1), since the two live edges are not jumps. At a joint without crowns prescribe
far.
Compatibility on token pairs. Except possibly for the far bit at a joint without crowns,
each prescription has a strict witness, meaning original occurrences of the two tokens at distance
strictly on the specified side of one. This includes firm comparisons by Section 32.1. Any two
such witnesses agree by the component form of the Straddle Rule (Lemma 6.1).
At a joint without crowns outside U both ends are T, and nonexceptionality gives neighbor-
hoods of the ends in which no i occurrence on one side is strictly near an i occurrence on the other.
The same holds for j. Consider either color. If one of its two token components is nontrivial,
take a nontrivial subcontinuum through the corresponding end in its small neighborhood, by

180 The chromatic number of the plane
boundary bumping. Its distances to the other end cannot all be one. Otherwise it would contain
an arc of that color on the unit circle about the other end, which is T and carries that color.
The Clean Arc Rule would force a blocker there, impossible at T. This gives a strict far witness.
If both components are singletons their only distance is one, so they admit no competing strict
prescription. This proves compatibility.
Continuity of the common bit. We work on the complement of U in the space of live-edge
pairs. Away from unit distance continuity is immediate. At a joint without crowns it follows
from nonexceptionality and the local absence of crowns. The nearby distances are at least one,
and the bit is far also at equality.
Suppose now that x is a crown and y the other end of the joint. With x fixed, continuity
follows from the clopen comparisons against its firm tokens. To allow x to move, put n = y − x.
The two colors i, j are consecutive at the D crown. Their two sectors lie in the same closed
semicircle, with projection on n nonnegative for near and nonpositive for far, by Theorem 12.4.
Every common tangent direction of the two colors at x lies in the interior of the union of these
sectors. Indeed each of the other two sectors is contained in a tangent hull disjoint from one
of the two given hulls, by Lemma 12.1 applied to the diagonally opposite colors. Thus each
common tangent has strict projection sign.
For nearby live-edge pairs x
′
, y
′ 
with x
′
̸
 
= x, all limiting directions of x
′ 
− x are common
tangents. In
|y
′ 
− x
′
|
2 
= |y
′ 
− x|
2 
− 2(y
′ 
− x) · (x
′ 
− x) + |x
′ 
− x|
2
the first term is already on the required weak side of one. Indeed, with x fixed, the firm
comparisons persist at y
′ 
and the Straddle Rule applies to the corresponding occurrences. By
compactness of the limiting directions, the linear correction has the required strict sign and
dominates the quadratic term for all sufficiently close such pairs. This proves continuity also
when both ends move.
Extension. For each bit the prescribed token pairs form a closed set. Indeed the distance
prescriptions are closed on occurrence pairs, as are the two classes of the common prescription by
the continuity just proved and openness of U . Their images are closed because the component
quotient maps are proper. For the firm prescriptions, firm tokens form a locally finite family by
Lemma 12.6 and the diameter bound on components, and comparison against each is clopen.
The space of same-color token pairs is zero-dimensional and second countable by Section 32.1.
Cover it by countably many clopen sets each missing at least one of the two disjoint closed
classes. Subtracting the finitely many predecessors from each set in the enumeration gives a
clopen partition. Assign a compatible bit on each piece and intersect the resulting near set
with its transpose. The prescriptions are symmetric, so this gives a symmetric clopen extension
retaining all of them.
Every added post position belongs to a firm token, so the near bound there follows from
Lemma 32.8. The far bound concerns original occurrences only. Both tokens of any special
edge are firm. Hence the Post Rule (Lemma 32.2) remains valid, and the common prescription
precludes every other conflict outside U , since every nonspecial post-edge of distinct colors is an
exterior live edge.

34 A plane carrying the post-surgery palettes 181
34 A plane carrying the post-surgery palettes
The post-edges of Section 32 specify which tokens may meet. We realize these constraints on a
plane by three local changes. A collar along each boundary arc controls which exterior token
meets the fill. A disk at each corner lets us choose a diagonal of the four-cycle there. Finally, an
interval at each remaining point of type S separates the two colors of its blocker.
The resulting plane, called the carrier, will stay fixed when we sample locally finite maps from
it in Section 35. This will allow us to take limits even if the complexity of the maps increases
without bound.
We call a point of the carrier a site. We construct a proper surjection π from the carrier
onto the physical plane, uniformly approximable to arbitrary accuracy by homeomorphisms onto
that plane. Each site p will carry a nonempty palette P(p) of at most three post tokens, all
having π(p) as a position. The distinction between positions and original occurrences allows
us to use a fill throughout a shape while retaining the near bound of Lemma 32.8. We require
closed presence, meaning that
p
n 
−→ p, t
n 
∈ P(p
n
), t
n 
−→ t =⇒ t ∈ P(p).
Consequently, for any open neighborhood of P(p) in token space, all palettes sufficiently near p
are contained in it. Indeed, tokens with positions in a fixed compact region form a compact set
by Lemma 32.9.
34.1 Collars on the shape boundaries
We begin in physical coordinates with the outer shapes of Section 31. A fill is the wheel center
token for a wheel and the low token of the exchange for a pod. We want the fill to meet the
exterior token of each boundary arc without introducing contacts with other tokens that happen
to occur along that arc.
Insert a thin collar on the shape side of each open boundary arc. In normal coordinates let w
be its width, positive along the open arc and tending to zero faster than the distance to either
endpoint. We choose the strips of twice these widths disjoint in their interiors and inside their
respective shapes. This is possible by the positive corner angles and compactness away from the
corners, taking, for example, a sufficiently small multiple of a function vanishing quadratically
at the ends of each arc. At a tangency the two shapes have disjoint interiors. We can take all
widths bounded by one.
The first projection collapses the collar in the normal direction. In the depth coordinate use
the piecewise linear map through (0, 0), (w, 0), (2w, 2w) and leave the rest unchanged. This maps
the closed remainder of the shape onto the whole shape. Replacing the middle output by ϵw, for
0 < ϵ < 1, gives a homeomorphism with uniform error at most ϵ.
Away from the vertices, take the union of the following entries wherever they apply.
• Off the shape interiors, take all exterior occurrences.
• On the closed collar, take the exterior arc token.
• On the closed remainder of the shape, take the fill.
At depth zero the exterior arc token is already present. At the inner edge of the collar we
use both the arc token and the fill, counting a token just once if they coincide. The exterior
occurrences are closed by confinement, and every entry has the projected point as a position.
This gives closed presence away from the vertices.

182 The chromatic number of the plane
34.2 Resolving the corners
Replace each vertex by a closed disk, with its rim parametrized by directions of approach. In
disjoint, locally finite small disks about the vertices, collapse a smaller concentric disk to the
vertex and rescale the remaining annulus linearly in radius, fixing the outer circle. To project
a site to the physical plane, first apply this radial collapse, then the collar projection. Off the
inserted disks pull back the preceding palettes by the radial collapse.
Giving the collapsed disk a small positive image radius approximates this collapse by home-
omorphisms. Here and in the next construction, we can prescribe the accuracy separately on
each member of a locally finite family of relatively compact patches. Thus a new collapse can
first be approximated so that its error after the earlier projection is as small as desired, by
uniform continuity on each closed patch. Then approximate the earlier projection uniformly.
The composed projection remains surjective and proper. In particular, a continuous map at
bounded distance from a homeomorphism onto the physical plane is proper.
The rim. Use the four sectors of Theorem 12.4, assigning the token of each color at the vertex,
with the following replacement. For each shape meeting there, assign its fill to the sector of its
center color. Use both entries at a sector boundary. The center sectors are exactly the corner
angles, as shown in the proof of Lemma 31.5. The opposite signs on an incident arc pin the
sector boundary to its tangent ray.
These assignments already include all limits from outside the disk in the closed corner angles.
In an interior direction the taper of the collars leaves only the fill. At an incident arc direction,
the tangent hulls of the center and the exterior arc color both contain that direction. Each
remaining color is diagonal to one of the two, so its hull excludes the direction. On the exterior
side, the center color is absent by confinement or erased on the boundary. Thus the exterior
palette near the vertex in a sufficiently narrow wedge on this side consists of the exterior arc
color alone. In fact we have the same token throughout this wedge. The part on the exterior
side, including the arc, is connected and lies in that color. We may shrink the wedge to avoid all
other incident arcs, since their directions are distinct.
Elsewhere on the rim include also all limits of entries from outside the disk. Such limits are
vertex tokens by continuity of the component quotient. Their colors have the given direction
as a tangent and cannot be center colors. In these directions the sector entries are unchanged
from their original colors, whose tangent hulls contain the sectors. Since diagonal hulls are
disjoint, at most two tokens occur at any rim point, consecutive in the cyclic list if there are
two. Including all limits gives closed presence, since a limit of such limits is again obtained by a
diagonal sequence.
The interior. Write the four sector entries in cyclic order as T
1
, T
2
, T
3
, T
4
, choosing the indexing
so that we wish to join T
1 
and T
3
. Extend the four sectors into the disk by the tree dual to a
quadrilateral with this diagonal, as in Figure 25. The four interfaces from the sector boundaries
meet in pairs at two junctions, which are joined by a segment. Each closed region carries its
indicated token. Repeated tokens are allowed.
At a wheel vertex the diagonal is the jump, joining the wheel center and the vertex label. For
pods the following table gives the list up to reversal, with the chosen diagonal in columns T
1
, T
3
.
In the notation of Sections 31 and 32, we write F for the low token R or E of color A. At a

34 A plane carrying the post-surgery palettes 183
T
1
T
2
T
3
T
4
u
v
u
v
T
1
T
2
T
3
T
4
Figure 25: Resolving a corner with cyclic entries T
1
, T
2
, T
3
, T
4
. The two triangles on the left give the
palettes at u, v in the disk on the right. Its open segment uv carries the diagonal entries T
1
, T
3
. Repeated
entries count only once in a palette. In particular T
1 
= T
3 
can occur at a single root and T
2 
= T
3 
at an
ear. The angles are schematic.
double root the two fills are the respective ear tokens, subscripted by their colors.
T
1 
T
2 
T
3 
T
4 
Diagonal
Single root R C F D root to fill
Double root E
A 
C E
B 
D virtual edge
Ear at vertex 4 C F E ∗ ear jump
Here ∗ denotes the wildcard token. At the other ear interchange C and D. At a single root the
diagonal gives an AA step when F = E and repeats the same token when F = R.
Every pair of distinct tokens in a single palette on a corner disk or at the interface of a fill
with a collar is realized by a special post-edge. Indeed, consecutive exterior entries at a corner
are joined there. The edges incident to a wheel center are spokes, and a pod fill meets C, D
by edges at the root or ears. Against the exterior token E of the ear-to-ear arc, the fill either
coincides with E or gives the AA step. The same alternatives occur for repeated colors in the
table. In a three-token palette with two distinct tokens of the same color, the AA step supplied
by this construction has the third token’s color, C or D, among its companions.
Every tricolor palette on a disk projects to an exposed legal triple. At a wheel vertex we have
the jump and a wide color. At a double root, the colors of the two fills form the narrow pair,
again joined by one wide color. At ear 4 the tricolor junction has entries C, E, ∗, all exterior,
and at a single root there is no tricolor junction. These triples are legal by Section 28, and a
crown cannot lie in the interior of a narrow arc.
Wheel center disks. Near every occurrence of a wheel center token we have an ordinary
plane map, with singleton regions, both incident tokens along each interface, and triple junctions.
At the rim this follows from the constant exterior token in the wedge above. The inner collar
boundary extends as a simple arc to the rim, where it joins the interface drawn in the disk. We
may use piecewise smooth boundaries. The wheel center token occupies a closed disk obtained
by adjoining the center regions in the corner disks to the fill region along boundary intervals.
Indeed the inner collar arcs bound a disk before the radial blow-up, as the normal-coordinate
expansion identifies the closed remainder with the wheel. The blow-up replaces each corner of
this disk by the interval of center-sector directions on the rim. The two adjoining inner collar
arcs end at the two ends of that interval by the taper. Gluing the center region of the corner disk
along the interval therefore preserves the disk topology. Its projection is the entire wheel. No
two such disks touch, since collars separate the fills at tangencies and no wheel shares a vertex
with another shape.

184 The chromatic number of the plane
Along the boundary, the interfaces between successive junctions are alternately jump and arc
spokes. Each arc spoke projects onto its whole arc. To see the order precisely, index the n knots
cyclically, and denote the jump at i by J
i 
and the spoke for the arc centered there by A
i
. The
vertices occur in skip order, and each intervening arc has the skipped label. Thus the list begins
J
0
, A
1
, J
2
, A
3
, J
4
, . . .
with indices taken modulo n. Since n is odd, the 2n terms include each spoke once, with J
i 
and
A
i 
exactly n places apart. These are the opposite spokes of Section 32. The exterior labels of
J
0
, A
1
, J
2
, . . . are exactly the successive vertex labels in knot order, read twice around the chain.
If the label cycle occurs k times in knot order, it runs 2k times around the disk, where k is odd
by the Wheel Theorem 30.3 and the oddness of n.
34.3 Separating a blocker by an interval
Call the sites off the closed corner disks that correspond under radial collapse to points outside
the shape interiors exterior sites. This includes the zero-depth edges of the collars. We identify
these sites with their physical points for now, and after the next operation use the term for their
full preimage.
The remaining pairs to separate are precisely the blockers at exterior sites of type S. Even on
an open boundary arc both members of such a blocker remain, since neither arc color can belong
to the blocker. Type S is impossible at an arc tangency by Section 31. These sites form closed
dust. Indeed they project injectively to the fourfold dust of Lemma 6.5, are relatively closed on
the exterior away from corner disks, and cannot accumulate at the disks, since a crown has a
punctured neighborhood of multiplicity at most two by Lemma 12.2.
Near such a site with blocker bd, work in the coordinates before the radial blow-up, which are
physical coordinates on the exterior. The simultaneous presence of b, d characterizes the sites to
be resolved locally. Since liveness of bd is closed, the blocker persists wherever both colors occur
nearby. This forces multiplicity four, and there are no crowns nearby. Just inside a boundary
arc the collar contains neither color. By Lemma 6.15, we can choose a vertical direction so that
a point of b and a point of d on one vertical line must coincide.
Cover the sites to be resolved by disjoint, locally finite, relatively compact open patches of
this kind, with the affected sites compact in each patch. Indeed a closed dust set has a basis of
compact clopen sets. Exhaust it by increasing compact clopen subsets covering its intersections
with successively larger closed balls, and partition each successive difference into finitely many
sufficiently small clopen pieces. Each piece has positive distance from the union of the others, if
any. Take open neighborhoods of thickness at most one and less than one third of each relevant
separation, with closures inside the chosen charts. This gives the required local finiteness and
separation.
In each patch we shall insert an interval at every site carrying both blocker colors. We keep
one color only at the top, the other only at the bottom, and all remaining entries along the
whole interval. To obtain a plane again we use a function monotone on vertical lines. Its graph,
completed across the jumps, gives the space for the intervals.
Lemma 34.1 (Wall blow-up). Let P be a bounded open patch in the plane, and B, D nonempty
compact sets in a neighborhood of P . Suppose that any b ∈ B and d ∈ D on a common
vertical line coincide. One can replace each point of B ∩ D in P by an interval, keeping the
patch homeomorphic to P and the collapse uniformly approximable by homeomorphisms fixed
at the frontier. The lifts of B and D obtained by retaining only the top and bottom endpoints,
respectively, over their intersection are disjoint and relatively closed.

34 A plane carrying the post-surgery palettes 185
Proof. Let e be the upward unit vector. Form the closed sets
U = B + [0, ∞)e, V = D − [0, ∞)e.
By the hypothesis, U ∩ V = B ∩ D. Use the graph over P of
s(p) = 
dist(p, V ) − dist(p, U )
dist(p, V ) + dist(p, U )
off this intersection and insert the whole interval [−1, 1] over each point of the intersection. The
resulting graph is relatively closed in P × [−1, 1]. Along an upward vertical line the distance to
V is nondecreasing and the distance to U nonincreasing, by translation of the two sets. Thus s
is nondecreasing. On a line through an inserted interval it is exactly −1 below the interval and
+1 above. The asserted lifts are closed since they are given by p ∈ B, s = 1 and p ∈ D, s = −1,
respectively.
To identify the graph with the patch, set h(p) = 
1
2 
dist(p, P 
c
) and use the maps
F
t
(p, s) = p + th(p)se, 0 < t ≤ 1.
Consider two graph points (p
i
, s
i
) over a vertical line, with original heights z
2 
> z
1
. Write
h
i 
= h(p
i
). By monotonicity of s, the bound |s| ≤ 1, and the Lipschitz constant 1/2 of h,
h
2
s
2 
− h
1
s
1 
= h
2
(s
2 
− s
1
) + (h
2 
− h
1
)s
1 
≥ − 
1
2 
(z
2 
− z
1
).
Thus the image heights increase by at least (1 − t/2)(z
2 
− z
1
). Points of an inserted interval
are also strictly ordered. Each component interval of the vertical slice of P is therefore covered
exactly once. Indeed the displacement vanishes at its ends and the inserted interval fills the only
possible jump. The inverse is continuous by closedness of the graph and compactness of [−1, 1],
since points approaching the frontier have displacement tending to zero and cannot map to a
limit in P . Using F
1 
as the identification, the homeomorphisms F
t
F 
−1
1 
extend by the identity
outside P and converge uniformly to the collapse, with error at most t sup h.
For B, D in Lemma 34.1 use the sites carrying b, d, respectively, in the palettes already
assigned, restricted to a compact neighborhood of the closed patch in the separation chart. These
sets are compact by closed presence and compactness of the tokens over bounded regions. In
particular the open collar contributes neither color. In the patch the intersection is exactly the
compact set of sites to resolve, and the choice of separated patches excludes such sites on the
frontier.
On each inserted interval retain b only at the top and d only at the bottom. Keep every other
entry over the entire interval. At least one such entry remains, even on a boundary arc, where
the exterior arc color survives. Elsewhere pull back the palettes unchanged. Closedness of the
two lifts gives closed presence in the patch, and no entry is deleted at its frontier, where the
collapse extends by the identity. Each retained token still has the projected point as a position.
The wall operation is a homeomorphism off the sites being resolved, so it preserves the ordinary
map neighborhoods of the wheel center disks.
34.4 The resulting palettes
Call a site tidy if some neighborhood uses only finitely many tokens. We collect the properties of
the fixed plane just constructed.

186 The chromatic number of the plane
Proposition 34.2 (Carrier properties). The carrier has the proper projection and closed presence
specified above. Its palettes satisfy the following assertions.
1. Each palette contains one to three tokens. Every pair is joined by a post-edge. Two distinct
tokens of the same color are joined by an AA step which, if there is a third token, has its
color as a companion.
2. Each wheel center token occupies a closed disk with the ordinary map and spoke order of
Section 34.2.
3. Every tricolor palette projects to an exposed legal triple at a point outside all shape interiors.
4. Around each non-tidy site there is a neighborhood throughout which all tokens have original
occurrences at their projections. The colors of the palette at the site form a live set at its
projection. Among non-tidy sites the projection is injective away from points of type S and
crowns.
Proof. 
The collar and corner assertions were checked in Sections 34.1 and 34.2. On the exterior
all palettes are now live. At an S point we have removed at least one member of the only blocker.
Elsewhere on the exterior the physical palette was already live. On an open boundary arc at
least the center was erased, and in the S case we have also removed a blocker color. Thus no
tricolor palette remains over an arc interior. Every narrow arc is a boundary arc of a retained
shape or lies strictly inside a wheel, so the exterior tricolor palettes are exposed as well.
The closed fill regions together with their attached closed sectors in the corner disks form
a locally finite union of closed sets consisting of tidy sites. At the ends of a fill sector on the
rim, this uses the constant exterior token in the adjacent wedge. All non-original entries are
confined to this closed union. Positive-depth collar sites and corner disk interiors are tidy too.
Thus a non-tidy site is exterior or lies on a rim outside the fill sectors, where it has at most
a consecutive pair and hence a live palette. The only remaining possible multiple projections
among such sites are those over S points and crowns.
34.5 Confining conflicts to dust
We cannot simply take the full preimage of a dust set under the projection, since a single point
can lift to a whole interval. For the exceptional ends of Section 33, the crucial restriction is that
the site must still carry the pair defining the joint.
Lemma 34.3 (Dust Conflict Rule). There is a fixed closed dust set Z on the carrier, disjoint
from the preimages of crowns and from the loci of AA steps and wheel center tokens. Each of its
sites has a neighborhood with only original occurrences and no repeated color in any palette. For
every open N ⊃ Z and every allowed tolerance, the clopen comparison b of the Synchronization
Lemma 33.5 can be chosen so that, apart from opposite spokes, both of the following hold.
1. A conflict between an edge of a carrier palette and any post-edge of the same distinct-color
pair requires the carrier site to be in N .
2. Edges of two tricolor carrier palettes with the same triple of colors cannot conflict.
Proof. 
Let Z consist of exterior sites carrying a pair for which their projection is an exceptional
end. Exceptional ends form closed dust disjoint from crowns by Lemma 33.3. Away from crown
projections the exterior sites are relatively closed, since the zero-depth edges of the collars belong
to the exterior. In a convergent sequence in Z we can pass to a subsequence with the same color

35 Sampling the carrier and comparing tiles 187
pair. Closed presence and compactness of tokens over compact regions then retain that pair
at the limit, so Z is closed. At an S point only the two endpoints of the inserted interval can
belong to Z. In its interior the remaining colors are contained in the pair K complementary to
the blocker in the physical palette, and K cannot participate in a joint by Lemma 33.1. Hence
every fiber on Z is finite. A continuum in Z projects to a point and must itself be a point. The
asserted neighborhood properties follow since these exterior sites avoid the closed fill regions and
corner disks.
For a pair of distinct colors in a carrier palette, use the special post-edge supplied by the
construction whenever it supplies one. Otherwise the site is exterior and the pair gives an exterior
live edge at its projection. The comparison depends only on the endpoint tokens, and a spoke
cannot also have an exterior realization since its wheel center token has no exterior occurrence.
Around each exceptional joint choose a neighborhood in the space of pairs of live edges of the
given color pair. For either end separately we can require that every exterior site projecting to
that end and carrying the specified pair lie in N . Otherwise, by properness and closed presence,
a sequence approaching the joint would yield a limiting exterior site outside N carrying that
pair, hence in Z. We can also exclude two such exterior sites having tricolor palettes with the
same triple of colors. Indeed, passing to a subsequence with fixed colors would give a live triple
at both ends of the limiting joint, contrary to Lemma 33.1. These limit arguments take place
away from crown projections. Use the union of the neighborhoods and their transposes as the
sanctuary. The Synchronization Lemma then gives both conclusions, since conflicts involving
special edges are already governed by the Post Rule 32.2.
Thus the carrier and Z are fixed before any sampling scale or tolerance is chosen. In Section 35
we will choose small patches around Z and then choose the comparison. Apart from opposite
spokes, a conflict with a fixed test edge will require a site in one of those patches, while matching
tricolor palettes will agree even inside the patches.
35 Sampling the carrier and comparing tiles
We sample the carrier of Section 34 to obtain a locally finite plane map. Consider an interface
between two colors running from one triple junction to another. We will show that any conflict
other than one between opposite spokes forces the entire interface into a small patch using at
most three colors. Thus if the third color changes from one end to the other, the interface
transmits comparisons with only the opposite-spoke exception. These interfaces will supply the
edges of the skeleton in Section 36.
Two tokens of one color may give different comparisons. We first draw interfaces that record
changes in the whole row of comparisons, even when the color stays the same. When we erase
these extra interfaces, we will still be able to follow the relevant comparisons through each change
of row.
35.1 Patches and stamps
Fix 0 < δ < 10
−5
. Choose coordinates on the carrier by a homeomorphism to the plane within δ
of its projection π. We identify sites with their coordinates, so |x − π(x)| < δ. We continue to
distinguish a site from its physical projection.
We prepare small patches in which to confine conflicts. We will also need comparisons with
firm tokens to stay fixed throughout each patch in Section 39. Cover the closed dust set Z of

188 The chromatic number of the plane
Lemma 34.3 by pairwise disjoint open patches P , locally finite in the plane, with the following
properties.
1. Both P and π(P ) have diameter less than δ.
2. The union of the palettes over P uses at most three colors, and no individual palette there
repeats a color.
3. For each color and each fixed firm post token of that color, all tokens of the color appearing
in P have the same comparison with the fixed token.
These conditions hold locally at each point of Z. Nearby entries are original occurrences with
no repeated color in a palette. In a bounded neighborhood only finitely many firm tokens
could compare near, by the diameter bound on components and local finiteness of crowns.
Comparison with each of them is clopen by Section 32.1. For each color present at the point,
take a neighborhood of its unique token on which all these bits are fixed. By closed presence all
nearby palettes lie in the union of these neighborhoods, taken within the respective colors. This
also excludes any new color.
To obtain the patches, exhaust Z by compact relatively clopen sets containing the intersections
of Z with successively larger closed balls. Partition each successive difference into finitely many
compact clopen pieces small enough for the local conditions. This family is locally finite. Around
each piece choose a sufficiently small open neighborhood, of width less than a third of its distance
from the remaining pieces when there are any. This gives the required patches. Inside each P
choose a closed subset F
P 
containing its piece in its interior.
Choose the symmetric clopen comparison b by Lemma 34.3 with tolerance δ, using the union
of the interiors of the F
P 
as the neighborhood of Z. Thus, except for opposite spokes, a conflict
of a carrier palette edge with any post-edge of the same distinct-color pair requires the carrier site
to lie in some F
P 
. For edges in two tricolor carrier palettes with the same three colors, the only
possible conflicts are between opposite spokes. By the Synchronization Lemma 33.5, b respects
the firm comparisons, and near tokens have all their positions at mutual distances at most 1 + δ.
Definition 35.1. The stamp of a post token s consists of its color i and its comparison row
(
b(s, t)
)
t a post token of color i
.
The light locus consists of carrier sites whose palette contains a witness of some AA step.
Symmetry makes b a comparison on stamps. The diagonal bit is one, as we can compare an
original occurrence with itself. Each stamp class is clopen. Indeed, restrict the first token to a
compact neighborhood in its color. By bounded range and the properness properties of positions
in Lemma 32.9, all second tokens that could compare near lie in a fixed compact set. On this set,
local constancy of b on the product and a finite subcover give a neighborhood of the first token
on which the entire row is unchanged. Outside the compact set the row is zero. In particular,
only finitely many stamps occur on a compact set of sites. Each wheel center token is alone in
its stamp class, since by Lemma 32.8 it compares near only with itself.
A token witnesses an AA step of its color when it gives different bits against the two endpoints.
Both endpoints are firm, so this test depends only on the stamp and gives the same answer for
every choice of b. In particular the light locus is fixed on the carrier as δ varies. It is closed.
Indeed, a witness compares near with one endpoint, so only finitely many steps are relevant
locally by bounded range and local finiteness of the pods. Now use closed presence and the
clopen witness tests. The locus misses the closed wheel center disks. All tokens appearing on
these disks occur at wheel vertices and hence are protected by Lemma 32.5.

35 Sampling the carrier and comparing tiles 189
35.2 An ordinary map of stamps
In an ordinary map the stamp is single and locally constant off an embedded interface network.
Each open interface arc carries its two distinct incident stamps, and the only junctions are triple
junctions carrying three distinct incident stamps. We allow circle components. Our networks are
locally finite in the plane, meaning that compact sets meet only finitely many edges and vertices.
Locally the arcs and stars are ordinary arcs and stars up to homeomorphism, so the usual plane
map operations apply [28, pp. 71–80].
We give witness stamps priority on the light locus. By the AA Rule this will force each color
region meeting the locus to have neighbors of at most two colors. No such region will supply a
vertex of the skeleton.
Lemma 35.2 (Sampling). There exists a locally finite ordinary map of stamps with the following
properties.
1. At every point x all incident stamps occur together in the carrier palette at some common
site y with |x − y| < δ and with y ∈ F
P 
⇒ x ∈ P for every patch. We call any such site an
authenticator of x. We may impose the same closeness in any fixed compatible reference
metric on the carrier.
2. Near the wheel center disks the map reproduces the carrier stamps exactly, with y = x.
Center stamps occur nowhere else.
3. At a point of the light locus every sampled stamp witnesses an AA step.
Proof. 
Away from the wheel centers we will assign one stamp to the cell around each vertex of
a triangulation. To allow a witness choice anywhere in a cell, we will fit the three whole cells
meeting in each triangle into a neighborhood with a common authenticator.
First preserve a thin closed neighborhood of each wheel center disk, inside the ordinary map
charts of Section 34 and away from the light locus. We can choose these neighborhoods disjoint
and locally finite. The frontier of the union of the disks is a one-manifold. At its junctions take
small disjoint closed chart neighborhoods, each cutting the outgoing interface once. Connect
them by thin strips along the intervening frontier arcs. The outer boundaries of these collars
cross interfaces cleanly at isolated points away from junctions.
For each carrier site y choose an open neighborhood U
y 
on which all carrier stamps belong to
the palette of stamps at y. This is possible by local finiteness of stamps and closed presence.
Shrink U
y 
so that y is an allowed authenticator throughout U
y
, in particular taking U
y 
⊂ P
when y ∈ F
P 
.
On the remaining surface take a locally finite triangulation with boundary a subcomplex,
using the surface triangulation theorem [19, Theorem A and Fact 2]. Subdivide sufficiently
finely that for each triangle the union of the closed stars of its vertices lies in some U
y
. Require
also that no triangle meeting the boundary meet the light locus, that no boundary vertex be a
crossing and that each boundary edge contain at most one crossing.
These are local fineness conditions. For example, take an open refinement U of the cover by
the U
y 
restricted to the remaining surface, in which no member meets both the boundary and
the light locus, and each member meets at most one boundary crossing. Using balls relative to
this surface, the function
r(x) = sup{s ∈ (0, 1] : B(x, s) ⊂ U for some U ∈ U}
is positive and 1-Lipschitz. Require each closed triangle to have diameter less than r(x)/10 at
every point x of the triangle. At any vertex z of such a triangle we have r(z) ≤ 1.1r(x). Thus the

190 The chromatic number of the plane
union of the three closed stars lies in B(x, r(x)/2). Subdivide each original triangle finely enough
on its compact closure. Match subdivisions on common edges by inserting the extra division
points and coning each affected small triangle from an interior point. This cannot increase the
diameters. The inequalities are strict and each boundary vertex has only finitely many incident
triangles, so we may move these vertices slightly in disjoint boundary charts to avoid crossings.
Divide each triangle into three closed regions by arcs from an interior point to division points
on its three edges, one region at each vertex. Use common division points across edges and put
the division point at the crossing on any boundary edge containing one. The regions at a given
vertex form its closed dual cell. If the cell meets the light locus, choose a witness stamp at one
point of that intersection. Otherwise choose a stamp from the carrier palette at the vertex. Give
each point all stamps of its incident cells.
At any point of a triangle the incident cells belong to vertices of that triangle. All these cells
therefore lie in a single U
y
. Thus one site authenticates all the choices, even if made at different
light points. At a light point every incident cell made a witness choice, possibly elsewhere in the
cell.
Every triangle incident to a boundary vertex misses the light locus. Thus the boundary cells
used the vertex palettes, which there are singletons. Our placement of division points gives
exactly the preserved boundary data. Within a triangle the three regions give a triple junction if
all stamps differ, an ordinary arc if two agree, and no interface if all agree. These local maps
fit across edges and across the preserved boundaries. No center stamp was available on the
remaining surface.
In particular, at any point of the sampled map we can represent all incident stamps simultane-
ously by tokens of one carrier palette. Every pair of distinct stamps there thus gives a post-edge
by Proposition 34.2.
35.3 Color regions and comparisons
Erase interfaces between stamps of the same color. Where a junction used just two colors, the
two remaining arms now form an ordinary arc. Each remaining junction has three colors. A tile
is the closure of a component off this color network. It has a single color but may carry several
stamps. At each point it carries all sampled stamps of its color there. In particular a wheel
center disk is a tile carrying just its center stamp. Distinct tiles of one color cannot meet, since
each incident color has only one local sector. Call a tile heavy if its neighbors along the boundary
have at least three different colors.
Lemma 35.3 (Tile comparisons). A tile carrying a stamp that witnesses an AA step has a
single stamp and meets none of the three companion colors of that step. Heavy tiles are therefore
witness-free and disjoint from the light locus. Comparison against a fixed stamp of a heavy tile
is constant on any tile of the same color. In particular, two heavy tiles of that color have a
well-defined comparison. All stamps within any one tile compare near, and the tile has diameter
at most 1 + 5δ.
Proof. The stamps of a tile are connected by steps between co-occurring stamps. Indeed, cover
a path in the open region by a finite chain of ordinary map charts centered on the path and
contained in that region. In each chart all incident stamps occur together at its center, and
consecutive charts share a stamp. Each boundary stamp of the tile color also occurs in an
incident sector of the tile. Distinct co-occurring stamps of the same color come from an AA step
by authentication and the palette rules of Proposition 34.2.

35 Sampling the carrier and comparing tiles 191
k k
i
1 
i
2
j
pure
k ℓ
i
1 
i
2
j
through
Figure 26: Two schematic ij bands. Erasing the dashed interface between stamps i
1
, i
2 
of color i leaves
a single band in each case. The red dot marks a stamp change with companion j and ceases to be a
junction in the color network. The third colors at the ends determine the type of the band, with ℓ̸ = k on
the right.
If a stamp witnesses an AA step, every representative does. By the AA Rule (Corollary 32.4)
no such representative can be an endpoint of any AA step. Thus the tile has only that stamp.
At any contact with another color, authentication gives a post-edge to that color, so the AA
Rule excludes all three companions. Among six colors only two other neighbor colors remain.
This proves the heavy tile assertion by the sampling condition on the light locus.
Against any witness-free stamp, a comparison cannot change across an AA step. This gives
the stated constancy and, by symmetry, comparison between heavy tiles. A tile with several
stamps is itself witness-free, so all comparisons within it equal the diagonal bit, which is near.
For a single stamp the same conclusion is immediate.
Finally, if y authenticates x, then |x − π(y)| < 2δ. For two near stamps, the corresponding
projections are positions of near tokens. Thus the distance between the sampled points is at
most 2δ + (1 + δ) + 2δ = 1 + 5δ.
Every tile now has finite complexity by local finiteness. Each uninterrupted interface keeps
the same tile on either side and hence has the same diameter bound. In particular no interface
escapes to infinity. Besides circles, we obtain bands, the closed interfaces from junction to
junction. The two ends are distinct, since a junction has just one arm for a given pair. A band
is pure if the triples of colors at its ends agree and through otherwise. Both tiles incident to a
through band are heavy. Each meets the other and also the two distinct third colors at the ends.
Comparisons along a band require no assumption that the endpoints of the fixed post-edge
are witness-free. At a change of stamp on one side, the color on the other side is a companion of
the step. This rules out a witness to that particular step at the corresponding endpoint.
Lemma 35.4 (Constancy along a band). Fix a post-edge of distinct colors i, j. Along any band
of these colors each of the two comparison bits with the corresponding endpoint of the fixed edge
is constant, including all choices of stamp at a change.
Proof. At a change of the i stamp, the two stamps of color i occur together with the j stamp. By
authentication they come from an AA step with j a companion, as in Figure 26. The i endpoint
of the fixed post-edge has an edge to color j, so the AA Rule prevents it from witnessing this
step. Its bit is unchanged. The argument for j is identical.
A band of colors i, j has a conflict with a post-edge of this pair if the two comparison bits in
Lemma 35.4 differ. By that lemma it suffices to test one point of the band, using any one stamp
of each of the two colors at that point.
Lemma 35.5 (Through immunity). A through band has no conflict with any post-edge of its
color pair except for the prescribed conflicts between opposite spokes. More precisely, if a band
without a center tile has a conflict, the entire band and all its authenticators lie in one patch P .

192 The chromatic number of the plane
Proof. A band on a wheel center tile is an actual spoke, so the Post Rule (Lemma 32.2) applies.
Otherwise fix an edge giving a conflict. By Lemma 35.4 the conflict holds along the entire band.
Every authenticator supplies a carrier edge with the same conflict. The opposite-spoke exception
is impossible, since a center stamp occurs only on the corresponding center disk. Thus each
authenticator lies in some F
P 
and its sampled point in P . The patches are disjoint and open, so
connectedness puts the band in one patch, necessarily also containing every authenticator. Only
three colors are available there. Both ends use all three, so the band is pure.
35.4 Bands at wheel centers
Lemma 35.6 (Spokes). At each wheel center the tiles across its spokes are pairwise distinct.
Every band incident to a junction on the center tile is through, including the spokes themselves.
Proof. By the cyclic order of labels in Section 34.2, the labels immediately before and after any
spoke differ. Thus each spoke is through. Index the rows and columns of a matrix by the spokes
of one fixed exterior label. Its entries compare the corresponding exterior tiles, which are heavy
but not yet known to be distinct. The center compares near with itself, so the Post Rule gives a
matrix of ones except for zeros precisely at opposite spokes. Each spoke has a unique opposite
and the rows are distinct. Equal tiles would give equal rows. Tiles of different labels are already
distinct.
Consider the remaining band of colors i, j at a center junction, and suppose its other end
also has the center color a. Compare the ai spoke at the first end with the authenticated ai
edge at the second. The i comparison is near because both stamps lie on one tile. If the a token
differed from this center, Reach would give far, hence a conflict. The Post Rule would require the
opposite spoke, which uses this very center. Thus the other end also uses the same center. The
same two exterior tiles would then be consecutive twice in a cyclic list of at least three distinct
neighbors. This is impossible.
35.5 Systems of pure bands
A system is a connected component of the graph of all junctions with only the pure bands
retained. We include the bands themselves in the system. All its junctions have the same triple
of colors. A center system, one containing a junction on a wheel center tile, consists of that
junction alone by Lemma 35.6.
Lemma 35.7 (Pure bound). In any system, all stamps of any one color compare near with one
another. The set of physical projections of all authenticators of points of the system has diameter
at most 1 + δ. The system itself has diameter at most 1 + 5δ and is finite.
Proof. For a center system there is just one junction. Each color has one stamp there, and any
two representatives of one stamp compare near because their rows agree and the diagonal bit is
one.
For a noncenter system we first prove nearness at junctions. Compare the matching stamps
at two junctions. The three bits agree, since edges of the same pair in the two authenticated
triples cannot conflict by the Dust Conflict Rule. Fix the first junction and move the second
across a pure band. The bits for the pair on the band do not change by Lemma 35.4, using the
corresponding post-edge at the fixed junction. Since the system is connected, the common bit
everywhere equals its value one at the fixed junction.
Now take stamps of a common color i at any two points of the system. Each stamp belongs
to a tile meeting both other colors of the triple at a junction of the system. By Lemma 35.3

36 The skeleton of the sampled map 193
neither stamp can witness a step with either color as companion. Keeping one stamp fixed, we
may therefore move the other along its band to a junction without changing the comparison,
even across a change of i stamp. Move the first to a junction in the same way. This reduces the
comparison to the case just proved.
Any two points of the system share a color, since each carries at least two colors of the same
triple. At any two authenticators, representatives of the stamps of this color have the respective
projections as positions. The near bound gives distance at most 1 + δ between those projections.
Adding the two errors of at most 2δ gives the bound on the system, and local finiteness gives
finiteness.
In Section 36 we will compare a through band with two boundary tiles of a face. These tiles
may occur at different junctions of its system. We need one bit that works at all the junctions.
Lemma 35.8 (Through band versus system). At any one point of a through band of colors i, j,
choose one stamp of each of these two colors. In a noncenter system whose triple contains i, j,
compare these stamps with the corresponding stamps at each junction. The two bits are equal
and have the same value throughout the system.
Proof. At each junction the bits agree by Lemma 35.5, since its authenticated edge cannot be an
opposite spoke. When we pass from one junction to another along a pure band, at least one of
i, j occurs on the band. Its tile stays the same, and comparison with the corresponding heavy
tile on the through band is constant by Lemma 35.3. Hence the common bit stays fixed.
36 The skeleton of the sampled map
We want a connected plane map in which each edge crosses a through band and its comparison
extends to an entire face. Twice we will pass to an infinite component. We do this first in the
color network to obtain disk faces in which to draw the dual. We then delete the dual edges
crossing pure bands. The systems of Section 35 control the sizes of the faces opened up by these
deletions, but the remaining graph may be disconnected. Its infinite component will be our
skeleton. We keep the same plane coordinates on the carrier and put D = 1 + 5δ < 2.
36.1 Passing to an infinite component
We use local finiteness in the plane, so that compact sets meet only finitely many edges and
vertices. As before we allow circle components, which we may subdivide. By a polygon we mean
an open disk with a finite boundary walk. The attaching map from the boundary of the abstract
polygon can repeat vertices or edges.
Lemma 36.1 (Trunk). Let a locally finite plane graph have all its open faces of diameter at
most d < ∞. It has a unique infinite component, called its trunk. The faces of the trunk alone
are polygons of diameter at most d. Each is obtained by filling the holes of a face of the original
graph, keeping its outer boundary walk.
Proof. Consider a bounded face U . One graph component supplies its outer boundary walk.
Keeping only this component gives a polygon containing U , with that walk as boundary. The
holes filled in this operation can include slits or isolated points. Each inner boundary belongs to
a separate bounded component.
To see these assertions, take a finite subgraph containing all vertices and whole edges meeting
a bounded neighborhood of the closed convex hull of U . For each component of the full graph

194 The chromatic number of the plane
represented there, connect its pieces by finitely many paths in that component. This finite graph
records both the entire boundary of U and which pieces of it are connected in the full graph.
The assertions for the finite graph follow from the boundary walks of a connected plane graph
and the nesting of its components. The filled polygon lies in the convex hull of the outer walk,
hence in the region where the finite graph contains the whole original graph. In particular the
filling does not increase the diameter.
An infinite component must supply the outer walk of every face incident to it. Looking at a
local incidence of each of its own faces therefore identifies that face with one of the filled polygons
just described. A second infinite component would be trapped in such a bounded face, which is
impossible by local finiteness.
For existence, surround any finite component by the outer contour of a sufficiently small
regular neighborhood. The contour lies in one face of the full graph. Hence the component it
encloses has diameter at most d, and the outer walk of that face belongs to a strictly enclosing
component. If all components were finite we could iterate this construction indefinitely. The
enclosing components would all meet a fixed compact ball about a point of the first component,
by the common diameter bound. This contradicts local finiteness.
36.2 The two stages of the construction
Apply Lemma 36.1 to the color network, using the tile diameter bound D from Lemma 35.3. In
the plane dual M of its trunk, a vertex represents the original tile whose open region gave the
corresponding filled polygon. Each dual edge crosses a band, and each junction gives a triangular
face with three distinct tile colors in the cyclic order at the junction.
Choose one crossing point in the interior of each band, using the same point on the two
corresponding sides of the abstract polygons. We place each dual vertex in the original open tile
and keep each arm in that tile until it reaches the crossing. Indeed, in the abstract polygon a
sufficiently thin collar of the boundary avoids all the components removed in the filling. Take
a boundary interval containing all the chosen points in its relative interior. In a disk-like strip
along this interval in the collar we can draw the dual vertex and its star, with disjoint arms
except at that vertex. Each dual edge then crosses its band just once.
In each abstract polygon these arms divide the disk into sectors, one for each corner. At a
junction the three corresponding sectors belong to distinct polygons, since their colors differ.
Gluing them along the three half-bands from the junction to the crossing points gives a disk
bounded by three dual edges. This argument works with boundary walks that repeat vertices,
since it uses the individual corners of the abstract polygons. Each closed dual triangle lies in the
union of the three closed filled polygons incident to its junction. Thus every point of the triangle
is within D of that junction. The dual is locally finite by this bound and local finiteness of the
original network.
Keep all vertices of M and precisely the edges crossing through bands. Call the resulting
graph the through graph. Its open faces correspond bijectively to the systems in the first trunk.
Indeed, one passes from one open triangle to the next across a deleted edge exactly when their
junctions are joined by a pure band. Since every vertex of M remains, these are all the ways of
joining the open triangles. Each such system is a whole system of the original network, as the
connecting bands lie in the same component.
In the proof of Seed Survival we will need to move a loop in a through-graph face onto its
system while avoiding all vertices of M . In fact each open face deformation retracts onto its
system, as illustrated in Figure 27.

36 The skeleton of the sampled map 195
i 
j
k
k
i 
j
k
k
Figure 27: Two triangles of M over the color network. The two vertices labeled k represent distinct tiles
in this example. The dashed dual edge crosses the pure band between the red junctions. If the four outer
edges cross through bands, deleting the dashed edge gives the shaded open face on the right. The red
band and its endpoints form the system onto which this face retracts.
Use a barycentric subdivision of M with the junctions as face centers, the crossings as edge
centers, and the portions of bands as the arcs joining these centers. Indeed, the three half-bands
in each dual triangle cut it into the three corner sectors just described. Join the junction to the
corresponding dual vertex within each sector to obtain the six small triangles. This subdivision
agrees across shared sides even when the dual has parallel edges. On each small triangle set the
barycentric coordinates of the original vertices and retained edge centers to zero, renormalizing
the remaining coordinates to sum to one. The denominator is positive precisely off the through
graph. These projections agree along common sides. Straight-line interpolation in the small
triangles gives the retraction, whose image consists of the junctions and the bands through the
deleted edge centers.
By the Pure Bound (Lemma 35.7) each system has diameter at most D. Every point of its
face is within D of a junction of the system, so the face has diameter at most 3D. We can now
apply Lemma 36.1 a second time.
Definition 36.2. The skeleton is the trunk of the through graph. Its vertices have as labels the
colors of their tiles. The defining system of a skeleton face is the system of the through-graph
face from which it was obtained by filling.
Other systems may lie inside the holes filled at this stage. The defining system controls the
outer boundary walk.
Proposition 36.3. The skeleton is an infinite connected locally finite plane map with polygonal
faces of diameter at most 3D < 6. Adjacent vertices have different labels. Each face uses two
or three labels on its boundary, all in the triple of its defining system. Every boundary vertex
represents a tile participating at some junction of that system.
A wheel center tile retained as a vertex has its entire star. Its edges correspond to its spokes,
its neighbors are distinct and none is a center. Each consecutive pair of spoke edges lies in a
triangular face at the center.
Proof. The boundary walk retained in the filling runs along sides of triangles of the defining
system. This proves the assertion about the labels and the tiles, since each such triangle has
the system’s triple and the two ends of any edge have different colors. At a wheel center every
boundary band is a spoke, and every band at one of its junctions is through, by Lemma 35.6.
Thus each incident triangle has all three sides in the through graph. If even one side belongs
to the skeleton, all three belong to it, so the triangle itself survives as a face. In particular a

196 The chromatic number of the plane
retained center keeps its entire star. Its neighboring tiles are distinct by the same lemma, and
wheel center disks have no mutual contacts by Section 34.
Every point of the skeleton belongs to a closed heavy tile. Indeed, by our choice of the dual
embedding each half of a through edge lies in such a tile, including the crossing point, and
every vertex of the trunk is incident to an edge. Hence the skeleton misses the light locus by
Lemma 35.3. Each connected component of that locus is contained in one open face, so has
diameter at most 3D in these coordinates and projected diameter at most 3D + 2δ < 7. The
carrier, its light locus and the projection are fixed as we vary the sample. Letting δ tend to zero
therefore gives the projected diameter bound 3.
In the case without a wheel-5, Section 40 will use a fixed skeleton to partition subsets of the
light locus into bounded pieces while varying the comparison on the carrier. In the presence of a
wheel-5 we will choose one sufficiently fine sample retaining a prescribed center, as justified in
Section 36.5.
36.3 Comparison between an edge and a face
For vertices v, w of the same label write B(v, w) for the near bit between their tiles. By heaviness
it is independent of the chosen stamps. The matrix B on each label is symmetric and reflexive.
If B(v, w) = 1, stamps at the embedded vertex points give |v − w| ≤ D < 2 by the same estimate
as in Lemma 35.3. A center is near only itself among vertices of its label, by Reach (Lemma 32.8)
and the exact sampling of the center disk.
The following rule compares an edge with two corners of a face. The corners need not be
adjacent and may come from different triangles of M .
Lemma 36.4 (Edge–Face Rule). Let v
i
v
j 
be any skeleton edge with labels i, j. In any face whose
boundary uses both labels, choose arbitrary occurrences w
i
, w
j 
of vertices of these labels. Then
B(v
i
, w
i
) = B(v
j 
, w
j 
)
with one convention for comparing two incidences at the same center. Use zero there if the spoke
of the edge and the spoke of the face for the pair i, j are opposite. This convention leaves the
vertex bit B(v, v) = 1 unchanged. The same rule holds for two edges with the same label pair.
Proof. In a face at a center the two chosen vertices are joined by an edge, since this face is a
triangle. Compare stamps on the two through bands for the pair i, j. By authentication and
Through Immunity (Lemma 35.5) their bits agree except for opposite spokes. In that case one
spoke is an arc and one a jump of the same wheel. The bits are one at the common center and
zero at the other ends, so the convention gives equality.
Any other face has a noncenter defining system. Indeed, a center junction gives a singleton
system. If it defines a skeleton face, a side of its triangle lies on the retained boundary walk, so
the whole triangle survives by Proposition 36.3. For the noncenter system take a junction for
each of the two chosen boundary tiles, using the same proposition. The through band of v
i
v
j
compares with a common bit across the two labels and throughout the system by Lemma 35.8.
We may use the stamp at either chosen junction for the corresponding comparison, by heaviness
of the comparing endpoint. This proves the formula even when w
i
, w
j 
occur at different junctions.
For the two-edge version take either face incident to the second edge and use its endpoints.

36 The skeleton of the sampled map 197
36.4 Protection around a five-cycle
Suppose a wheel-5 has a center vertex a in the skeleton. Denote its label also by a, and write the
other five labels in the cyclic order 01234 of the wheel. Relative to this wheel, call a triple good
if it consists of a and two consecutive labels of the cycle, or if it consists of three cycle labels
that do not form a consecutive string. All other triples are bad.
Lemma 36.5 (Shield Rule). If v is a neighbor of a and B(v, w) = 1, every tricolor face incident
to w has a good triple.
Proof. If the face uses label a, compare it with the edge av by Lemma 36.4. The comparison
with v is one, as v is not a center. Hence the face contains the center a itself. Its other two labels
are consecutive.
Suppose now that the face has a bad triple avoiding a, say 234 after rotation. The common
label of v, w is one of 2, 3, 4.
First let av be an arc spoke. Choose a junction of the defining system at which the tile of
w participates. The three labels of the face exhaust the triple of the system. Authenticate the
junction, and let y be the projection of the authenticating site. By Proposition 34.2, y is outside
the interior of the wheel body K and has the exposed legal triple 234. The authenticated token
for w compares near to the firm exterior token on the arc for v. The point y is a position of
the former token, and the entire arc consists of positions of the latter. By Reach, |y − p| ≤ 1
for every point p on this arc. The midpoint of two distinct such points lies in K by convexity
(Proposition 30.1). By strict convexity of the Euclidean unit disk about y, this midpoint is at
distance less than one from y, contradicting the Neighbor Test (Lemma 31.7).
If av is a jump spoke, at least one of the two adjacent spokes has another label in 234,
since these form a consecutive string. Write it as au. It is an arc spoke and there is an edge
vu. Compare this edge to the face. Neither endpoint is a center, so the Edge–Face Rule
gives B(u, w
′
) = 1 for a vertex w
′ 
of the matching label in the face. This is the arc case just
excluded.
36.5 Survival of a specified wheel
The two passages to an infinite component could in principle discard a center. To use the Shield
Rule we need one specified wheel-5 to remain. The diameter bounds on tiles and systems give
this for either type of wheel because its center disk projects onto the whole wheel body.
Lemma 36.6 (Seed Survival). For any fixed wheel, all sufficiently small choices of δ in the
sampling construction retain its center as a skeleton vertex.
Proof. Write K for its body and A for its closed center tile in carrier coordinates. If the
center is lost, we first construct a loop C disjoint from A, winding nontrivially about it, with
diam C ≤ 1 + 5δ. In the first case below, one constant sampled color occurs throughout the loop.
In the second case each point of the loop carries at least two distinct sampled colors.
If the component of the color network carrying ∂A is finite, take the outer contour of a small
regular neighborhood of that component. It surrounds A and lies in a single open color region.
Its label and diameter have the required properties.
Otherwise the center gives a dual vertex. If it is lost in the second passage to a trunk, take
the outer contour of a small regular neighborhood of its finite through-graph component. This
contour lies in one open face of the through graph. The face bound 3D is too large for our
purpose. Deform the contour to the system of that face by the retraction of Section 36.2. The

198 The chromatic number of the plane
homotopy avoids the center vertex, preserving the nonzero winding there. Hence the system is
not a singleton. It misses the entire center tile, since all junctions on its boundary are singleton
systems and all its boundary bands are through. The deformed loop therefore has the same
nonzero winding throughout the connected disk A. The Pure Bound controls its diameter, and
every point of the loop lies on a band or at a junction, so carries at least two colors.
In either case A lies in the convex hull of C, since the winding is zero outside that hull. We
show that the loop must approach every wheel arc. Fix a point x in the interior of an arc centered
at p and set n = x − p, a unit vector. Choose q ∈ C maximizing n · q. As A projects onto K and
the projection moves points by less than δ, both x and p are within δ of the convex hull of C.
This hull has the diameter of C, so
n · (q − p) ≥ 1 − δ, |q − p| ≤ 1 + 6δ.
Consequently
|q − x|
2 
= |q − p|
2 
+ 1 − 2n · (q − p) ≤ 14δ + 36δ
2
.
Fix two physical test points independently of δ. Take them in the interiors of two arcs with
different exterior labels, where the physical palette is just the arc pair and there is no contact
with another shape. Regular readings of the pair are dense on the arc by Lemma 28.3, and the
other shapes meet it in only finitely many points by local finiteness and Lemma 31.5.
Over either test point x, the collar construction of Section 34.1 allows only the center token
and the exterior arc token. For all carrier sites projecting sufficiently close to x, every token
other than the center therefore has the arc label. Indeed, otherwise properness and compactness
over bounded regions would give a limiting site and token over x, present by closedness. The
center token is isolated among post tokens by Reach and clopen comparison with that fixed
firm token, so the limit could not be the center token either. This gives a neighborhood of each
physical test point independent of the sampling scale.
For each test point x, take the corresponding q on the loop. By Lemma 35.2, any authenticator
y of q satisfies
|π(y) − x| ≤ 2δ + 
√
14δ + 36δ
2
.
For sufficiently small δ both projections therefore fall in the respective neighborhoods. No
sampled stamp at either q can be the center stamp, since C misses A. Thus each of these two
points on the loop has only its prescribed exterior color. The colors differ, ruling out a single
color throughout the loop in the first case. Either point rules out the second case, which requires
at least two colors everywhere.

199
Part VI
The obstruction from two holes
Assume there is no wheel-5. We will choose a split of the colors into triples T and T 
c 
that admits
two widely separated holes for T . A hole need not be free of T . Each post token of a color in T
with a position in the closure of the hole must belong to a small family isolated by the post-edge
relation from the remaining post tokens of colors in T .
A wheel-3 or, in the absence of wheels, a double root gives us a local construction. If neither
occurs, we will find holes by measuring circulation on the skeleton. In all three cases we can start
a loop around each hole on the side associated with T 
c
. We will then pass to enclosing loops,
alternating sides. The same calculation on products of walks that forces nonzero circulation will
help control the winding of these loops and rule out their accumulation.
37 Pockets and holes at wheels and double roots
Fix a triple T of colors and call a post token of a color in T a T -token. We first specify what it
means to isolate a family of these tokens.
Definition 37.1. A pocket for T is a compact clopen set of T -tokens such that the union of
their positions has diameter at most 10 and no post-edge joins a token in the set to a T -token
outside it. A position is dangerous for T if it is a position of some T -token belonging to no
pocket. Write F
T 
for the set of dangerous positions.
The tokens belonging to no pocket form a closed subset of the T -tokens. By the topology of
post tokens (Lemma 32.9), the position relation is closed and the tokens with a position in a
fixed compact set form a compact set. Consequently F
T 
is closed. We will also use the fact that
a closed set of tokens with bounded positions is compact.
Definition 37.2. A hole for T is a bounded open Jordan disk H of diameter at most 10, with
H ∩ F
T 
= ∅, equipped with a continuous map
g : R
2 
\ H −→ S
1
of degree one around H. We require some ϵ > 0 such that g(p) = −g(q) implies |p − q| ≥ 1 + ϵ
throughout the closed exterior.
The separation condition will allow us to compare angles at points slightly more than one
apart in Section 40. In this section we take g(p) = (p − x)/|p − x| for a point x ∈ H. Thus it
suffices to give H a continuous positive radius about x such that the radii in opposite directions
always sum to more than one.
At both wheels and double roots we use a triangle of special post-edges, with one firm token
of each color in T . We test each T -token against the vertex of its color. The near responses will
give a pocket, after taking a union of tests in the wheel case. We then need distance bounds only
for tokens that respond far.
37.1 A pocket from the spokes of a wheel
For a wheel-3, call the choice of T rich if it consists of the center color and any two of the three
labels of the wheel.

200 The chromatic number of the plane
Proposition 37.3. At any wheel-3 and for every rich choice of T , there is a pocket containing
the center token and both endpoints of every spoke with colors in T . Membership in this pocket
is determined by comparisons with finitely many firm post tokens. There is a round hole for T
of radius 0.7 centered at a vertex of the wheel. Consequently, if there is a wheel, some fixed T
admits two such holes arbitrarily far apart.
Proof. At a vertex x whose label is one of the two chosen labels, take the jump spoke and the
incident arc spoke of the other chosen label. They form a triangle of special edges with the
exterior edge between the two noncenter tokens. Indeed, at the crown the narrow pair together
with either wide color is a legal triple (Section 28). All three tokens occur at x.
Test a T -token by its near bit against the token of its color in this triangle. The tokens of
the triangle are firm, so the near responses form a clopen set. By Reach (Lemma 32.8) all their
positions are within one of x. Along a post-edge in T joining distinct colors, the test gives equal
bits at its ends except possibly on a spoke of this very wheel, by the Post Rule (Lemma 32.2).
Along an AA step we have equality because wheel-vertex tokens are protected (Lemma 32.5).
Take the union of the near responses over all such triangles on the wheel. Every jump spoke
in T occurs in one of the triangles, since the adjacent labels in knot order are the two other
labels. Each arc spoke in T also occurs in one, since its two ends have those two other labels.
Thus the union contains both endpoints of every exceptional spoke, by reflexivity of the near bit.
Membership is therefore preserved along all post-edges within T . The union is clopen and its
positions have diameter at most 3, since the wheel has diameter one. This proves the pocket
assertion.
Fix any one of the testing vertices x. We claim that
dist(x, F
T 
) ≥ 
√
3 − 1.
A T -token outside every pocket responds far at x. Its exterior occurrences are thus at distance
at least one from x. If the token centers a wheel, this is a different wheel, and the same bound
holds at all its vertices. If it fills a pod, both options R, E for that fill respond far by protection
of the testing token, giving the bound at all three pod vertices. In both cases x lies outside the
interior of the shape by Lemma 31.5. The Spindle Test (Lemma 32.7) gives the claimed bound
throughout the shape.
Since 0.7 < 
√
3 − 1, the closed disk of radius 0.7 avoids F
T 
. Opposite radial directions in its
closed exterior give distance at least 1.4. Wheel recurrence (Lemma 31.8) preserves the label
cycle and hence the rich choice, giving the last assertion.
37.2 The virtual triangle at a double root
Assume now that there are no wheels. At a double root x use the notation of Section 32, with
narrow colors A, B and wide colors C, D. Name the two pods at x by their center colors, calling
them the A-pod and the B-pod. Thus the exchange in color A is on the B-pod. We take
T = {A, B, C}.
Proposition 37.4. In the absence of wheels, each such double root x lies in a hole for T with
angular function given by radial direction from x. If there is a double root, two holes for the
same triple can be taken arbitrarily far apart.
Proof. Write the two exchanges at x as follows.
Pod Fill color Erased root token R Ear token E
B-pod A s
A 
t
A
A-pod 
B s
B 
t
B

37 Pockets and holes at wheels and double roots 201
Thus s
A 
is the center token of the A-pod and t
A 
fills the B-pod, with the symmetric convention
for color B. Our testing tokens are t
A
, t
B 
and the C-token t
C 
at x. They form a triangle of
special edges. The virtual edge joins t
A
, t
B 
, and an ear jump joins each to t
C 
, since in each pod
the C-arc connects the relevant ear to x. All three tokens have position x, as both pods have
type I and use E for the fill.
Again test each T -token against the testing token of its own color. The Post Rule gives
agreement along every distinct-color post-edge within T . Each of the ear tokens t
A
, t
B 
has
pre-edges to three distinct colors, via the two ear jumps and the arc to the center token. Thus
neither can witness an AA step, by the AA Rule (Corollary 32.4). The wide token t
C 
is protected
by Lemma 32.5. This gives agreement along AA steps as well. The near responses form a clopen
set with positions within one of x by Reach, hence a pocket. In particular every T -token outside
all pockets responds far. For color C, protection of the wide token t
C 
gives the same estimate as
in Proposition 37.3, namely distance at least h = 
√
3 − 1 from x for all positions of these tokens.
The two narrow colors. We analyze A, the argument for B being symmetric. The testing
token t
A 
has x only as a fill position. A far response to t
A 
therefore gives no direct lower bound
on distance from x. But the erased token s
A 
has an original occurrence at x, and we can still
compare with it because it is firm.
Write Q for the partner of the A-pod and y for the root of Q. This partner has center color B
and fill color A. Fix an A-token w outside every pocket for T . We will show that every position
of w at distance less than h from x lies in the closed unit disk about y and outside the open unit
disk about the foot of the B-pod. Together these constraints will give the required sum of radii
on opposite rays.
We first prove two assertions.
(i) If w is near to s
A
, then w is E of Q and has position y.
(ii) Every fill position of w is at distance at least h from x.
For (i), first observe that w has an incident post-edge within T . Otherwise it has a compact
clopen neighborhood of T -tokens with no such incident edge. Indeed the set with an incident
edge is closed by properness, and the token space is locally compact and zero-dimensional. We
may also require the positions in the neighborhood to have collective diameter less than 10, since
the positions of w have diameter at most one and the position sets are upper semicontinuous by
Lemma 32.9. This would give a pocket containing w.
Consequently w has a pre-edge to one of B, C, D. An exterior edge already gives a neighbor
in B or C, and at a virtual edge or AA step the endpoint has pre-neighbors of three different
colors among the five other colors. If w is near to s
A
, it witnesses the exchange in A at x, since
it responds far to t
A
. Apply the Exchange Lemma (Lemma 32.3) to the pre-edge. The first
alternative gives an erased center, impossible for a post token. The second identifies w with E of
Q. This token fills Q by the type-I rule, proving (i).
For (ii), suppose that w fills a pod P . We show that if either fill option of P is near to s
A
,
then P = Q.
• If w itself is near, it is a witness as in (i), so by protection it cannot be a post R token.
Thus w is E of P . Its two ear jumps and its arc edge taken at an ear supply three neighbor
colors, including one of B, C, D. The second alternative of the Exchange Lemma locates
this edge on Q. Since an ear belongs to only one shape, P = Q.
• 
If w is far but the other option is near, s
A 
witnesses the exchange on P . Of its pre-edges
at x to three different colors, at least one goes to a companion for this exchange. At a root

202 The chromatic number of the plane
the second alternative of the Exchange Lemma is impossible, since it requires an ear jump
or an edge on the ear-to-ear arc. Thus s
A 
centers the partner of P . Confinement of the
center token to its pod identifies that partner with the A-pod at x, so again P = Q.
The type-I chamber inequalities of Lemma 31.1 give distance at least one from x throughout Q.
In the remaining case both options are far, so all three vertices of P are at distance at least one
from x. As x is not interior to P , the Spindle Test proves (ii).
Opposite rays. Set L
A 
= |x − y| − 1 and define L
B 
in the same way for the B-pod. The
foot construction in Lemma 31.3 gives 0 < L
A
, L
B 
< h. Suppose that p is a position of w with
r = |p − x| < h. By (ii) it is an exterior occurrence. Thus w is near to s
A 
by the original
occurrences at p, x. By (i), p and y are positions of the same post token w, so |p − y| ≤ 1 by
Lemma 32.9. It follows that
r > L
A
, r ≥ 1 − L
B 
. (29)
Indeed r ≥ L
A 
by the triangle inequality, and equality would place p at the foot of the A-pod on
the segment xy, where the center color A has no exterior occurrence. For the second bound use
that w is far from t
A
, which has an exterior occurrence at the foot of the B-pod at distance L
B
from x.
Thus every point of F
T 
is a positive distance from x, uniformly at least 1 − h. We claim
that any two dangerous positions on opposite rays from x have radii summing to more than one.
This follows from 2h > 1 if both radii are at least h, and from 1 − L
B 
+ h > 1 or its symmetric
version if just one is smaller. Two short positions of color A cannot be opposite since the closed
unit disk about y contains both and excludes x. The same holds for B. For one short position of
each color the sum is strictly greater than L
A 
+ (1 − L
A
) by (29) and its counterpart for B.
Choosing the radius. For u ∈ S
1 
let
d(u) = min
(
{1} ∪ {r ∈ [0, 1] : x + ru ∈ F
T 
}
)
.
Closedness of F
T 
gives lower semicontinuity, and the preceding bounds give d(u) > 0 and
d(u) + d(−u) > 1 even with the cap at one. The continuous functions
d
n
(u) = min
v∈S
1
(
d(v) + n|u − v|
) 
− 1/n
increase pointwise to d from strictly below. Indeed they are n-Lipschitz, and the minimizing v
tend to u, so lower semicontinuity gives convergence. By compactness a single n gives d
n
(u) > 0
and d
n
(u) + d
n
(−u) > 1 everywhere, since the open sets where both inequalities hold increase to
the circle.
Take H with radial function d
n 
about x. Its boundary is a Jordan curve, its diameter is at
most two and its closure misses F
T 
. The radial map has degree one, and the continuous sum of
the two opposite radii has minimum strictly greater than one. This gives the required uniform
margin. Recurrence of the double signature from Lemma 31.8 gives the same triple arbitrarily
far out, proving the proposition.
38 Circulation on the skeleton and the sea of one label
To construct holes when neither wheels nor double roots are available, we need a source of triples
with a preferred orientation. We will find them by reading labels on faces of the skeleton of
Section 36. For a face with cyclic boundary labels i
0
, . . . , i
m−1
, its circulation is
m−1
∑
j=0
[i
j 
, i
j+1
], i
m 
= i
0
,

38 Circulation on the skeleton and the sea of one label 203
in the free abelian group on oriented label pairs subject to [i, k] = −[k, i]. Read the whole
boundary walk with the face on the left, including repeated incidences. Call the face wound if
the circulation is nonzero. A closed walk using only two labels has zero circulation. For three
labels i, j, k, the net numbers of traversals from i to j, from j to k and from k to i agree, since
the walk is closed. Thus the circulation is an integer multiple of [i, j] + [j, k] + [k, i].
Theorem 38.1 (Sea Theorem). For the skeleton in its plane coordinates, every open disk of
radius 1000 meets a wound face. In particular there are wound faces arbitrarily far out.
The bound is chosen for convenience. We prove the theorem locally, allowing wheel-3
configurations. By Proposition 36.3 a face incident to a wheel center is a triangle with three
distinct labels and is already wound. Thus in every unwound face we can use the Edge–Face
Rule (Lemma 36.4) without the exception for opposite spokes.
Suppose that a disk of radius 1000 meets no wound face. Translate its center to the origin
and write K
r 
for the concentric closed disk of radius r. Zero circulation lets us continue the
interfaces between labels through each face without branching. The comparison rule will force
these interfaces to close up in small circles, leaving one label on the region outside them.
We will remove this label on K
900 
while retaining a comparison rule that bounds the diameter
of any path using at most two labels. With only five labels left, the complement of a triple
has just two. The Hex Theorem will therefore force long crossings by the triple, and an integer
cocycle will show that they cannot coexist.
38.1 Paired sides and bounded tracks
An unwound face admits a noncrossing pairing of sides such that paired sides read opposite ordered
label pairs in the boundary walk. Indeed the walk uses at most three labels and consecutive
labels differ. Without an immediate reversal, a nonempty closed walk on these labels must
run consistently around a triangle and have nonzero circulation. Cancel an immediate reversal,
pairing its two sides. The remaining walk still has zero circulation, so repeated cancellation gives
the pairing.
Work in the abstract disk of each face, keeping different occurrences of a side distinct. Join
the midpoints of paired sides by disjoint chords. On either side of a chord the half-sides at its
two ends lead to equally labeled corners, since the paired steps are reversals. Following the
boundary of a cell therefore gives the same label at all its corners. In a wound face join every
side midpoint to a single interior junction, giving each intervening sector the label of its corner.
On gluing, the interfaces continue through the side midpoints, with the labels agreeing on each
side. Even if a chord joins two occurrences of the same midpoint, exactly two arms meet there.
This gives a locally finite network of tracks, with one label on each complementary region. A run
continues through paired sides and stops at junctions if it encounters any.
Recall that B is the symmetric reflexive bit on equally labeled skeleton vertices, with
B(v, w) = 1 implying |v − w| < 2. Along a run all the crossed edges have the same unordered
label pair. An edge incident to an unwound face has no center endpoint, since every face incident
to a center is wound. For two such edges of the same label pair, compare the matching endpoints
by B. The two bits agree by the Edge–Face Rule. Moreover, replacing one edge by a paired
edge across an unwound face leaves the comparison with any fixed edge of the pair unchanged.
Indeed apply the rule with the fixed edge and that face, keeping one matching vertex in the face
fixed while changing the other. In particular all crossed edges on a run in the unwound region
compare with one another by bit one, by transport from an edge compared with itself.

204 The chromatic number of the plane
Every point of a track arc is within 6 of either endpoint of a side crossed by that arc, by the
face diameter bound. Thus the diameter of a run through unwound faces is at most
6 + 2 + 6 = 14.
A run meeting K
970 
cannot reach radius 1000. Indeed any face whose closure meets the open
disk has interior meeting it and hence is unwound. The estimate thus holds on every finite
portion before a putative first exit and, by continuity, up to that exit. This is impossible since
970 + 14 < 1000. Such a run has no junctions and, by local finiteness, is a simple closed curve.
Take the finitely many track circles meeting K
970
. Fill each by adjoining its bounded
complementary domain, and take the maximal fills under inclusion. These are pairwise disjoint
closed Jordan disks of diameter at most 14, since a fill lies in the convex hull of its boundary.
Call them islands. The points of K
970 
outside the islands all belong to one complementary region
of the tracks, the sea. Such points exist since a finite disjoint family of disks of diameter at
most 14 cannot cover K
970
. To join two of these points, start with their segment and bypass the
islands along thin outer collars. The collars can be chosen disjoint from one another and from all
tracks by local finiteness. With endpoints kept outside the collars, replace the portion from the
first to the last meeting with each outer contour by an arc of that contour. These detours may
leave K
970
, but they avoid the entire track network.
38.2 Removing the sea label
Let a denote the label of the sea. Retain the islands that meet K
910
. Each lies inside K
970
, so
its boundary has the sea on the outside. The two labels along a track circle are constant by the
pairing. Assign the entire island the label on the inside of its boundary, thereby using only the
five labels different from a. This assignment includes whatever smaller circles the island encloses.
To cover the sea, use every whole face whose closure meets K
900
. Such faces lie in K
906
, so
all islands encountered have been retained. A sea cell is a cell of the abstract polygon whose
interior lies in the sea. A cell inside an island is excluded even if it has label a. Every track
bordering a sea cell here bounds a retained island. Indeed its circle meets K
970
, and if its fill
were nonmaximal among those chosen, the circle would be strictly inside an island disjoint from
the sea.
Cone each closed sea cell from an interior point. Give the closed sector on each track arc
to the island bounded by that track, and the sector on each half-side of the polygon to the
island whose track passes through the side midpoint. These assignments agree at the midpoint
and on gluing opposite copies of a half-side whenever both faces are used. Figure 28 shows the
construction. Each retained island together with its assigned sectors is a new tile. This finite
family of closed tiles covers K
900
.
A link is an ordered pair of intersecting new tiles, allowing a tile to link to itself. A
representative of a tile is any skeleton edge crossed by its island boundary. For a link we can
choose representatives p, q of its two tiles such that
• p, q have a common endpoint of label a, or
• p, q lie on a common unwound face.
Indeed a meeting in the interior of a face gives the second choice by the coning construction.
Different tiles cannot meet in the interior of a skeleton side, since its half-side assignments agree,
and at a track midpoint only its own island receives sectors. At a skeleton vertex where different
tiles meet, the vertex is off the tracks and in the closure of the sea, hence in the sea itself. Use
the incident sides of the sea cells, giving the first choice.

38 Circulation on the skeleton and the sea of one label 205
a
b
a
c
a
b
sea a
a
b
a
c
a
b
Figure 28: An unwound face in disk coordinates. The three a corners belong to one sea cell. In the
example the three pieces cut off by tracks belong to different islands, two of them labeled b. Coning the
sea cell on the right gives sectors on either side of each dashed radius to the same island. The solid radii
separate the new tiles.
For tiles U, V of the same label let ρ(U, V ) be the comparison of any two representatives.
Transport along the track circles gives independence of both choices. The bit is symmetric and
reflexive, and has range D
∗ 
= 42 in the sense that
ρ(U, V ) = 1 =⇒ |u − v| ≤ D
∗ 
for every u ∈ U, v ∈ V. (30)
In fact for any point in an island fill, the a-endpoint of any representative is within 14 + 6 = 20.
For a point of an added sector choose a representative in its face, giving distance at most 6. The
a-endpoints of the two chosen representatives are within 2 of each other when the bit is one.
Lemma 38.2 (Link Rule). If (U, V ) and (U 
′
, V 
′
) are links with the same ordered pair of labels,
then ρ(U, U 
′
) = ρ(V, V 
′
).
Proof. Choose representatives p, q and p
′
, q
′ 
as above and denote their a-endpoints by subscripts.
Then
ρ(U, U 
′
) = B(p
a
, p
′
a
) = B(q
a
, p
′
a
) = B(q
a
, q
′
a
) = ρ(V, V 
′
).
For the first replacement either p
a 
= q
a 
or we apply the Edge–Face Rule to p
′ 
and the common
face of p, q, using a fixed vertex of the other label of p
′ 
on that face. The second replacement
uses q and the face of p
′
, q
′ 
in the same way.
Comparing a same-label link to a constant link (W, W ) shows that its two tiles have identical
comparison rows. Consequently the union of the tiles of any path of links using at most two
labels has diameter at most 2D
∗
. To see this in the two-label case, orient each mixed link in the
same label order. Against any fixed mixed link the common comparison bit of Lemma 38.2 stays
unchanged from one mixed link to the next. Indeed the intervening same-label steps preserve
one of the two rows. Take each mixed link of the path in turn as the fixed link. The common
bit is one at that link by reflexivity, hence one throughout the path. Thus any two tiles on the
path of the same label compare by one, including those on initial and final stretches of one label.
Every point in the union is within D
∗ 
of a meeting point of the fixed link by (30). For a single
label, row equality gives the stronger bound D
∗ 
directly.

206 The chromatic number of the plane
38.3 Three paths and a product cocycle
Fix any triple of the five available labels. We will construct three paths P
1
, P
2
, P
3 
of linked tiles
using only this triple. They have a common initial tile o, and the terminal tile of each is remote
from the other two paths, meaning that its comparison with every tile of its own label on either of
the other paths is zero. The obstruction will be that the three paths yield odd integers, whereas
comparing them two at a time forces each integer to be the negative of each of the others.
Take three vertical rectangles with common vertical interval [−600, 600] and horizontal
intervals
[−500, −400], [−50, 50], [400, 500].
Cross all three by the horizontal rectangle [−650, 650] × [−50, 50]. They lie in K
900
. Use a
common fine square grid respecting their boundaries, with the rising diagonal in every small
square. Assign to each grid vertex in these rectangles a tile containing it. For sufficiently fine
mesh the ends of each grid edge, including each diagonal, give a link. Indeed only finitely many
compact tiles are involved, so disjoint tiles have a positive minimum separation whenever there
are such pairs.
Color the grid vertices by membership of their tile labels in the chosen triple. By the Hex
Theorem [15, p. 822], each rectangle has a crossing in its long direction using the triple, or a
crossing in its short direction using the complementary two labels. The rectangular version
follows from the square array version by repeating the last row or column in the shorter dimension.
A crossing projects to a crossing upon collapsing repetitions. The second possibility would give a
path on at most two labels spanning width 100 > 2D
∗
, which we have excluded.
Each vertical crossing meets the horizontal crossing at a grid vertex. Indeed, in their common
rectangle of intersection each path contains a crossing subpath in its own direction. Take the
portion from the last visit to the entering side before the first visit to the opposite side. These
subpaths intersect by planar separation, and they use the same plane triangulation. Start at any
vertex of the horizontal crossing, walk along that crossing to a meeting with the chosen vertical
crossing, and follow the latter to its top endpoint. Passing to the assigned tiles gives the three
paths. Each top endpoint is more than D
∗ 
from the horizontal rectangle and from both other
vertical rectangles. The range bound (30) gives the required remoteness.
We now work on ordered pairs of tiles in the triple, taking one link step at a time in either
coordinate. Put
β(U, V ) =
{
ρ(U, V ) if the labels agree,
0 otherwise.
Choose a cyclic order of the three labels. A step receives integer increment zero if β is unchanged.
When β changes, the moving label changes as well, by equality of rows along same-label links.
In the first coordinate give a forward label step increment +1 and a backward step −1. Reverse
these signs in the second coordinate. In particular reversing a step negates its increment.
Lemma 38.3. The increments sum to zero around every product square of two links.
Proof. 
If one link preserves its label, its steps contribute zero and equal comparison rows make
the two transverse increments cancel. If both links change labels and use the same pair, the Link
Rule gives either four zero bits or two ones at opposite corners with zeros at the other two. In
the latter case all four steps change the bit, so opposite sides cancel.
Otherwise the two mixed pairs have exactly one label in common. Only the corner with
this label in both coordinates can have bit one. If it does, the two steps leaving that corner
have the same increment, since they depart toward different labels and the second coordinate

39 Response modes and the construction of two holes 207
reverses signs. Traversing the boundary takes one of these steps in reverse and the two other
sides contribute zero.
Let h
i 
be the increment sum on P
i 
in the first coordinate against o in the second. The
initial bit is one by reflexivity and the final bit zero by remoteness, so h
i 
is odd. For i̸ = j sum
Lemma 38.3 over the rectangle of steps P
i 
× P
j 
. Moving first along P
i 
in the first coordinate and
then along P
j 
in the second gives the same total increment as moving in the reverse order. By
remoteness the second leg of each route has bit zero throughout. The first legs contribute h
i 
and
−h
j 
, respectively, by symmetry of the bit and the sign change in the second coordinate. Hence
h
i 
= −h
j 
.
Three integers that are pairwise negatives must all vanish. Their oddness gives the contradiction
proving Theorem 38.1.
39 Response modes and the construction of two holes
Assume now that there are no wheels and no double roots. We have lost the testing triangles of
Section 37. In their place we use the wound faces of the skeleton, which occur arbitrarily far out
by the Sea Theorem (Theorem 38.1).
From each such face we will obtain three nearby points in the physical plane and a triple T of
colors. Every dangerous position for T will have distance greater than 0.72 from at least two
of these points. Thus the region covered by at least two of the three open disks of radius 0.72
will avoid danger even in its closure. To make it a hole we will also need an angle on the closed
exterior that separates points of opposite angle by a uniform margin beyond one.
39.1 Charge and cancellation of conflicts
Use the sampled map of Section 35, with its comparison b and 0 < δ < 10
−5
. Fix a cyclic order on
each triple of colors. The charge ϵ
z 
of a junction z is +1 if its colors, read counterclockwise, have
the chosen cyclic order, and −1 otherwise. For a finite set A of junctions write q(A) = 
∑
z∈A 
ϵ
z 
.
The ends of a pure band have opposite charges. Indeed the same two tiles border the band all
along it, and the outgoing directions along the band at its ends induce opposite orders on these
two sides. The third color is the same at both ends.
Let F be a wound face. Sum the positively oriented boundaries of all triangles of the dual
map M whose interiors lie in F , including those in regions filled in when taking the second trunk
in Section 36. This sum is finite by boundedness and local finiteness. After reading labels, it
gives the circulation around F , since internal sides cancel and the boundary walk counts each
incidence. The triangles correspond to whole systems of junctions. Indeed the dual edge across
a pure band was deleted before taking the second trunk, so passage across it stays in F . The
orientation of a triangle reads the labels in the cyclic order at its junction. Hence each system
contributes its total charge times the oriented boundary of its label triple. Since the circulation
is nonzero, at least one system S has q(S)̸ = 0. Fix such a system and write T for its triple.
At a junction z ∈ S, let σ
i
(z) be its stamp of color i ∈ T . For a post token t of color i we can
test the bit b(t, σ
i
(z)), using any representative of the stamp. We would like this test to give the
same result at both ends of each post-edge within T , using the matching stamp at each end. A
conflict can prevent this even for an edge joining distinct colors.
To restore agreement across distinct-color edges we will combine tests at nearby junctions
with signs, so that conflicts cancel. Across an AA step the resulting tests may still change. We

208 The chromatic number of the plane
will select three tests in such a way that, for tokens outside pockets, the two endpoints of any
AA step give zero on at least two of the same tests. This will control the distance from all three
vertices of a pod at once.
Join two junctions across their band whenever the band has a conflict with some post-edge of
its color pair. By Through Immunity (Lemma 35.5), every such band is pure, and it lies with its
authenticators in one of the disjoint patches around the dust. Call the resulting components in
S clusters. Fix one authenticator at each junction. Bands meeting at a junction must use the
same patch if both have conflicts. Thus a nonsingleton cluster and its chosen authenticators lie
in a single patch. In particular, for each i, the comparison of σ
i
(z) against any fixed firm post
token of color i is constant on each cluster.
A probe is a cluster P of nonzero charge. The response of a post token t of color i ∈ T is the
function on probes given by
f
t
(P ) = 
1
q(P )
∑
z∈P
ϵ
z 
b(t, σ
i
(z)). (31)
We do not assume that this signed average is a bit. When all the comparisons agree, the response
is exactly their common value.
Lemma 39.1. If a post-edge joins tokens t, t
′ 
of distinct colors i, j ∈ T , then f
t 
= f
t
′ 
.
Proof. In q(P )(f
t
(P ) − f
t
′ 
(P )), each nonzero summand comes from a conflict with the ij band
at its junction. Both comparison bits are constant along this band by Lemma 35.4. Its other end
lies in P and has opposite charge. Since there is a unique ij band at each junction, this pairs off
all the nonzero summands.
39.2 Selecting probes for the AA steps
We now account for the possible change of response across an AA step. For each i ∈ T let E
i 
be
the set of endpoints of all AA steps of color i. Define the i-profile of a junction by
ρ
i
(z) = 
(
b(e, σ
i
(z))
)
e∈E
i 
.
The endpoints are firm, so this profile is constant on each cluster. We use ρ
i
(P ) for the common
value on a probe. The profile also agrees at the ends of any band in the system involving i.
Indeed, by the AA Rule (Corollary 32.4), no e ∈ E
i 
can witness an AA step. Comparison against
e is therefore unchanged along the AA steps connecting the stamps within the tile of color i on
the band.
We want to compare information carried by different profiles. For this purpose join two probes
if their profiles agree in at least two colors. Then for any pair of colors at least one of its profiles
agrees along each edge. The sum of the probe charges is q(S)̸ = 0. Fix a connected component
P of this graph with nonzero sum of charges. From now on restrict all responses to P.
Lemma 39.2. For each pair of distinct colors i, j ∈ T the following hold.
(i) A function on P that factors through ρ
i 
and also factors through ρ
j 
is constant.
(ii) 
There is a probe P
ij 
∈ P at which neither ρ
i 
nor ρ
j 
distinguishes the endpoints of any AA
step of its own color.

39 Response modes and the construction of two holes 209
Proof. Along each graph edge at least one of ρ
i
, ρ
j 
agrees at the two ends, proving (i) by
connectivity.
For (ii), group the probes of P by their joint profile (ρ
i
, ρ
j 
). Some group has nonzero sum of
charges. The sum is unchanged if we take all junctions of S with this joint profile. Indeed a
cluster of charge zero contributes zero, and any other probe of this profile would already belong
to P by adjacency. Pure ij bands pair off opposite charges within this joint profile. Thus some
junction with this profile has a through ij band. Each tile along it meets the other and the
two different third colors at the ends. Both tiles are therefore heavy and neither can contain a
witness to an AA step (Lemma 35.3). The joint profile therefore has the required equalities. We
may take any probe of the group, even if the junction with the through band lies in a cluster of
charge zero.
Choose one such P
ij 
= P
ji 
for each of the three unordered pairs. We allow repetitions and
count the selections by their pair indices. For an AA step in color i, the two endpoint responses
read two coordinates of ρ
i
, so they agree at the two selections involving i. Knowing merely that
one response has two zeros would not tell us that these are the two selections where it vanishes.
We therefore record how the response depends on the profiles.
For T = {i, j, k}, a response is in mode i if it factors through ρ
i 
and vanishes at both P
ij 
and
P
ik
. The zero response belongs to all three modes.
Lemma 39.3. If a T -token belongs to no pocket for T , its response is zero at two or more of
the three selections. For an AA step with such an endpoint the two responses have at least two
common zeros among the selections.
Proof. First, having a response in some mode is preserved across every post-edge within T .
Lemma 39.1 handles distinct colors. On an AA step t, t
′ 
of color i, both responses are coordinates
of ρ
i 
by (31). Their difference is in mode i by Lemma 39.2(ii). If f
t 
is in a mode other than i, it
is constant by Lemma 39.2(i), hence zero. Thus if f
t 
is in any mode, it belongs to mode i, and
so does f
t
′ 
. This also proves the assertion about common zeros once we know the endpoint has a
mode.
Consider all post tokens of colors in T whose responses lie in no mode. They form a clopen set,
since the responses use only finitely many clopen comparisons. There is no post-edge within T
from this set to its complement. Moreover, each token in the set compares near to some junction
stamp, since otherwise its response is zero. Every position of that token is within 1 + δ of the
projection of the corresponding authenticator, by the bound on post positions in Lemma 33.5.
These projections have diameter at most 1 + δ by Lemma 35.7. Thus all positions of the set have
diameter at most 3 + 3δ. The set is compact by Lemma 32.9, so if nonempty it is a pocket by
Definition 37.1. Every token outside all pockets therefore has a mode, giving the two required
zeros.
39.3 Three sample points
For each pair ij take the physical projection of the chosen authenticator at one junction of P
ij 
.
Enumerate these samples as s
1
, s
2
, s
3
, counting repetitions. They have diameter at most 1 + δ
by Lemma 35.7. The chosen authenticator at every junction of a selected probe projects within
δ of its sample. This is automatic for a singleton and follows from the patch diameter bound
otherwise.
Here each authenticating tricolor palette consists of original occurrences at its projection,
outside pod interiors. Indeed this holds on the exterior, and in a corner disk the only tricolor

210 The chromatic number of the plane
triangle in the absence of wheels and doubles is the one at an ear with all three tokens exterior
(Section 34.2). Consequently, if f
t 
vanishes on a selected probe, every exterior occurrence of t is
at distance at least 1 − 2δ from the corresponding sample. Some bit in (31) must be far, since
all ones would give response one. At a junction giving this far bit, use the token representing the
matching stamp at the chosen authenticator. It has an original occurrence at the projection, so
the far bound of Lemma 33.5 gives distance at least 1 − δ from this projection. Moving to the
sample costs at most δ.
Lemma 39.4. Every dangerous position for T is at distance greater than 0.72 from at least two
of s
1
, s
2
, s
3
.
Proof. Take a token outside all pockets giving the position. Lemma 39.3 and the preceding
estimate settle its exterior occurrences. If it fills a pod, it is one endpoint of the AA step at that
pod. The two common zeros give two samples at distance at least 1 − 2δ from all three pod
vertices, using the root occurrence of one endpoint and the two ear occurrences of the other.
Each sample lies outside the pod interior. Using r = 1 − 2δ and the chord bound d < 1 in
Lemma 32.7 gives a distance from the entire pod of at least
√
(1 − 2δ)
2 
− 1/4 − (1 − 
√
3/2) > 0.72.
39.4 An angle for the majority of three disks
By Lemma 39.4, the region covered by at least two of the open disks of radius 0.72 about the
samples avoids danger even in its closure. We need a degree-one angle on the closed exterior that
separates points of opposite angle by more than one. Ordinary radial direction from the centroid
can fail. For example, for a unit equilateral triangle with horizontal base, the two boundary
points on the horizontal line through the centroid are only 2
√
0.72
2 
− 1/3 < 1 apart. Instead,
for each direction we will place a line so that a long open segment of it lies in the hole. Opposite
directions will use the same segment and point away from its two ends. The key is to arrange
that each exterior point lies on exactly one of the resulting outward rays.
Lemma 39.5 (Majority disk). Let s
1
, s
2
, s
3 
be three points of the plane of diameter at most D,
with repetitions allowed. For R > D/
√
2 set
H = {p : #{a ∈ {1, 2, 3} : |p − s
a
| < R} ≥ 2}.
Then H is an open Jordan disk. There is a continuous degree-one angle g : R
2 
\ H → S
1
,
asymptotic to radial direction at infinity, such that
g(p) = −g(q) =⇒ |p − q| ≥ 
√
4R
2 
− D
2
. (32)
Proof. The centroid lies inside all three disks, since its distance from each sample is at most
2D/3 < R. With a free choice of center, Jung’s Theorem [21] gives the sharper enclosing radius
D/
√
3. About the centroid, the median of the three positive continuous radial functions of the
disks is the radial function of H. This proves the Jordan assertion.
For a unit vector u, write u
⊥ 
for its positive quarter turn. Define the longitudinal median
and the transverse midrange by
m(u) = med
a
(s
a 
· u), h(u) = 
1
2
(
min
a 
s
a 
· u
⊥ 
+ max
a 
s
a 
· u
⊥
)
.

39 Response modes and the construction of two holes 211
u
s
1 
s
2
s
3
c(u)
s
1 
· u
s
3 
· u
s
2 
· u
m(u) − λ m(u) + λ
Figure 29: The shaded region is the majority of three disks. Here D = 1 and R = 0.78. The line in
direction u lies halfway between the two dashed levels of the samples. On the right, each interval of
half-length λ lies in its corresponding disk along this line. The outer two intervals together cover the
middle one, so every point of the highlighted open segment lies in at least two disks.
Use the oriented line c(u) + Ru, where c(u) = m(u)u + h(u)u
⊥
. Its center is continuous in u and
c(−u) = c(u). Put λ = 
√
R
2 
− D
2
/4 > D/2. We claim that
c(u) + (−λ, λ)u ⊂ H. (33)
Each sample lies within D/2 of the line in transverse coordinate. Its disk thus contains the open
interval on the line of half-length λ about its longitudinal projection. In longitudinal order, the
first and last intervals overlap since 2λ > D. Their union covers the middle interval, proving
(33). See Figure 29.
Fix p /∈ H. We show that there is exactly one direction u for which p = c(u) + au with a > 0.
Consider the roots of
F
p
(u) = p · u
⊥ 
− h(u) = 0.
At a root, a = p · u − m(u) has |a| ≥ λ by (33). Parametrize u by its angle in radians. On either
side of the root, choose the two indices r, t that give the extreme transverse coordinates there.
They may be taken distinct, even in case of ties. The corresponding one-sided derivative is
−p · u + 
1
2 
(s
r 
+ s
t
) · u.
The mean of any two of the three longitudinal coordinates lies within D/2 of their median. Since
λ > D/2, the root is a strict downward crossing if a > 0 and a strict upward crossing if a < 0.
Identify the plane with C. The map
u 7 −→ 
p − c(u)
|p − c(u)| 
u
has degree −1. Indeed the loop c(u) lies in the contractible disk H, so its winding number about
p is zero. The preimages of 1 are exactly the roots with a > 0, and the imaginary part of this
map is F
p
(u)/|p − c(u)|. Thus every preimage of 1 is isolated and contributes −1 to the degree.
There is exactly one. Define g(p) to be this direction. Uniqueness and compactness of S
1 
give
continuity by passing to limits, since a ≥ λ. Boundedness of c(u) gives g(p) − p/|p| → 0 at
infinity, hence degree one. Finally, opposite values use the same center c(u) and opposite rays,
with distances from c(u) at least λ on each ray. This proves (32).

212 The chromatic number of the plane
Remark 39.6 (Sharpness). The bound in (32) is optimal for arbitrary triples of diameter D.
Write λ = 
√
R
2 
− D
2
/4 as above. Take an equilateral triple with base endpoints (±D/2, 0),
using three copies of the origin if D = 0. Every vertical section of H has diameter at most 2λ.
Indeed, two points in the same intersection of two closed disks are within λ of the midpoint of
those centers by averaging their squared distance bounds. Otherwise assign one point to the left
base disk and the other to the right. This is possible since each belongs to a base disk, and if
both belonged only to the same one of the two base disks they would share its intersection with
the apex disk. At their common horizontal coordinate x their distance is at most
√
R
2 
− (x − D/2)
2 
+
√
R
2 
− (x + D/2)
2 
≤ 2
√
R
2 
− D
2
/4
by concavity.
For any continuous degree-one angle g, the loop p 7 → e
x(p)
g(p) on ∂H, with x(p) the horizontal
coordinate, intersects its own negative. Indeed, the negative loop has the same minimum and
maximum radii as the original loop. If they were disjoint, we could join the origin to the negative
loop along a radius of minimum length, follow the negative loop to a point of maximum radius
and continue radially to infinity. This whole path would avoid the original loop, although its
winding number about points on the path would change from one to zero. An intersection
supplies two points of equal horizontal coordinate and opposite angle, proving the upper bound.
39.5 The two holes
Take R = 0.72 and D = 1 + δ in Lemma 39.5. Then R > D/
√
2 and 
√
4R
2 
− D
2 
> 1.02. The
majority disk has diameter at most D + 2R < 10, and its closure avoids danger by Lemma 39.4.
This gives a hole for T in the sense of Definition 37.2.
Theorem 39.7 (Two-hole Theorem). Assume there is no wheel-5. There is a triple T for which
two holes can be chosen arbitrarily far apart, with angles asymptotic to radial direction at infinity.
If there are wheels, we may take round disks of radius 0.7 with radial angles about their centers.
Proof. Propositions 37.3 and 37.4 give the cases of wheels and of doubles in the absence of wheels,
respectively. In the remaining case, each wound face gives a hole as above.
In fact, when there are no wheels and no doubles, every open disk of radius 1007 contains
the closure of a hole for some triple. The concentric disk of radius 1000 meets a wound face by
Theorem 38.1. The face has diameter at most 6, the samples lie within 2δ of junctions in that
face, and 6 + 2δ + 0.72 < 7. Since only finitely many triples occur, some fixed triple gives holes
arbitrarily far out.
40 Alternating contours around two holes
Assume that there is no wheel-5. Choose a triple T and two holes D
1
, D
2 
for T at distance
greater than 1000, by Theorem 39.7. If there are wheels, use the round holes of radius 0.7 with
their radial angles from the proof of Proposition 37.3. The common exterior has two Jordan
curves as boundary and a puncture at infinity. Truncating it along a large circle gives a pair of
pants, hence the name pants argument.
The split into T and T 
c 
will give a cover by two closed sets called sides. We shall start
with two disjoint loops in one side, one around each hole. To pass to the opposite side we shall
surround the loops by polygonal neighborhoods whose boundaries avoid the current side in the
common exterior. We need each new loop to surround just its own hole. For this we will confine

40 Alternating contours around two holes 213
each old loop to a compact, relatively open part of its side in the exterior on which the angle
about the other hole has a real lift. This will let us lift the ordinary polar angle about the other
hole throughout the polygonal neighborhood.
Even after arbitrarily many enlargements, the loops must still cross a fixed path between
the holes. To rule out the resulting accumulation we need to know how points of a loop can be
distinguished from nearby points of the same side outside its confining set. We state the required
comparison rule here, prove it in Section 41 and apply it in Section 42.
40.1 Coordinates and angles
In the plane of the two holes put
X = R
2 
\ (D
1 
∪ D
2
).
For a = 1, 2 choose a basepoint p
a 
and a closed round disk of radius r
a 
> 0 about p
a 
inside D
a
.
Let g
a 
be the angle function of D
a
, measured in turns in R/Z, with circular distance denoted
by d. Fix 0 < η, δ < 0.01 such that, for a = 1, 2,
x, y ∈ X, |x − y| ≤ 1 + 3δ =⇒ d
(
g
a
(x), g
a
(y)
) 
≤ 
1
2 
− η. (34)
Indeed, first choose 3δ smaller than the uniform excess over one in the separation of points with
opposite angles. On a compact region we then have a positive angular margin. For points going
to infinity with bounded mutual distance the angular difference tends to zero, since the angles
are asymptotically radial.
This δ is independent of the sampling parameter in Section 35. Now give the carrier plane
coordinates uniformly within ε of its physical projection π, as in Section 34. Use these coordinates
to place the holes, X and their angle functions on the carrier. Take ε < min(δ, r
1
/10, r
2
/10)
small enough that every site in D
1 
∪ D
2 
projects outside the dangerous set F
T 
. This is possible
since the two compact closures miss F
T 
, a closed set, by Definition 37.2.
For any clopen comparison b of Section 33 with tolerance at most δ, a near bit between entries
at sites x, y implies
|x − y| ≤ 2ε + |π(x) − π(y)| ≤ 2ε + 1 + δ.
Here the projections are post positions of the entries. In particular both angular bounds in (34)
hold if x, y ∈ X.
40.2 The closed sides
Let U be either half of the split and write U 
c 
for the other half. We would like to put each post
token of a color in U on the side of U . To see the difficulty, fix an AA step of color i ∈ U . For
the product calculation in Section 41 we need the witnesses retained on this side to have at most
one possible neighbor color in U \ {i}, common to all witnesses that have such a neighbor.
By the AA Rule (Corollary 32.4), a post token witnessing the step has no post-edge to any
of its three companion colors. The only way both other colors of U can remain available is if
the companions are exactly U 
c
. Accordingly, flip a post token of color i ∈ U to the other side if
it witnesses any AA step with companion set U 
c
. Apply this prescription to both halves. The
predicate is clopen on tokens. Each step gives a clopen witness test against two firm tokens, and
a witness is near one of them, so only locally finitely many steps enter the test, as for the light
locus in Section 35.

214 The chromatic number of the plane
Call the unflipped tokens of colors in U active for U . Let A
U 
consist of sites with at least one
such entry. Define the side S
U 
by
S
U 
= A
U 
∪ {x : the palette at x has a flipped token of a color in U 
c
}.
The two parts are closed by closed presence and compactness of the tokens over bounded sets.
They are disjoint, since a flipped token from U 
c 
has no post-edge to a color of U and distinct
entries at a site are joined by post-edges. Thus A
U 
is clopen in S
U 
. The two sides cover the
carrier and may overlap.
We record two sources of bounded clopen subsets of S
U 
.
1. The added part S
U 
\ A
U 
lies in the light locus. Fix a skeleton as in Definition 36.2. Since
the skeleton misses the light locus, intersecting the added part with its open faces partitions
it into a locally finite family of disjoint compact sets, called obstacles. Indeed no limit
in the added part can lie on the boundary of a face. Each obstacle is clopen in S
U 
and
has diameter less than 8. Indeed its face has diameter less than 6 in the coordinates used
for the skeleton (Proposition 36.3). Passing through the physical plane to the present
coordinates gives the bound 6 + 2(10
−5 
+ ε) < 8 by Section 35.
2. For any pocket of U (Definition 37.1), take the sites of A
U 
having an active entry in that
pocket. All active entries at such a site belong to the pocket, by the post-edge condition.
Both membership and nonmembership in the pocket are closed conditions on tokens. Thus
this set of sites is clopen in S
U 
by closed presence. It is compact, of diameter at most
10 + 2ε < 11, by the bound on the positions in a pocket.
We keep the carrier coordinates, the skeleton and the obstacles fixed throughout the con-
struction. The comparisons used for successive contours may change, with tolerances tending to
zero.
40.3 The initial contours
An observer in side S
U 
about its home hole D
a 
is a simple closed curve in S
U 
∩ int X which
surrounds D
a
, does not surround the other hole, and misses the closed dust Z of Lemma 34.3.
Avoidance of Z will let us control comparisons along the observer.
We use the following contour construction. Given a compact set C inside an open set O
in the carrier plane, we can find a compact polygonal neighborhood N of C inside O whose
boundary consists of disjoint simple closed polygons missing Z. Indeed the locally compact
zero-dimensional space Z has a compact clopen subset F containing C ∩ Z and contained in
O, by a finite subcover. Cover C ∪ F by the interiors of finitely many small closed squares in
O \ (Z \ F ). Choose their boundaries in general position, avoiding corner incidences and triple
crossings. The union of the squares has the required boundary.
Every nonempty connected subset of int N lies inside some boundary polygon. Indeed the
region exterior to all the polygons is connected to infinity, since a path can detour around the
finitely many disjoint outermost closed polygonal disks. This region misses N , which is bounded,
and a connected set in the interior cannot cross any boundary polygon.
For each a, the set D
a 
∩ S
T 
is covered by obstacles and by the clopen sets from pockets of T .
Indeed an active entry for T at a site in D
a 
has a position outside danger. By compactness a
finite union B
a 
of such sets suffices, using only sets meeting D
a
. Thus B
a 
is clopen in S
T 
and
lies within 11 of D
a
. Since each hole has diameter at most 10, the compact set D
a 
∪ B
a 
lies in
the open disk of radius 22 about p
a
. Apply the contour construction to this set inside
B(p
a
, 22) \ (S
T 
\ B
a
).

40 Alternating contours around two holes 215
The two neighborhoods are disjoint. Their boundaries miss S
T 
, since each B
a 
lies in the interior
of its neighborhood. An enclosing polygon for each closed hole now gives two disjoint observers,
both in S
T 
c 
.
40.4 Influence zones
For an observer about D
a
, call g
a 
its home angle and g
3−a 
its other angle. The next lemma
supplies the sets to which we will apply the contour construction at all subsequent stages. Its
final assertion, the Trace Rule, requires proximity only in the other angle. It detects a change of
membership in the zone through comparisons on the observer itself. We will need a comparison
for each of two colors to force two unit circles to contain the same continuum in Section 42.
Lemma 40.1 (Influence Lemma). Let Γ be an observer in S
U 
about D
a
. For any 0 < τ ≤ δ
there exist a clopen comparison b as in Section 33 with tolerance at most τ and an influence zone
Ω with the following properties.
1. 
Ω is a compact clopen subset of S
U 
∩ X containing Γ. If Γ lies in an obstacle, take Ω to be
that obstacle intersected with X.
2. The other angle admits a continuous real lift on Ω.
3. 
(Trace Rule) Let x, y ∈ X have other angles at distance less than η and suppose precisely
one of x, y belongs to Ω. Suppose they have respective active entries t
x
, t
y 
for U of the same
color i, with
b(t
x
, f ) = b(t
y
, f ) for every firm post token f of color i.
Then for each j ∈ U \ {i} some site of Γ has active entries of colors i, j for U , with the
entry s of color i satisfying b(s, t
x
)̸ = b(s, t
y
).
We prove Lemma 40.1 in Section 41. First we explain how its first two assertions give the
iteration.
40.5 The outward iteration
Proposition 40.2. There is a sequence of pairs of disjoint observers, one about each hole, with
the common side alternating at successive stages. Each observer strictly encloses the preceding
observer about its home hole. The comparisons and zones of Lemma 40.1 can be chosen with
tolerances tending to zero and with the following avoidance property. Every later observer in the
side of a given stage misses both zones of that stage.
Proof. 
Start with the pair of Section 40.3. At one stage write Γ
1
, Γ
2 
for the observers in S
U 
and
Ω
1
, Ω
2 
for their zones. We may use a different comparison for each observer.
The ordinary polar angle about p
a 
differs from g
a 
by a function with a real lift on the entire
closed exterior of D
a
. Indeed the closed exterior is homeomorphic to S
1 
× [0, ∞), and the
difference has degree zero since both angles have degree one on a positive circuit of the hole. Here
we use the Jordan–Schoenflies Theorem and the lifting criterion for the circle covering [28, 18].
Consequently the ordinary angle about p
3−a 
lifts on Ω
a
. Any observer in S
U 
about D
3−a 
must
miss Ω
a
. If it met the zone, connectedness and relative clopenness would put the whole observer
there, contradicting its winding number ±1 about p
3−a
.

216 The chromatic number of the plane
D
1 
D
2
Γ
′
1
Γ
′
2
Ω
1 
∩ Ω
2
Γ
1
Γ
2
Figure 30: One step of the iteration. The old loops Γ
1
, 
Γ
2 
are drawn in teal. The shaded annuli represent
the sets E
1
, E
2 
after the common part of the zones has been discarded. Of the polygonal boundaries
around each set, the outermost enclosing the old loop becomes the new loop Γ
′
a 
in rust. On the left this
choice passes beyond both annuli although Γ
1 
meets only one.
The zones may still meet away from the two observers. To obtain disjoint neighborhoods,
discard their common part. The sets
E
1 
= Ω
1 
\ Ω
2
, E
2 
= Ω
2 
\ Ω
1
are disjoint compact clopen subsets of S
U 
∩ X with Γ
a 
⊂ E
a
. The polar angle about p
3−a 
lifts in
an open neighborhood of E
a
. To see this, extend its lift from the compact set continuously as a
real function by the Tietze Extension Theorem. Modulo one the extension agrees with the polar
angle on E
a
. In a small neighborhood missing p
3−a 
we can therefore correct the extension by the
unique short signed difference to the actual polar angle.
Apply the contour construction to the E
a 
in such open neighborhoods, taking the resulting
polygonal neighborhoods N
a 
disjoint and with
N
a 
∩ S
U 
∩ X = E
a 
⊂ int N
a
.
This is possible because (S
U 
∩ X) \ E
a 
is closed in the plane. Choose as Γ
′
a 
the outermost
boundary polygon of N
a 
enclosing Γ
a
. This choice will keep later observers in S
U 
out of the
whole of E
a
, even when several components of N
a 
surround Γ
a 
(Figure 30).
The new polygon Γ
′
a 
cannot enclose p
3−a
, by the lift on N
a
. It misses Γ
3−a
, which lies in
the other neighborhood, and cannot be inside that curve since it surrounds p
a
. It therefore lies
outside Γ
3−a 
and encloses Γ
a
. This puts it in int X. Since N
a 
meets S
U 
∩ X only in its interior,
Γ
′
a 
misses S
U 
. It also misses Z by construction. The new polygons are disjoint observers in S
U 
c 
.
Repeating the construction with successively smaller tolerance bounds tending to zero gives the
sequence.
Finally, let a later observer about D
a 
be in S
U 
again. It misses Ω
3−a 
by the winding argument.
If it met Ω
a
, it would lie wholly in E
a
, hence in the interior of N
a
. Some boundary polygon of
N
a 
would enclose it. But the later observer strictly encloses Γ
′
a
, so that polygon would contradict
the outermost choice of Γ
′
a
.
41 Lifting the other angle and integrating along an observer
We prove the Influence Lemma (Lemma 40.1). Fix an observer Γ in the side S
U 
and a tolerance
0 < τ ≤ δ. Write h for the home angle and g for the angle of the other hole, both in R/Z. Two

41 Lifting the other angle and integrating along an observer 217
cases give small zones directly. In both, the hypotheses on the entries in the Trace Rule already
imply that the two sites agree on membership in the zone.
41.1 The comparison and two direct choices of zone
Throughout, activity refers to U . Choose the comparison b with tolerance at most τ . In the
Dust Conflict Rule (Lemma 34.3) use the complement of Γ as the open neighborhood of Z. Thus
a distinct-color palette edge on Γ, compared with any post-edge of the same color pair, can give
a conflict only for opposite spokes.
If Γ meets an obstacle, take the part of that obstacle in X as Ω. Otherwise Γ lies in the active
part A
U 
. If some active entry on Γ is a wheel center for which U is rich, use the wheel pocket
constructed in the proof of Proposition 37.3. Take for Ω the sites in A
U 
∩ X with an active entry
in this pocket.
In either case the chosen set is compact and clopen in S
U 
∩ X by Section 40. It contains all
of Γ by connectedness. Its diameter is less than 11. For each point of the set, the disk of radius
11 about it contains Γ and hence its convex hull. This hull contains the home basepoint, which Γ
surrounds. Thus the set lies in a disk of radius 11 about the home basepoint. This disk misses
the other closed hole, so g, defined throughout the exterior of that hole, lifts on the disk. The
Trace Rule holds vacuously. An obstacle has no active entries, and membership in the particular
wheel pocket is determined by comparisons against firm post tokens, namely the entries of the
testing triangles at wheel vertices. All active entries at one site agree on pocket membership.
We may therefore assume that Γ is active and that U is not rich at any wheel center occurring
actively on Γ.
41.2 The graph over the lifted sites
We now work over the exterior X, keeping all lifts of the other angle g. The lifted sites are the
pairs
(x, t) ∈ X × R, t mod 1 = g(x).
Choose one lift 
˜
Γ of the observer. This is possible because Γ bounds a disk missing the other
hole, so g has degree zero on Γ. Our aim is to find a compact clopen set of lifted active sites
containing 
˜
Γ. Its projection will be the zone, and choosing the highest lift in the set will give a
real angle on the zone.
To construct this set we adapt the product calculation of Section 38. In the first coordinate
we shall follow a walk on 
˜
Γ and in the second we shall vary the site where we test the integral
of that walk. Thus only the first coordinate needs protection against dust conflicts. The real
coordinate t will bound the range of the comparison across sheets of the covering. Winding in
the home angle h will force a nonzero integral. If opposite spokes prevent the integral from being
invariant, we will cut the walk into paths between wheel centers.
A vertex v consists of a lifted site and one active entry in its palette. Write T
v 
for the token,
i
v 
for its color, t
v 
for the real lift and h
v 
for the home angle at the site. Give these vertices the
subspace topology from lifted sites and post tokens. Define the bit r(v, w) by
r(v, w) = 1 ⇐⇒ i
v 
= i
w
, b(T
v
, T
w
) = 1, |t
v 
− t
w
| < 
1
2 
. (35)
The bit is symmetric, reflexive and clopen. Indeed for a near comparison, both circular angle
separations are at most 1/2 − η by (34). In particular the real difference t
v 
− t
w 
stays at least η
from 
1
2 
+ Z.

218 The chromatic number of the plane
The entire row r(v, ·) is locally constant as a function of v. To see this, let v range over a
compact neighborhood. All w giving a one then lie in a fixed compact set. The near bound
controls their sites, the cutoff controls their lifts, and we have closed presence and properness
from Sections 32 and 34. On this compact set of second arguments, local constancy of the bit
gives local constancy of the row by a finite subcover. Equal rows force equal colors by reflexivity.
Call a vertex central if its token is a wheel center token. For either angle, the values at all
sites of one such token in X lie in a single arc of length less than half a turn. Indeed, in the
presence of wheels we use the round holes of radius 0.7 and radial angles (Sections 37 and 39).
Two sites of the token have distance at most 1 + 3δ < 0.7
√
3. At radii at least 0.7, a separation
of a third turn or more would violate this bound. To put all values in one short arc, choose one
of them as origin and lift the others into (−1/3, 1/3). The maximum and minimum exist by
compactness. They differ by less than 2/3, hence by less than 1/3 by the pairwise bound.
For each wheel center token, partition its vertices according to which integer translate of a
fixed lift of the g-arc contains t
v
. We call each nonempty class a lifted center, or simply a center.
Thus a center is a set of vertices, all with the same wheel center token. By Reach (Lemma 32.8),
a wheel center token compares near only to itself. Consequently
v ∈ C for a center C =⇒ r(v, ·) = 1
C 
. (36)
We use two kinds of undirected edges. Switches let us change entries without moving the site.
Rides let us change sites without changing the comparison row. Neither requires a continuous
choice of entries along a path.
• 
A switch joins distinct active entries at one lifted site. It may be an AA step. A switch
involving a central vertex uses the spoke at that site on the carrier. No spoke joins two
central vertices.
• A ride joins vertices with identical rows and home angles at circular separation less than
η/4. We also allow every ride within a center. By (36), a ride starting in a center stays
there.
A bit on vertices preserved across every edge will be called an invariant. Such a bit is locally
constant on vertices by the ride rule and agrees at each lifted site by the switch rule. It therefore
descends to a clopen test on the lifted active sites. Indeed the projection from vertices to those
sites is closed by properness and closed presence, so the two bit classes have closed images.
We use finite walks. A walk, in particular a single step, is protected if all its vertices lie over
˜
Γ.
Lemma 41.1 (Protected walk). There is a protected closed walk W of odd home winding, visiting
each center in at most one cyclic block of consecutive vertices. Here we interpolate the home
angle along every step by its short arc.
Proof. Near each lifted observer site z, every active row already occurs at z. Otherwise vertices
above a sequence tending to z would have a subsequence converging to a vertex at z whose row
they eventually share. Shrink this neighborhood so that its home angles lie in an arc of length
less than η/4.
Any chosen active vertices above two observer sites in this neighborhood can now be joined by
a ride to a vertex at z, a switch there if needed, and a ride back to the second site. Subdivide 
˜
Γ
so that each subarc lies in one such neighborhood, choose an active vertex at each division point
and replace the subarcs by these walks. The intermediate site z lies on 
˜
Γ and need not belong to

41 Lifting the other angle and integrating along an observer 219
the subarc being replaced. Each replacement and the original subarc have home angles in the
same short arc, so their angle changes agree. This gives a protected closed walk of winding ±1.
If two separate blocks visit the same center, join a vertex of one to a vertex of the other by a
ride. Splitting at these vertices and using the ride in opposite directions gives two shorter closed
walks, since each way between the blocks takes at least two steps. Their windings add to the
previous winding, so one is odd. Repetition gives W .
41.3 Product increments and the square rule
As in Section 38, we assign increments on the product of two copies of the graph. Each change of
the bit r will give an odd increment, with signs chosen to make the boundary sum of a product
square zero whenever possible. Here an AA switch can change the bit without changing the
color, so we need a sign for that case as well.
Choose a cyclic order on the three colors of U . For i̸ = j put s
ij 
= 1 if j follows i and s
ij 
= −1
otherwise. For a horizontal step e = (u, u
′
) against a vertex v write ∆r = r(u
′
, v) − r(u, v). The
horizontal increment I(e, v) is zero when ∆r = 0, in particular on every ride. When ∆r̸ = 0 put
I(e, v) =
{
s
ij 
for a switch from color i to color j̸ = i,
c
e 
∆r for an AA switch.
For a vertical step f at u use V (u, f ) = −I(f, u).
We choose c
e 
to cancel the boundary sum against switches that change color. Fix an underlying
AA step of color i for the unoriented switch. If any active witness to this step can switch to a
different active color j, put c
e 
= s
ij 
. All such switches from all active witnesses have the same
target color. Indeed the AA Rule (Corollary 32.4) excludes the three companions, and if both
remaining colors belonged to U the witnesses would have been flipped in Section 40. If there
is no such switch, choose either sign. Keep the same choice in both orientations, so that all
increments reverse sign upon reversal of a step.
For e = (u, u
′
) and f = (v, v
′
) define the defect by summing around the product square,
starting along its bottom edge,
D(e, f ) = I(e, v) + V (u
′
, f ) − I(e, v
′
) − V (u, f ).
Lemma 41.2 (Square Rule). If e is protected and f is arbitrary, then D(e, f ) = 0 except for
opposite spokes at a common lifted center. For such spokes, orienting both outward from the
center with color change i → j gives D(e, f ) = 2s
ij 
.
Proof. For a ride the row stays fixed, so its own increments vanish and the two transverse
increments agree. Suppose both steps are switches changing color. If the unordered pairs differ,
only the corner at the common color can have bit one. The two steps away from this corner have
equal increments, since the outgoing color signs are opposite and the vertical increment has an
extra minus sign. The other two edges contribute zero.
For equal pairs the two matching-color corners have the same lift test, since each switch is at
one lifted site. Their base comparisons agree by the choice of b unless the spokes are opposite.
With agreement, opposite edges have equal increments when oriented the same way. For opposite
spokes the central base comparison is near and the other is far by the Post Rule (Lemma 32.2).
By (36) all four bits vanish for different lifts of the wheel center. At a common lifted center only
the central corner has bit one. With both spokes outward the bottom increment is s
ij 
and the
left vertical increment is −s
ij 
, giving the stated defect.

220 The chromatic number of the plane
Across an AA switch, a change of bit requires a witness to its underlying step, since the lift is
unchanged. An AA endpoint cannot be such a witness by the AA Rule, so the bit is constant on
a product of two AA switches. For one AA switch of color i and one mixed switch we need only
consider the mixed pair containing i. Put the AA switch horizontally and orient the other from i
to j. Writing a, a
′ 
for the bottom bits, the boundary sum is
(c
e 
− s
ij 
)(a
′ 
− a).
If the bits differ, the bottom vertex of the vertical switch is an active witness and c
e 
= s
ij 
. This
computation also applies with the coordinates interchanged, since transposition reverses both
the orientation of the square and the increment convention.
For a protected walk P from u
0 
to u
1 
let α
P 
(v) = 
∑
e∈P 
I
(e, v), counting oriented step
occurrences. This integral is locally constant and compactly supported. A nonzero value requires
r(u, v) = 1 for some vertex u of P , and each such row has compact support. Summing the square
boundaries against a step f = (v, v
′
) gives the discrete Stokes formula
α
P 
(v
′
) − α
P 
(v) = V (u
1
, f ) − V (u
0
, f ) − 
∑
e∈P
D(e, f ). (37)
For closed P only the defects can change the integral.
41.4 Odd winding forces a nonzero period
We first test the integral against vertices of the walk itself. If the square defects all vanish on the
product of the walk with itself, the integral is constant there. We shall recover its value modulo
four by computing the parity of half the period.
Lemma 41.3 (Winding test). Let W be a protected closed walk of odd home winding. If
D(e, f ) = 0 for every pair of steps of W , then α
W 
has a common value A on the vertices of W ,
with
A ≡ 2 (mod 4).
Proof. Constancy follows from (37). Parametrize the walk by R/Z, keeping separate occurrences
of vertices distinct in the parameter. Lift the home angle interpolated linearly along the short
arcs to a function F on R, so F (x + 1) = F (x) + m for the odd winding m.
On the product of two copies of the lifted parameter line, the walk subdivisions give a
rectangular grid. Integrate the product increments from a diagonal grid vertex with initial value
zero. The resulting integer potential q on grid vertices is well-defined, since the boundary sum
on each rectangle vanishes. Interchanging coordinates negates the increments. The horizontal
period is A and the vertical one is −A. Thus
q(y, x) = −q(x, y),
q(x + 1, y) = q(x, y) + A, q(x, y + 1) = q(x, y) − A. 
(38)
Extend q bilinearly over each rectangle. The identities persist.
At grid vertices q is odd exactly where r = 0, since the initial bit is one and an increment is
odd exactly when the bit changes. We claim that
F (y) − F (x) ∈ 
1
2 
+ Z =⇒ q(x, y) is an odd integer. (39)
Indeed a rectangle meeting this condition has all corner bits zero. If neither step is a ride within
a center, a corner with bit one would give home separation at most 1/2 − η there, with variation

41 Lifting the other angle and integrating along an observer 221
less than η/4 along each step. If one step is a ride within a center, a corner with bit one puts an
endpoint of the other step in the same center by (36). That step either stays in the center or
switches at a fixed site. Both interpolated angles therefore stay in one arc of length less than
half a turn. This too excludes opposition. With all four bits zero, all edge increments vanish, so
q is constant and odd throughout the rectangle.
Over a full period in y starting at y = x, the angle difference F (y) − F (x) changes from zero
to m, and q(x, y) from zero to −A. We seek a pair where both quantities reach their respective
midpoints m/2 and −A/2 simultaneously. Since m is odd, (39) will then force −A/2 to be odd.
For x ∈ R/Z and 0 ≤ t ≤ 1/2 consider the continuous map
H(x, t) =
(
F (x + t) − F (x) − 
m
2 
, q(x, x + t) + 
A
2
)
.
The periods make this independent of the representative of x. At t = 0 it is the constant
(−m/2, A/2)̸ = 0. At t = 1/2, interchanging the parameters and translating the second one by a
period gives, by (38),
H(x + 1/2, 1/2) = −H(x, 1/2).
If H never vanished, normalizing it to unit length would give a homotopy from a constant circle
map to a map of odd degree. Indeed a real argument in turns for the latter map changes over
a half-period by an element of 
1
2 
+ Z, constant by continuity, hence over a period by an odd
integer. Since the degree is invariant under homotopy, H has a zero, giving the desired pair and
the congruence A ≡ 2 (mod 4).
41.5 An invariant in the presence of opposite spokes
Return to the walk W of Lemma 41.1. We need a test that persists across every edge of the
lifted graph, including steps off the observer.
Lemma 41.4. There is a finite family P of protected walks, each closed or joining two centers,
such that the test
α
P 
(v)̸ = 0 for at least one P ∈ P (40)
is invariant and holds at some vertex of W .
Proof. 
If W avoids centers, take P = {W }. There is no defect against any second step, so
invariance follows from (37) and nonvanishing on W from Lemma 41.3.
Suppose now that W visits centers. We will show that each visit uses two opposite spokes
and then cut W at the centers. At each visit, the two adjacent paths will give integrals that
cannot vanish together across any spoke.
The walk cannot stay in one center, since the home angles there lie in a short arc. At each
visited center C the walk arrives and departs by spokes, just once each. All outward spokes at
C in the entire lifted graph have the same sign s
C 
. Indeed U contains the center color and is
not rich at this wheel-3, so at most one of the wheel’s other labels belongs to U . The departure
spoke supplies such a label.
By (36), only arrival and departure contribute to α
W 
against a vertex of C. They contribute
−s
C 
and s
C 
, so α
W 
vanishes there. Lemma 41.3 forces a defect on W × W . By the Square Rule,
at some center the arrival and departure spokes are opposite.
In fact every visit uses opposite spokes. Follow α
W 
along W in the second coordinate. For a
visit to C, let v
− 
be the vertex just before arrival, v
0 
any vertex of the visit and v
+ 
the vertex

222 The chromatic number of the plane
last spoke of P
− 
first spoke of P
+
f
C
(−2s, 0) (−s, s) (0, 2s)
(−2s, 2s)
Figure 31: Values of the two path integrals (α
P
− 
, α
P
+ 
) on the lifted center C and at its neighbors. The
horizontal arrows show the opposite arrival and departure spokes. The dashed arrow gives the values if a
spoke opposite to neither is present. For each spoke, at least one of the two integrals is nonzero at both
ends.
just after departure. We have
(
α
W 
(v
−
), α
W 
(v
0
), α
W 
(v
+
)
) 
=
{
(−2s
C 
, 0, 2s
C 
) if the spokes are opposite,
(0, 0, 0) otherwise.
Indeed the only possible defect against the departure step comes from the inward arrival. For
opposite spokes this defect is −2s
C 
, so (37) gives the increase 2s
C 
on departure. The same
computation gives an increase of 2s
C 
on arrival.
Between departure and the next arrival the integral is constant, since no intermediate step
is a spoke at a visited center. Thus one opposite visit forces the next visit to be opposite as
well, with the outward sign reversed. Propagating around W proves the assertion. The signs
alternate, so there are at least two distinct centers.
Cut W into the paths between successive centers, including the departure and arrival spokes
of each path. Use these paths for P. For each P ∈ P, the only steps across which α
P 
can
change are spokes at its two endpoint centers. Indeed by (36) only these steps can give a nonzero
endpoint term in (37), and only these can have a defect with a step of P .
At a visited center C let P
− 
end there by the arrival spoke and P
+ 
start there by the departure
spoke. Write s = s
C 
. On C we have
(α
P
− 
, α
P
+ 
) = (−s, s).
Consider any outward spoke f at C. For P
+ 
the starting vertical increment in (37) is −s, and
the ending one is zero since neither endpoint of f belongs to the other center. Thus at the far
end of f the value of α
P
+ 
is 2s, except when f is opposite the departure spoke, in which case the
defect 2s reduces the value to zero. For P
− 
the ending increment is −s and the starting one is
zero. The resulting value of α
P
− 
is −2s, except when f is opposite the arrival spoke and the
defect −2s gives zero.
The arrival and departure are opposite to each other. No spoke can be opposite to both, so
the test holds at the center and at every neighbor, as in Figure 31. On all other edges each
integral is unchanged. This proves invariance and gives the required vertex on W .
41.6 Projection of the zone and the Trace Rule
Completion of the proof of Lemma 40.1. 
By Section 41.2, the invariant (40) descends to a clopen
set of lifted active sites. It is compact, since it is the projection of a closed set of vertices in the
union of finitely many compact supports. It meets 
˜
Γ by Lemma 41.4, hence contains all of 
˜
Γ by
connectedness.

42 The limiting frontier and the contradiction without a wheel-5 223
Let Ω be its projection to A
U 
∩ X. This set is compact and relatively open, since the covering
projection is open. As A
U 
∩ X is clopen in S
U 
∩ X, this gives the desired compact clopen zone
containing Γ. For x ∈ Ω choose the largest t above x passing the test. Locally only finitely many
sheets of the covering can meet the compact passing set, and on each sheet membership is locally
constant. Hence the largest passing lift is a continuous real lift of g on Ω.
It remains to prove the Trace Rule. Take sites x ∈ Ω and x
′ 
/∈ Ω in X with g-separation less
than η and active entries of color i agreeing in their comparisons against all firm post tokens of
that color. Use a passing lift of x and lift x
′ 
within η of it. Denote the corresponding vertices by
v, v
′
. Some P ∈ P has α
P 
(v)̸ = 0, whereas α
P 
(v
′
) = 0.
For each vertex u along P , a difference between r(u, v) and r(u, v
′
) requires different base
comparisons with T
u
. Indeed if both are near, the two real differences in the lift test differ by
less than η and each stays at least η from the cutoff. In particular the bits agree at firm tokens
along P , including center tokens and both endpoints of every AA switch.
Agreement at the firm tokens eliminates the AA and endpoint terms when we compare the
two integrals. To see why both other colors must then occur, let B
j 
, for each j ∈ U \ {i}, be the
sum over switches of the unordered pair ij along P of
∆r(·, v) − ∆r(·, v
′
),
where each change is taken along the oriented switch. Rides make no change, AA switches
contribute no difference, and on switches avoiding i all the bits vanish. The total difference
telescopes to zero, since P is closed or both its endpoints are central. On the other hand, for a
switch of the pair ij in either direction the increment against a vertex of color i equals −s
ij 
∆r.
Thus 
∑
j∈U \{i}
B
j 
= 0, − 
∑
j∈U \{i}
s
ij 
B
j 
= α
P 
(v) − α
P 
(v
′
)̸ = 0.
There are exactly two terms, so both B
j 
are nonzero. For each j a switch of P therefore supplies
active entries i, j at a site of Γ where the i token compares differently against the two given
entries. This is the Trace Rule.
42 The limiting frontier and the contradiction without a wheel-5
We now use the Trace Rule to finish the case with no wheel-5. The nested observers about the
first hole in Proposition 40.2 converge to a frontier whose finite sites are active for both halves.
Near these sites, entries on the carrier will be original occurrences in the physical plane. For
each of two colors the Trace Rule will force the same nontrivial piece of the projected frontier
onto a unit circle. The circles must coincide. At their common center we will find a live pair of
colors that forms the entire reading on a subarc of the circle, contradicting liveness.
42.1 The frontier of the nested disks
Keep the observers Γ
n 
about D
1 
in successive stages n. Write U
n 
for their alternating halves,
Ω
n 
for their zones and b
n 
for their comparisons, with tolerances at most τ
n 
→ 0. Each Γ
n 
meets
a fixed compact path from p
1 
to p
2
. Only finitely many obstacles of either side meet this path.
If an observer meets an obstacle of its side, it is contained in it by connectedness. Its zone is
then the obstacle restricted to X, so the avoidance property prevents reuse of that obstacle on
that side. Consequently Γ
n 
⊂ A
U
n 
for all sufficiently large n.

224 The chromatic number of the plane
Write V
n 
for the bounded open Jordan disk enclosed by Γ
n
. In the one-point compactification
of the carrier plane put
V = 
⋃
n
V
n
, K = ∂V.
Then Γ
n 
converges to K in the Hausdorff metric of the sphere. Indeed V 
n 
⊂ V
n+1
, so all
subsequential limits of points on Γ
n 
belong to V and none belong to V . Conversely, a connected
neighborhood of a point of K meets some V
m 
and contains a point outside V . It must therefore
meet every Γ
n 
with n ≥ m. Compactness gives the asserted convergence. In particular K is a
continuum.
We will need a diameter estimate for every projected observer. Since Γ
n 
encloses the disk of
radius r
1 
about p
1
, the coordinate error gives
diam π(Γ
n
) ≥ diam Γ
n 
− 2ε ≥ 2r
1 
− 2ε > 0. (41)
The proper projection π extends continuously over infinity, and π(K) is a nontrivial continuum.
Indeed K has a finite point by the fixed path, so the claim holds if K contains infinity. Otherwise
the observers eventually lie in a common bounded set and convergence is also Euclidean. Then
(41) gives the same positive lower bound on the diameter of π(K).
Lemma 42.1. Every finite site of K is active for both halves and belongs to none of the zones
Ω
n
. Its palette is live at its projection, and throughout some neighborhood all entries are original
occurrences at their projections. Furthermore, for each compact set B in the physical plane, all
entries along Γ
n 
∩ π
−1
(B) are original occurrences for all sufficiently large n.
Proof. Let x ∈ K be finite. It belongs to X by closedness. Each of the two alternating
subsequences tends to K, and the active parts of the sides are closed, so x belongs to both active
parts. Fix m. Later observers in S
U
m 
miss Ω
m 
by Proposition 40.2. Since the zone is relatively
open in S
U
m 
∩ X, taking limits along that subsequence gives x /∈ Ω
m
.
Suppose that x were tidy, so that some neighborhood used only finitely many tokens. Along
one of the two subsequences choose x
n 
∈ Γ
n 
tending to x and at each such site choose an active
entry for the fixed half. A single token occurs for infinitely many of these choices, and by closed
presence is also active at x. For a sufficiently late repetition,
d(g
2
(x
n
), g
2
(x)) < η, x
n 
∈ Ω
n
, x /∈ Ω
n
.
Using the identical token at x
n 
and x in the Trace Rule of Lemma 40.1 would give a comparison
distinguishing that token from itself. Thus x is not tidy.
By Proposition 34.2(4), the palette at x is live at π(x) and all entries near x are original
occurrences at their projections. Finally, π
−1
(B) is compact. Any sequence of failures over B
along arbitrarily late observers would have a subsequential limit in K there, contrary to the
neighborhood assertion.
42.2 Two comparisons force one circle
We shall apply the Trace Rule to entries of a single color on a subsequence of the observers and
on K. To obtain a common set of points on the two resulting circles, we need these entries to
occur on continua of uniformly positive diameter.
Choose a finite x ∈ K with |M (π(x))| ≤ 3. Indeed every nonempty relatively open part of
a nontrivial continuum contains a nontrivial subcontinuum, as recalled in Section 6.2. Apply
this in the finite part of π(K) and use Fourfold Dust (Lemma 6.5). By Lemma 42.1 the physical

42 The limiting frontier and the contradiction without a wheel-5 225
palette at p = π(x) contains colors from both halves. There is therefore a half U and a color i
with
M (p) ∩ U = {i}.
Choose a closed disk B about p of positive radius so small that no other color of U occurs in B
and its diameter is less than 2r
1 
− 2ε. This uses upper semicontinuity of the physical palette.
Restrict to sufficiently late n with U
n 
= U and choose x
n 
∈ Γ
n 
tending to x. Every point of
π
(Γ
n
) in B has color i, since the observer is active for U and all its entries over B are original
occurrences. Follow the projected loop from π(x
n
) to its first meeting with ∂B, which exists
by (41). This gives a compact connected set L
n 
⊂ B ∩ H
i
. The nonempty compact connected
subsets of B form a compact space in the Hausdorff metric [31]. Pass to a subsequence converging
to a continuum L. Then
p ∈ L ⊂ B ∩ H
i 
∩ π(K), L ∩ ∂B̸ = ∅.
Here the inclusion in π(K) follows from compactness of π
−1
(B) and convergence to K. In
particular L is a nontrivial continuum.
Each L
n 
is contained in a single connected component of H
i
, and the same holds for L. Let
t
n 
and t denote the resulting tokens. Since the active entries of color i at x
n 
and x have original
occurrences at π(x
n
) ∈ L
n 
and p ∈ L, these entries are exactly t
n 
and t. Applying the continuous
component quotient of Section 32.1 to π(x
n
) → p gives t
n 
→ t. Consequently, for all large n,
b
n
(t
n
, f ) = b
n
(t, f ) for every firm post token f of color i. (42)
Indeed each b
n 
agrees with the fixed clopen comparisons against firm tokens. Only finitely many
of these tokens can give a near bit for t or any t
n
. Each such token has an original occurrence at
a crown within distance one of a point of B, and crowns are locally finite by Lemma 12.6. Thus
(42) uses only finitely many fixed clopen tests, even as the tolerances decrease.
For all sufficiently large n the other angles at x
n
, x are less than η apart, and Ω
n 
contains
x
n 
but misses x. The Trace Rule now gives, for each j ∈ U \ {i}, a site y
n,j 
on Γ
n 
with active
entries of colors i, j such that its entry s
n,j 
of color i satisfies
b
n
(s
n,j 
, t
n
)̸ = b
n
(s
n,j 
, t).
One of the two bits is near. Thus q
n,j 
= π(y
n,j 
) stays within 1 + δ of B by the bound on post
positions. By properness we may pass to a common subsequence on which
y
n,j 
−→ y
j 
∈ K, q
n,j 
−→ q
j 
= π(y
j 
)
for both choices of j. The tokens occurring over this compact region range over a compact set
by Lemma 32.9. Passing to limits of the chosen tokens, we obtain entries of colors i, j at y
j 
by
closed presence.
We claim that the same continuum L lies on both unit circles S(q
j 
). Fix either j. The
occurrences of s
n,j 
at q
n,j 
are original for all sufficiently large n, by Lemma 42.1. Fix z ∈ L and
choose z
n 
∈ L
n 
with z
n 
→ z. These are original occurrences of t and t
n
, respectively. We do not
need to fix which of the two bits is near. One is near and the other far, so the Synchronization
Lemma (Lemma 33.5) gives
min{|q
n,j 
− z
n
|, |q
n,j 
− z|} ≤ 1 + τ
n
,
max{|q
n,j 
− z
n
|, |q
n,j 
− z|} ≥ 1 − τ
n
.

226 The chromatic number of the plane
Both distances tend to |q
j 
− z|, so this distance equals one.
Distinct unit circles have at most two common points. Since L is a nontrivial continuum, the
two projected centers q
j 
coincide, say at q. The sites y
j 
themselves need not coincide. Together
they show that M (q) contains all of U . Each of them also has an active entry from U 
c
. As the
physical multiplicity is at most four by Theorem 10.1 and Corollary 27.2, there is exactly one
color v of U 
c 
at q. Either limit site has a live palette at q containing i, v, so the pair {i, v} is live
there.
As a nontrivial connected subset of S(q), the set L contains a nondegenerate arc. Every point
of this arc has color i and also a color of U 
c
. Indeed each point has a preimage in K, where an
active entry of U 
c 
gives an original occurrence by Lemma 42.1. Regular points are dense on the
circle (Section 6.4), so we can take a regular subarc. Its reading has at least two colors, and
hence lies inside M (q) by the Clean Arc Rule (Lemma 6.10). The disk B excludes U \ {i}, and v
is the only color of M (q) outside U . The reading is therefore exactly {i, v}. This contradicts
liveness at q by Definition 6.2, and rules out the case with no wheel-5.

227
Part VII
The obstruction from icosahedral transport
Return to the skeleton of Part V and suppose there is a wheel-5. Its center and the five labels
in cyclic order around it match a vertex and its neighbors on an icosahedron with antipodes
labeled alike. To follow a path on the icosahedron we would like to move from each skeleton
vertex to a neighbor with the next required label. The labeling alone gives no rule for choosing
this neighbor when there are several, or even a guarantee that one exists.
We will transport finitely supported functions indexed by skeleton vertices, distinguishing
individual spokes at the wheel centers. We then choose a linear functional that reads a value
at one spoke of the wheel and transport it along all paths. A signed count will show that each
resulting functional still reads a value somewhere on the skeleton. These functionals give rise to
an infinite triangular surface over the icosahedron. We will show that its vertices have valence
five or ten, with no two vertices of valence ten adjacent. Such a surface must be finite.
43 Voices on the truncated icosahedron
Fix a wheel-5, called the seed. By the Seed Survival Lemma 36.6 we may choose a skeleton
containing its center. The Shield Rule (Lemma 36.5) confines tricolor faces at its neighbors, and
at vertices comparing near to those neighbors, to the seed’s good triples. We will propagate this
restriction to every tricolor face of the skeleton. The same argument gives the transport law
needed to construct a triangulated surface in Section 44.
The terms port, signal and voice in this part refer to the linear construction below, indepen-
dently of the combinatorial data of Part III.
43.1 The icosahedral pattern
Label the antipodal pairs of vertices of an icosahedron I by the six labels of the skeleton. Give
one pole the seed’s center label a and arrange the other labels around it in the seed’s cyclic order,
say 0, 1, 2, 3, 4. The good triples are exactly the label sets of the triangles of I. Indeed, the two
pentagons between the poles are staggered. The vertex of the second pentagon adjacent to r and
r + 1 of the first is antipodal to r + 3, with indices modulo five. Thus the triples at the poles
have the form {a, r, r + 1}, and those away from the poles have the form {r, r + 1, r + 3}, as in
Figure 32.
By symmetry, we may use any vertex i of I as pole in this description. The five vertices of its
link carry all five other labels once each. In particular, the bad triples avoiding the label of i are
precisely the blocks of three consecutive labels in this link. We use i, j, ℓ for vertices of I and also
for their labels when speaking of the skeleton. A skeleton label has two lifts to I, one at each of
a pair of antipodes. Once the lift i is chosen, each other label has a unique lift adjacent to i.
A skeleton vertex is coherent if no incident face has a bad triple. We call a wheel center in the
skeleton a center and every other vertex a normal. Recall from Section 34.2 and Proposition 36.3
that the faces at a center are triangles between successive spokes. The labels of its neighbors run
around a simple three- or five-cycle 2k times, where k is odd. We call k the multiplicity of the
center. The seed is coherent by the definition of good triples. Conversely, at any coherent center
of label i the simple cycle lies in the link of i and hence is the entire five-cycle, up to reversal.
Thus every coherent center belongs to a wheel-5 to which the Shield Rule applies with the same
good triples.

228 The chromatic number of the plane
a
0
3
1
4 
2
0
3 
1
4
2
i
j 
ℓ
ij
ji
jℓ ℓj
ℓi
iℓ
turn
across
Figure 32: At left, the icosahedron with the open star of the opposite pole removed. The shaded triangles
represent the two types of good triples, a01 at the pole and 013 away from it. At right, truncating a
triangle of I gives its six gates. The path from ji to ℓi through jℓ and ℓj uses two turns and one step
across.
43.2 Gates and ports
When comparing an edge with a face, the Edge–Face Rule makes an exception for opposite spokes
of a center. We will record the label we wish to move toward and, at a center, the individual
spoke used to reach that label. A gate ij is an ordered edge of I, based at i and facing j. There
are two kinds of step between gates. We can go across from ij to ji, or turn from ij to iℓ for
a triangle ijℓ of I. This is the graph of the truncated icosahedron. The turns at one vertex
of I give a pentagon, and each triangle ijℓ gives a hexagon with alternating steps as shown in
Figure 32.
At gate ij define the following set of ports in the skeleton. Every normal of label i gives one
port, even if it has no neighbor of label j. Each center of label i gives one port for each of its
spokes to a neighbor of label j. A center of multiplicity k therefore gives 2k ports if j occurs in
its cycle, one per lap, and none otherwise. The gate is part of the data, even though antipodal
gates index their ports by the same vertices and spokes.
At each gate define a symmetric matrix B on its ports. On normals use the near comparison
of Section 36. Each center forms an isolated block, with all entries one except for zeros between
opposite spokes. Thus on a nonempty center block
B = J − P,
where J has all entries one and P is the permutation matrix of opposition. The name B will
refer to the matrix at the gate in use.
An edge e of the skeleton with labels i, j connects a port p
e 
at ij to a port q
e 
at ji. A face
containing both labels also specifies ports at the two gates for each occurrence of the respective
labels. At a center we take the spoke in that face with the specified other label, which exists
since the face is a triangle. The Edge–Face Rule (Lemma 36.4) now reads
B(p, p
e
) = B(q, q
e
) (43)
for any such ports p, q of the face. The same equality holds when p, q come from a second edge.
The face need not have an edge joining the chosen occurrences.

43 Voices on the truncated icosahedron 229
43.3 The signed degree
Equation (43) lets us match a contribution at one end of an edge with the same contribution at
the other end. To distribute a value at a vertex among the incident edges without choosing a
preferred edge, we will count them with signs.
Orient the plane of the skeleton and the surface of I. In each surface take the positive order
around a vertex to be the boundary orientation of a small disk about it. At a coherent skeleton
vertex of label i, read the opposite endpoints of the incident edges in this order. Their labels
give a closed walk in the link of i. Consecutive equal labels give pauses, and distinct consecutive
labels give link edges because the intervening face has a good triple.
At a coherent normal let m be the signed winding number of this walk around the oriented
link. It can be zero when the steps cancel. At a coherent center the winding is ±2k. Use just its
sign for m, since each lap already has a separate port at a given gate. Call m the degree and
use it at each port of the vertex. Replacing i by its antipode changes the sign of m, since the
antipodal map reverses the orientation of I.
For a triangle ijℓ of I, call any face F of the skeleton with this label set an ijℓ face, regardless
of the length of its boundary walk. For each occurrence e of an edge with labels i, j on this walk,
write ε(F, e) = +1 if the positive boundary walk of F traverses these labels in the direction of
the positive boundary of the target triangle, and −1 otherwise. The sign is the same for both
endpoints of the occurrence. We count edge occurrences with multiplicity throughout.
Lemma 43.1 (Degree formula). At a port p of a coherent vertex at gate ij, either triangle ijℓ
incident to the edge of I gives
m(p) = 
∑
F
∑
e of labels i,j on ∂F
p
e
=p
ε(F, e), (44)
where F ranges over the ijℓ faces.
Proof. At a normal, group the terms by corners at the vertex. A corner with two edges to j
contributes opposite signs, and one with two edges to ℓ contributes nothing. A corner between
edges to j and ℓ contributes the signed step across the link edge jℓ. Indeed, if (i, j, ℓ) is positively
oriented, a positive step from j to ℓ around the vertex means the positive face walk enters via ℓ
and leaves via j, giving sign +1 on the ij edge. Reversing the step gives −1. Every such step
occurs on an ijℓ face. The net number of traversals of this one oriented link edge is the winding
number. At a center, exactly one of the two corners on the specified spoke has third label ℓ, and
its contribution has the sign of the lap.
43.4 Signals and the transport problem
A signal at a gate is a finitely supported real vector X indexed by the ports there. Its entries
are charges. A charge at a port p
′ 
contributes to every port p with B(p, p
′
) = 1. The resulting
amplitudes are
f (p) = 
∑
p
′
B(p, p
′
)X(p
′
), f = BX.
They too have finite support, by the bounded range of comparison and local finiteness.
We want to preserve amplitudes across every skeleton edge of the given label pair. The degree
formula suggests how to distribute the charges. Fix a scale λ > 0. At a coherent port p give
each edge occurrence in (44) the signed contribution ε(F, e)f (p)/λ. The total is m(p)f (p)/λ.
We require this total to recover the original charge X(p).

230 The chromatic number of the plane
We must also control where the degree formula is available. A fault of a signal is a bad triple
occurring on a face incident to a vertex where at least one port has nonzero amplitude. We
record the triple itself, so several faces can witness the same fault. A signal is fault-free exactly
when its amplitudes vanish at all incoherent vertices.
Definition 43.2. A voice is a fault-free signal satisfying
λX(p) = m(p)f (p) (45)
at every coherent port p, with X(p) = 0 at every incoherent port. Here coherence of a port
means coherence of its vertex.
Thus at an incoherent port we require both the amplitude and the charge to vanish. The
voices at a gate form a real vector space. They have a natural linear transport on turns. To turn
from ij to iℓ, keep the normal coordinates unchanged. At a coherent center match each spoke to
j with its adjacent spoke to ℓ and carry the charge along this bijection. It preserves opposition,
hence also amplitudes. At incoherent centers use zero throughout, even if the two port counts
differ. This preserves the degree at coherent ports and gives an isomorphism with inverse the
reverse turn.
Theorem 43.3 (Voice Theorem). All vertices of the skeleton are coherent. For every λ > 0
there are linear isomorphisms of voice spaces across the gates ij, ji, inverse to one another in
the two directions. They have the following properties.
1. Transport around the hexagon of any triangle of I, using the turn maps above, is the
identity.
2. On going across from ij to ji, the source amplitude at p
e 
equals the destination amplitude
at q
e 
for every skeleton edge e of labels i, j.
We will use (43) to match amplitudes by assigning equal signed contributions to both ends of
an edge. We must arrange for these contributions to reproduce the given charges and prevent
nonzero amplitudes from reaching incoherent vertices.
43.5 Tuning a hexagon
Fix a triangle ijℓ of I. Our first step is to allow arbitrary real values s(F ) on the ijℓ faces of the
skeleton, only finitely many nonzero. We will then determine when these values are reproduced
as amplitudes. At each of the six gates form the signed sum of Lemma 43.1 with each occurrence
weighted by s(F )/λ. For example, the signal at ij is
X
ij 
(p) = 
1
λ
∑
F
∑
e of labels i,j on ∂F
p
e
=p
ε(F, e) s(F ). (46)
This formula uses all ports, coherent or otherwise. We write f
ij 
= BX
ij 
, and similarly for the
other gates.
Lemma 43.4 (Agreement on the hexagon). For arbitrary such face values the following hold,
with the same statements for any permutation of i, j, ℓ.
1. On the turn between ij and iℓ, the charges and amplitudes agree at each normal and at
spokes paired by an ijℓ face. At a center with no such face they vanish on both sides. The
two signals have the same faults.

43 Voices on the truncated icosahedron 231
2. Across ij, ji, on any face containing labels i, j, all the amplitudes at its ports for these two
gates agree. The amplitudes also agree across every edge of these labels. The two signals
have the same faults containing both labels.
Proof. For the turn, consider one contributing face at a normal. The corner calculation in
Lemma 43.1 gives equal signed counts for the two gates already on this face. A mixed corner
contributes the same sign at the two gates, and a corner with identical other labels gives zero
net contribution at both. This argument needs no coherence.
At a center of label i incident to an ijℓ face, the labels j, ℓ are adjacent in its repeated simple
cycle. Hence all spokes toward j are paired bijectively with spokes toward ℓ by those faces. The
two contributions from each such face agree. The pairing commutes with opposition, since the
shift by half the full list of spokes preserves every label and takes adjacent pairs to adjacent pairs
(Section 34.2). At any remaining center both blocks have zero charge, even if one of them is
empty. Applying B preserves all these agreements, so the vertices carrying a nonzero amplitude
are the same on both sides of the turn. This gives the claim about faults.
For the across step, fix an occurrence (F, e) contributing to (46). It adds equal charges at p
e
and q
e
. For ports p, q of any face with both labels, its contributions to their amplitudes are
B(p, p
e
) 
ε(F, e)s(F )
λ 
and B(q, q
e
) 
ε(F, e)s(F )
λ 
.
These agree by (43). Summing proves the assertion on faces, and the same calculation applies to
edges.
If a fault at ij contains both labels, take a face with that triple at a vertex with nonzero
amplitude. At a normal the port is unique. At a center, cycle repetition lets us choose a face of
the same triple using the very spoke with nonzero amplitude. Thus the agreement on this face
produces the fault at ji as well. The reverse implication follows by symmetry.
On each ijℓ face there is consequently one common amplitude at all its ports for all six gates.
Indeed, the across equalities give one value for each pair of labels and the turns equate these
three values. Call the hexagon tuned if this common amplitude is s(F ) on every such face.
In a tuned hexagon every fault-free signal is a voice. For each port p the terms of (46) use
s(F ) = f
ij 
(p). At a coherent vertex the degree formula gives (45), and at an incoherent vertex
fault-freeness makes every contribution zero. Moreover, a turn from a voice in a tuned hexagon
gives precisely its turn transport, by Lemma 43.4.
Lemma 43.5 (Tuning Lemma). A voice at any one gate of the hexagon determines a unique
choice of face values giving a tuned hexagon with that voice at the specified gate.
Proof. 
Let the given voice be at ij. On any face containing both labels i, j, the voice amplitude
is constant among the ports at ij. Indeed, every port carrying nonzero charge has nonzero degree,
hence is used by an edge of labels i, j by Lemma 43.1. Apply (43) to that edge, keeping a port
of the face on the j side fixed. The comparison with the charged port is constant over the i side.
Sum over the charged ports to get constancy of amplitude.
For each ijℓ face this forces the choice of s(F ). These values have finite support by local
finiteness and finite amplitude support. Substitution in (46) recovers the given charges by the
degree formula and the voice equation, with zero contributions at incoherent vertices. The
resulting hexagon is tuned, since its common amplitude on each face is already the prescribed
one at ij.

232 The chromatic number of the plane
43.6 Sending a voice across an edge
From a voice at ij, choose either triangle of I incident to this edge and use its tuned hexagon
to obtain a signal at ji. We call this operation sending. It is linear by the construction in the
Tuning Lemma. Do the two triangles of I give the same signal? If they do, is that signal a voice?
Lemma 43.6. The two choices of triangle give the same signal at ji.
Proof. 
Assign to every skeleton face containing both labels the common source amplitude on it,
as in the proof of the Tuning Lemma. Form the sum (46) at ji using all these faces, now with a
single sign convention throughout. Give sign +1 to a traversal from i to j in the positive face
walk, and −1 to the reverse. The total at each destination port is zero. Indeed, on the two sides
of each edge we use the same source amplitude at p
e 
and opposite signs, even if the two sides
belong to the same face.
Each bichrome face contributes zero on its own, by cancellation at each j corner, since it
contains no center. A face with a bad triple has zero source amplitude. The only remaining faces
have the triples of the two target triangles. Their positive boundary orientations give opposite
directions on the shared edge. Thus the sum just shown to vanish is, up to sign, the difference of
the two proposed signals.
We can now send a voice unambiguously, and the output agrees in amplitude across every
corresponding edge. By tuning, the sole remaining obstruction to obtaining a voice is the presence
of faults.
43.7 Clearing faults
Fix a voice at a gate based at i. For each of the five neighbors j of i in I, make any sequence of
turns at i ending at ij, then send to ji. Call j a destination. Different turn paths can permute
the spokes of a center. We use the Shield Rule to show that these choices have no effect on the
faults at a destination. We will then see that any fault must occur at three destinations together.
First suppose the voice is supported on centers. All nonzero source amplitudes then occur
on coherent centers, since the center blocks are isolated. A nonzero term in a send comes from
a face with nonzero source amplitude, so the edge contributing that term starts at a coherent
center. Destination charges are therefore supported on normal neighbors of such centers. A
nonzero destination amplitude requires near comparison with at least one of these neighbors.
The Shield Rule makes every such vertex coherent. Thus there are no destination faults.
For a general voice the difference of two turn transports to ij is a voice supported on
centers, since turns fix normals. By linearity, the two resulting destination amplitudes agree
on all incoherent vertices. This proves the asserted independence. Call a voice clear if all five
destinations are fault-free. Clarity is invariant under turns.
Lemma 43.7. If a fault T occurs at a destination of a voice based at i, its three labels are
consecutive in the link of i, and it occurs at all three of those destinations. In particular, a voice
is clear if any three destinations are fault-free, or even if two nonconsecutive destinations are
fault-free.
Proof. A fault T at ji contains j and cannot contain i, by the across agreement of Lemma 43.4
with the fault-free source at ij. Thus T is a consecutive block of three in the link of i. Let ℓ be
adjacent to j in this block. Use the tuned hexagon of ijℓ starting from the voice turned to ij. It
also gives the tuned hexagon of the turned voice at iℓ, by uniqueness. Thus its signals at ji and

44 The orbit of an evaluation and positive curvature 233
ℓi are the sends for the two destinations with these turn choices. Along the path
ji 
turn
−−→ jℓ 
across
−−−→ ℓj 
turn
−−→ ℓi
in Figure 32, the fault persists by Lemma 43.4, since it contains both j and ℓ. This argument
applies even when the intervening signals have faults. Independence of turn choices now lets us
repeat the argument along the block. The final assertion follows because the complement of a
consecutive triple in a pentagon is a consecutive pair.
Lemma 43.8. Sending a clear voice gives a clear voice.
Proof. Suppose we send from ij to ji, and write ℓ, r for the third vertices of the two triangles of
I incident to ij. Both tuned hexagons at the starting gate consist entirely of voices. Indeed, in
each hexagon we have the starting voice and its turn, then two fault-free sends by clarity, and
their turns give the remaining two voices.
At ji these same two hexagons are still the uniquely tuned ones. They give a fault-free send
back to i and, after turning to jℓ or jr, fault-free sends to ℓ and r. These three destinations are
therefore fault-free for all turn choices. Lemma 43.7 gives clarity at ji.
43.8 Propagation from the seed
Proof of Theorem 43.3. For any coherent center c of multiplicity k, choose the vertex i of I
bearing its label at which its degree is positive. At any gate ij there, take
λ = 2k − 1, X(p) =
{
1 if p belongs to c,
0 otherwise. 
(47)
The block has 2k ports, each with one opposite, so the amplitude is 2k − 1 throughout the block
and zero elsewhere. Since m = 1 at these ports we have a voice. It is clear by the center-supported
case of Section 43.7.
Apply this construction at the seed and fix the resulting λ. We claim that at every skeleton
vertex there is some gate and a clear voice with nonzero amplitude at a port of that vertex.
Whenever the claim holds at a vertex, the vertex is coherent. To pass along any edge out of it,
turn to face the label at the other end. At a normal this leaves the amplitude unchanged. At a
center each full circuit of turns moves the port by one lap of the repeated cycle. These circuits
act transitively on the ports of the block, so we can arrange nonzero amplitude on the particular
spoke of the edge. Now send across. Lemmas 43.4 and 43.8 preserve the nonzero amplitude along
that edge and the clarity of the voice. Connectedness proves the claim and therefore coherence
everywhere.
Return to arbitrary λ > 0. Faults are now impossible. Every signal of a tuned hexagon is a
voice, and from any one of them the Tuning Lemma recovers that same hexagon. Thus sending
back is inverse to sending across, and transport around a hexagon is the identity. Agreement
along the edges is the across assertion of Lemma 43.4.
44 The orbit of an evaluation and positive curvature
We continue under the assumption that the skeleton contains a wheel-5 center. The Voice
Theorem (Theorem 43.3) gives invertible transport along every path of gates. We use the induced
transport of linear functionals to construct a surface over the icosahedron I. The surface inherits
the infinitude of the skeleton. Its vertices have valence five or ten and no two of valence ten are
adjacent. A positive curvature argument rules out such an infinite triangulation.

234 The chromatic number of the plane
44.1 Transport of evaluations
For a given λ > 0, write V
g 
for the voice space at a gate g. Each port p at g defines an evaluation
ev
p 
∈ V 
∗
g 
, ev
p
(X) = (BX)(p).
When a turn or an across step transports voices by an isomorphism T : V
g 
→ V
h
, we transport a
functional ϕ at g to ϕ ◦ T 
−1 
at h. This preserves its value on each transported voice. We keep
track of the gate as part of the data of a functional. Since transport around each hexagon is
trivial, we have a local system on the truncated icosahedron with the interiors of the pentagons
removed. A tour around a pentagon can permute the ports of a center.
Choose any skeleton center, let k be its multiplicity and set λ = 2k − 1. Choose the lift of
its label to I at which the degree is positive, and fix one of its ports p
0 
at a gate there. Let
O be the orbit of ev
p
0 
under transport along all finite paths of gates. The voice with unit
charge throughout this center block and zero elsewhere gives amplitude 2k − 1 at p
0
, as in (47).
Consequently every functional in O is nonzero.
We need two assertions about this orbit. First, at every skeleton vertex we can find a port
representing an element of O. Second, every element of O must have a representative somewhere
on the skeleton. For the first assertion we choose paths following actual skeleton edges. For the
second we must handle arbitrary paths of gates.
Lemma 44.1. For every choice of starting center the orbit O is infinite.
Proof. Each nonzero functional at a gate is the evaluation of at most finitely many ports. Indeed,
choose a voice on which it is nonzero. All those ports belong to the finite support of the amplitude
of this voice.
On the other hand, every skeleton vertex has a port at some gate whose evaluation belongs
to O. To see this, propagate the assertion along a skeleton edge from a vertex where it holds.
At a normal, turns keep the vertex fixed and can bring us to the gate facing the label at the
other end of the edge. At a center, successive turns run through the entire repeated cycle of
spokes, so we can reach the particular spoke of the edge. In both cases the turns carry the given
evaluation to the evaluation at the desired port. The across step now carries it to the evaluation
at the opposite endpoint by the edge agreement of Theorem 43.3. The result follows from the
connectedness and infinitude of the skeleton (Proposition 36.3).
Lemma 44.2. Every center has multiplicity one.
Proof. If a center had multiplicity k > 1, start there, so that λ > 1. Consider the charges of any
voice in any center block. On that block B = J − P , where J is the all-ones matrix and P is the
permutation matrix of opposition. Both preserve the orthogonal complement of the constants,
on which J vanishes. Projecting the voice law in Equation (45) to this complement gives
λX
⊥ 
= −mP X
⊥
.
Here |m| = 1, so taking norms gives X
⊥ 
= 0. Thus every voice is constant on each center block.
A pentagon tour now fixes every voice, since it fixes normals and merely permutes ports
within each center block. The hexagon tours also act trivially. Filling both types of faces of the
truncated icosahedron gives a sphere. By the cellular presentation of its fundamental group,
transport along a path therefore depends only on its endpoints. There can be at most one
element of O at each of the finitely many gates, contrary to Lemma 44.1.

44 The orbit of an evaluation and positive curvature 235
44.2 Conservation of signed mass
We now have λ = 1. Each center block consists of two opposite ports, so B is the identity on
that block. At a center of negative degree the voice equation forces both charges to vanish. At
a center of positive degree the unit vector at either port is itself a voice whose amplitude is
that same unit vector. Thus the evaluation at such a port is nonzero and is distinct from the
evaluation at every other port of its gate.
It remains to represent every element of the orbit. A gate path may require an across step
toward a label missing at our chosen representative. We therefore count all representatives with
signs. The sum will stay equal to one even though the representatives need not be unique.
Lemma 44.3 (Mass Lemma). At any gate g, every ϕ ∈ O at g satisfies
M
g
(ϕ) := 
∑
p: ev
p
=ϕ
m(p) = 1,
where m(p) is the degree at the port p. In particular, every element of the orbit is an evaluation.
Proof. The sum is finite by the finite-support argument of Lemma 44.1. Its value at the starting
evaluation is one by the unit-vector test above. Turns carry ports bijectively to ports and preserve
both their degrees and the correspondence of their evaluations.
For an across step from ij to ji, write ψ for the transport of ϕ. Use the same oriented triangle
ijℓ of I in the degree formula of Lemma 43.1 at both gates. Expanding the two sums M
ij 
(ϕ) and
M
ji
(ψ) gives identical signed edge occurrences. Indeed, for each occurrence of an edge e of labels
i, j on an ijℓ face F , edge agreement and invertibility give ev
p
e 
= ϕ if and only if ev
q
e 
= ψ. The
sign ε(F, e) compares the traversal of this edge on F with its direction on the oriented triangle,
and so is the same at both ends. This proves conservation across and hence along every path.
44.3 The surface of the orbit
Every element of O is a nonzero evaluation by our choice of starting voice and the Mass Lemma.
If it is represented at a normal, it returns after one pentagon tour. If it is represented at a center,
the degree there must be positive. One tour advances by five spokes in a cycle of ten and thus
exchanges the two opposite ports. Their evaluations are distinct by the unit-vector test, giving
period exactly two. In particular these alternatives are disjoint.
Construct a triangular surface Σ over I. Regard each element of O at a gate g as a lift of g,
with turns and across steps between lifts given by transport.
• The vertices of Σ are the cycles of successive turns in a fixed sense. It takes five turns to
return to the same base gate, so the cycles have length five or ten according to the period
above.
• Each pair of lifts joined by an across step gives one edge. Its endpoints are the turn cycles
containing the two lifts.
• For each triangle of I lift its hexagon of gates by transport. Every lift closes after one
circuit by Theorem 43.3. Attach a triangle along the three edges given by the across steps
of each lifted circuit, counting the circuit up to choice of start and direction.
The three vertices of a lifted triangle have distinct images in I. For a hexagon incident to
g, prescribing a lift of g determines a unique lifted circuit, since transport is invertible and the
hexagon acts trivially. Thus each edge belongs to two triangles, one over each of the two adjacent

236 The chromatic number of the plane
0 
1
2
3
4
0
1
2
3
4
Center, two circuits
0
1
23
4
Normal, one circuit
Figure 33: The link of a vertex of valence ten projects twice around its icosahedral link, and the link at
valence five projects once. Numbers indicate positions in the base link and solid dots mark centers. At a
normal, even two center neighbors leave a triangle with three normals, shown between positions 3 and 4.
base triangles. At a vertex there is exactly one corner for each turn between consecutive gates of
its cycle. Hence the link is that finite cycle, and Σ is a surface without boundary with a locally
finite triangulation, allowing parallel edges. Its projection to I is a covering away from vertices,
with local degree one or two at the vertices. The surface is connected by the definition of the
orbit. It has infinitely many vertices because the orbit is infinite and each turn cycle has length
at most ten.
Call the vertices of valence ten centers of Σ and the vertices of valence five normals. No two
centers are adjacent. In fact, at every gate of a ten-cycle the functional is the evaluation at
a skeleton center. The across step takes it to the evaluation at the neighbor on that spoke, a
skeleton normal by Proposition 36.3. The corresponding turn cycle therefore has length five.
44.4 Positive curvature
A center is incident to ten triangles. To give it positive angle defect we shall make its corners
smaller than 36
◦
, at the cost of larger angles at neighboring normals. The separation of the
centers bounds this cost, as Figure 33 illustrates.
Lemma 44.4. Let a connected surface without boundary have a locally finite triangulation in
which each triangle has three distinct vertices and each vertex has valence five or ten. Parallel
edges are allowed and counted with multiplicity. If no two vertices of valence ten are adjacent,
then the triangulation is finite.
Proof. 
Call the two types of vertices normals and centers as above. Give every edge between
normals length s and each edge incident to a center length s/(2 sin 17
◦
). For sufficiently small s > 0
these lengths determine spherical triangles on the unit sphere. Glue the triangles isometrically
along their common sides. As s tends to zero, their angles tend to the Euclidean comparison
angles. These are 60
◦ 
in a triangle of normals, and 34
◦ 
at the center and 73
◦ 
at the two normals
in a triangle with a center. In the link of a normal, center neighbors cannot be consecutive, so at
most two of the five positions are occupied by centers. Hence the limiting angle sums at a center
and at a normal are bounded respectively by
10 · 34
◦ 
= 340
◦
, 4 · 73
◦ 
+ 60
◦ 
= 352
◦
.
Fix s small enough that every angle sum is strictly below 360
◦
.
We prove a diameter bound directly, in the spirit of the smooth Bonnet–Myers theorem [30].
The intrinsic length metric has ordinary spherical charts off the vertices and spherical cone charts

44 The orbit of an evaluation and positive curvature 237
at the vertices. It induces the surface topology, since a path from a chart center to the exterior
of the chart must first traverse a positive radial distance.
This metric is proper. For each closed triangle take the finite patch of all closed triangles
sharing a vertex with it. The triangle lies in the interior of the patch. By compactness its
distance within the patch to the patch boundary is positive whenever that boundary is nonempty.
There are only finitely many patch types, by the valence bound and the two triangle shapes.
Thus some uniform r > 0 works for all triangles, in the sense that a path of length less than
r starting in a triangle stays in its patch. Subdividing paths into such pieces puts any ball of
radius R in a finite union of triangles, using paths of length at most R + 1 from its center. In
particular closed balls are compact.
Any two points can now be joined by a shortest path, by applying Arzelà–Ascoli to a sequence
of paths of lengths tending to the distance, parametrized at constant speed on [0, 1]. Their images
lie in a common compact ball, and length is lower semicontinuous under uniform convergence. A
shortest path has no vertex in its interior. Indeed, in a cone chart a minimizing path to the apex
must approach along a radius, since length dominates radial displacement with equality only for
radial motion. The two radii of a passage through a vertex bound a sector of angle less than π
on at least one side, giving a strict shortcut.
Suppose a shortest path has length greater than π. Take a subarc of length π strictly inside
it. In spherical charts this subarc is locally a great circle, so it develops to a semicircle. A small
rotation about the axis through its antipodal endpoints fixes both endpoints and preserves length.
This variation lifts back to the surface. Indeed, subdivide the subarc into finitely many pieces in
spherical charts, aligning each successive chart with the previous one on a neighborhood of the
switching point by a spherical isometry. For a sufficiently small rotation each piece stays in the
corresponding chart image and each switch stays in the chosen overlap. We obtain a path of the
same length with a corner at the join to the unchanged part of the path. Shortening this corner
contradicts minimality.
Thus the diameter is at most π. The bounded-ball argument puts the whole surface in a finite
union of triangles.
Applying Lemma 44.4 to Σ contradicts Lemma 44.1, since every vertex of Σ accounts for at
most ten elements of O. This excludes the wheel-5 case.
Conclusion of the proof of Theorem 1.1
A weak measurable six-coloring would give the regular cover with persistence chosen in Section 5.
Parts I–IV classify its exceptional junctions. Part V constructs the maps used in both cases,
with a surviving center for any prescribed wheel-5. If there is no such wheel, Section 42 gives a
contradiction on the limiting contour. If there is one, Section 44 gives a contradiction on the
surface of the orbit.
Thus there is no weak measurable six-coloring. Equivalently, in every Lebesgue measurable
six-coloring the monochromatic unit pairs have positive measure for the completed product of
area and normalized arc length. By Theorem 5.1 there is no unrestricted proper six-coloring.
Proposition 3.1 gives a proper Borel seven-coloring, completing the proof. □

238 The chromatic number of the plane
44.5 Sharp bounds for the auxiliary surface
For the contradiction we needed only the finiteness of the surface. How large can a triangulation
satisfying the local valence conditions be? We answer this question without imposing any
transport hypothesis.
Remark 44.5 (Total curvature). An alternative proof of Lemma 44.4 uses the Euclidean comparison
triangles and the total-curvature bound of DeVos and Mohar [8, Theorem 1.3]. On the universal
cover the lifted Euclidean triangulation is tame, meaning that distinct vertices have a uniform
positive separation. Indeed, the minimum altitude of the two triangle shapes gives a positive
lower bound on the length of a path from a vertex to any other vertex, since the path must reach
a side opposite the starting vertex. There is no negative curvature, and every vertex contributes
at least 8
◦ 
of angle defect. The total curvature is at most 4π, so the cover and hence the original
triangulation are finite.
We can be more precise by using the cyclic orders in the links. The key point is that two
kinds of edges cannot alternate in a link of odd length.
Proposition 44.6. Consider a connected surface without boundary with a locally finite triangu-
lation as in Lemma 44.4, except for the following valence conditions. Designate an independent
set of vertices as centers. Each other vertex, called a normal, has valence at most five. If the
centers have valence at most ten, there are at most 72 vertices in all. If they have valence at
most eleven, there are at most 84. Both bounds are sharp. Allowing valence twelve at centers
admits an infinite example.
Proof. For the bound of eleven on center valences, replace 17
◦ 
by 16
◦ 
in the edge lengths in
Lemma 44.4. The limiting angle sums are at most 11·32
◦ 
= 352
◦ 
at centers and 4·74
◦ 
+60
◦ 
= 356
◦
at normals. Indeed, at a normal of valence five at least one triangle has three normals, and at
lower valence there are at most four angles. The same diameter argument gives finiteness.
Write C, N for the numbers of centers and normals, e for the number of edges incident to
centers and h for the number of centers of valence eleven. Count incidences with multiplicity. Set
D = 2N − e, L = 
∑
v normal
(5 − deg v).
Both are nonnegative, since a normal has at most two center neighbors in its cyclic link. We
claim that h ≤ D + 2L.
Each position in a link corresponds to one incident edge, even when the same neighbor occurs
several times. In the link of a center mark an edge if the triangle across it also contains a center.
Consider a normal of valence five with two center incidences. Its own cyclic link has the form
c
1
, a, c
2
, b, d, where c
1
, c
2 
are centers, possibly equal. At the position of this normal in the link of
c
1
, the two incident link edges have different marks. The third vertices across them are c
2 
and b.
At the incidence with c
2 
the third vertices are c
1 
and d, again giving different marks. Thus an
eleven-cycle, on which the marks cannot alternate, needs at least one exceptional position. A
normal with at most one center incidence accounts for at most one such position and contributes
at least one to D. A normal with two center incidences and valence at most four accounts for at
most two and contributes at least one to L. This proves the claim.
Summing six minus the valence and using Euler’s formula gives
12 ≥ 6χ = N + L + 6C − e = 6C − 
1
2 
e + 
1
2 
D + L ≥ C + 
1
2 
(D + 2L − h) ≥ C,
since e ≤ 10C + h. Thus C ≤ 12, and N ≤ 12 + e − 6C gives N ≤ 60 when e ≤ 10C and N ≤ 72
in general.

44 The orbit of an evaluation and positive curvature 239
Decagons 
Eleven-sided faces
Figure 34: A triangular face of the truncation and the three adjacent centers. The red dots mark the
centers. We show only their spokes to the boundary of the triangle. On the right each new midpoint has
two old neighbors, two new neighbors and one center.
For equality at 72, truncate a regular dodecahedron and cone each of the twelve decagons
from a new center. Each of the sixty vertices of the truncation lies on two decagons and gains
two neighbors, raising its valence from three to five.
For equality at 84, choose four vertices of the original dodecahedron meeting every face once.
In the dual icosahedron take poles p, q and pentagons u
i
, v
i 
around them, respectively, with v
i
adjacent to u
i
, u
i+1 
as in Figure 32. The four faces below partition the twelve vertices.
pu
0
u
1
, u
2
u
3
v
2
, u
4
v
3
v
4
, qv
0
v
1
.
Their dual vertices give the desired choice. After truncation, subdivide each of the four corre-
sponding triangles by joining its three side midpoints (Figure 34). Each decagon acquires exactly
one new vertex. Cone the resulting eleven-sided faces. The sixty vertices of the truncation retain
their valence five, and the twelve new midpoints each have four neighbors before coning and five
afterwards.
Finally, truncate the regular hexagonal tiling of the plane and cone every dodecagon. The
new centers have valence twelve, and every other vertex again has valence five.
The example with 72 vertices retains one further feature of the orbit surface. It admits a
map to the icosahedron that takes each triangle bijectively to a face and has local degree two
at the centers and one elsewhere. To see this, identify one oriented face with a face of the
icosahedron and extend across each edge to the other incident face. As we go around a vertex
the ordered target face repeats every five steps. A full circuit of five or ten steps therefore
restores the original identification. The boundaries of the dual faces normally generate all loops
in the dual graph, since attaching these faces gives the sphere [18, Proposition 1.26(a)]. The
identification is therefore independent of the path taken. The links go around once or twice as
claimed. The covering away from the vertices has degree seven, since the triangulated sphere has
2(72 − 2) = 140 faces and the icosahedron has twenty.

240 The chromatic number of the plane
A Reproducing the finite checks
The finite checks enter the proof in two ways. The SAT solver checks deductions as it runs. A
certified negative answer proves that no model satisfies the given assumptions. For the table
reductions, the preservation lemmas show that every realized configuration retains compatible
representatives. Once all its representatives disappear, a configuration is impossible.
A.1 Execution and recorded results
The supplement in verification/ contains the programs, the data file spines and the script
verify.sh. Work in a fresh writable copy of this directory. The script creates or replaces solver,
book and bandtest there.
Use Linux x86-64 with Bash, CPython, Rust and their standard libraries. Use UTF-8.
Both runs used the fork start method for Python multiprocessing. Allow file access, pipes,
subprocesses, process pools and threads. The computation runs offline. With rustc, python3,
sha256sum and env on the search path, run
sha256sum -c original.sha256 && env -u PYTHONOPTIMIZE bash verify.sh
The first command verifies all 30 inputs, including the script, against the manifest. Python
assertions must be enabled. The module logic.py checks this and the width of the integer
type used in communication. The script fixes PYTHONHASHSEED at zero and compiles both Rust
programs with --edition=2021 -O -C overflow-checks=yes. It traces the commands and
stops on error.
Success criterion. Every command in the unmodified script must complete without error.
The script must print its final OK, and its exit status must be zero. In particular the run includes
the assertions after the last progress report of the Band. A timeout, interruption or failed
assertion gives no conclusion. The proof requires neither a bound on the running time nor a
proof of termination on other systems.
Recorded results. The run in verification.log printed OK and exited with status zero.
It took 20 minutes 40.4 seconds of elapsed time with CPython 3.12.13 and rustc 1.95.0. The
file integrity.log records the post-run checks of the inputs and the SHA-256 digest of book.
An earlier successful run with CPython 3.11.8 and rustc 1.85.1 was reported to take about 41
minutes on an Intel Xeon Platinum 8488C with four cores’ worth of CPU time and 16 GiB of
memory available. The two runs gave the same digest for book.
324bc7e6d775d54181056b4c941c84b30d8bca23332ea625edab9d39e11768bc
Table 2 gives points of comparison for a reproduction. Search order can affect a run. Neither the
output digest of book nor the progress counts are acceptance tests.
A.2 Where the checks enter the proof
The script builds two executables. The first, solver, answers queries from the Python programs.
The second, bandtest, reads book, calls solve and applies knots to the result. The only
generated table passed between stages is book. The order of mathematical dependence matters
here. The script runs lady.py after score.py has written book. Although lady.py passes no
file to bandtest, its Queen Lemma (Lemma 15.2) justifies the test admitted when constructing
the initial tables from book (Proposition 16.2).

A Reproducing the finite checks 241
Table 2: Selected observations from the run with CPython 3.12.13. The four entries in brackets in the
last row count live Voices in the order D, P, T, S. The Page and Sheet counts precede the two calls to
cascade.
Stage Observation
sixfold.py, catalog size then surviving cases (§10) 31, 623, 344, 279, 21, 4, 2, 0
pre.py, pairs sent to the second test (§11) [2, 0, 3, 8, 0]
score.py, length of book 10 100 346 bytes
start, after tables 167 014 squares
Type D 34 048 Pages, 8 106 Sheets
Type P 48 716 Pages, 643 Sheets
Last report in solve [15, 0, 68, 113], 16 026 squares
From the cover to clauses. Sections 5–7 give the hypotheses on the cover. Proposition 9.1
explains why its observations satisfy the clauses of fan.py. In particular, when witnesses use
different slots, samples on rails with fixed center and fixed phase must agree across the slots. The
solver guarantee (Proposition 8.1) applies to these formulas through logic.py and the checker in
solver.rs. The program sixfold.py gives the finite exclusions in Theorem 10.1. With sixfold
points excluded, pre.py supplies the tests for Theorem 11.1. Section 12 then obtains the sector
structure.
From pipes to the Book. Section 13 supplies the simultaneous angular observations. In
Section 14, regal.py strengthens the model and parts.py matches pipe tuples. The entries of
spines define a candidate list. Its use is justified by the census in Lemma 14.3, which tests for
missing pipes. The enumeration in squares.py and the reductions in polish.py must retain
every actual square up to the specified symmetries (Proposition 14.7). Section 16 describes
the export in score.py, the common utilities in base.rs and the construction of the pair and
Ray tables in scoredata.rs. In addition to the Queen test, lady.py checks the Kings Lemma
(Lemma 15.1).
From the Book to the Band. The file bandtest.rs lists all its constituent files in inclusion
order. Section 17 explains how harpnotes.rs encodes trajectories and bounds the occurrences
needed for the profiles. By Proposition 18.1, worlds.rs provides a Page for the preferred profile
of each actual crown, for every valid free choice and corresponding preferred coordinates. The
reachability tests in rhythm.rs, in particular the Column Lemma (Lemma 19.1), justify the
reductions in sheets.rs leading to Sheet coverage (Proposition 20.5).
The next seven files correspond in order to Sections 21–27. band.rs constructs and updates
the Band. chordal.rs joins layers and tests arc consistency, and sweep.rs runs edge trials.
shapes.rs supplies the assignments and votes for the square tests in scope.rs and the distance
tests in air.rs. schedule.rs combines these operations.
Preserving the simultaneous designations of Definition 21.1 entails following indices through
restrictions and joins, allowing new square representatives and transferring designated edges at
forks. After pickfork, each edge assigned to a new copy must still display a Ray whose value
belongs to the corresponding set in want. By Theorem 27.1 a fivefold point would have a live
Voice of type P. After the last progress report, solve asserts that no such Voice remains, giving
Corollary 27.2.

242 The chromatic number of the plane
From the Band back to geometry. The checks in knots.rs give the active cases of the
tie table (Lemma 28.2). Joining the two sides by tie (Section 22) lets us use a single Link.
The two pipes of each realized Ray refer to the same physical direction even if a coordinate
change reverses angular order. The last loop uses collect (Lemma 26.3) for the Crossed Lemma
(Lemma 28.8). The quiet case uses a separate call to unit.py, with the mesh and contradiction
test of lady.py (Lemma 28.1).
The last program, ribbon.py, submits ordinary propositional queries through logic.py.
Section 29 justifies its geometric inputs and derives the restriction on signs in Theorem 29.1.
From Section 30 onward the proof uses no further computational checks.
A.3 Scope of certification
SAT enumerations. Only False certifies an exclusion (Proposition 8.1). Neither True nor
None carries a logical guarantee. A proposed assignment can still suggest a pattern to ban. Fix
the initial formula and standing assumptions. Suppose we add only definitions extending every
old model and bans on the suggested patterns. In sixfold.py, for instance, the catalog uses
permanent clauses and the exit queries use additional temporary assumptions.
If the query with all the bans returns False, every model of the initial formula satisfying
the standing assumptions must violate at least one ban in every extension over the definitions.
Otherwise that extension would satisfy the final query. Thus we need to check what each
ban removes. This reasoning needs no guarantee that the proposals are models or that the
floating-point search priorities are accurate.
Table reductions. A record can survive without having a geometric realization. We must show
that every required occurrence survives. Consider a crown Track in sweep.rs. In Track::press
the six angles at a phase vote for the same designated arc e (Lemma 23.1). The byte saw[e]
starts at zero and accumulates votes by bitwise union across batches. Only positions 0, . . . , 5 can
be set, so equality to 63 tests exactly whether all six slots have voted.
Python. Masks use ordinary integers and the literal stream uses checked four-byte signed
integers. The client sends only the new suffix of each permanent array. In squares.py, tune sets
priorities and introduces definitions before the session starts. In sixfold.py, clone copies the
variable, goal and clause arrays and the table of definitions. The copy keeps the literal numbers,
and additions to it leave the original formula unchanged. Process pools execute finite collections
of jobs and return ordinary data. The call to next(iter(todo)) in sixfold.py is guarded by
while todo.
Rust. Both programs forbid unsafe code and enable overflow checks. Shifts can still lose high
bits and narrowing casts can truncate. The functions short and small use checked conversions.
In scope.rs the letters cast to bytes are six-bit masks. In Places::add the lane code is at
most 31 and the slot at most 5, so 8 code + slot ≤ 253. We interpret Places::plus as multiset
addition only when the combined counts fit the two entries per lane (Section 17.4). In par each
output slot corresponds to one input index. Atomic or locked updates accumulate shared votes
before the results are used (Section 16.4).
The deductions use exact arithmetic. We rely on the compiler, interpreter, standard libraries,
operating system and hardware to function correctly, including all input and output. The
supplement includes the SAT checker.

B Index of terminology 243
B Index of terminology
A
AA step, Corollary 32.4
Active edge, Definition 13.2
Active token, §40.2
Air (air.rs), §26
Alternating walks, Lemma 7.4
Amplitude f = BX at a gate, §43.4
Anchor, jump or flip, §10.8, §11.5
Angle, 60
◦ 
units, d(θ), §13.1
Angle, home or other, in turns, §40.1, §40.4
Angle, sectors in radians, §12
Annulus, sixfold point, Lemma 7.7
Arc edge, Lemma 32.1
Arc law, Fan, §9.6
Arc rule, knots, Lemma 28.5
Arm and Bow, §26.2
Articulation of E
x
, Lemma 6.13
Atom, Fan, §9.3
Atom, landmark, §17.4
Authenticator, Lemma 35.2
B
Backside arc, Lemma 30.2
Bad and good triples, §36.4
Band at a sixfold point, Lemma 7.8
Band, pure or through, Lemma 35.4
Band, table invariant, Definition 21.1
Band returned by solve, Theorem 27.1
bandtest.rs, §A.2
Bar and Map of a Shape, §24.1
Beam, opposite beams, Lemma 6.11
Beam graphs R
x
, O
x
, §7
Beat, §17.2
Bins of a fan, §9.3
Blocker, readings G
x
, §6.4
Blockers, reduction to pairs, Theorem 12.8
Book (score.py, scoredata.rs), §16.1
book, file digest, §A.1
Bow of an Arm, §26.2
C
Cap, far end of an Arm, §26.3
Cap on a unit circle, §29.3
Carrier, sites and projection π, §34
Center and normal, skeleton, §43.1
Center, lifted graph, §41.2
Chain of knots, Lemma 28.4
Charge, icon, Lemma 17.2
Charge, junction ϵ
z 
, §39.1
Charge, port X(p), §43.4
Checker, SAT, §8.2
Choir, split or joined, §21.2
Chord and posting, §24.2
Chromatic number of the plane, Theorem 1.1
Circulation of a face, §38
Clean Arc Rule, Lemma 6.10
Clock, end angle E, §17.1
Clusters L
θ 
, R
θ 
, §10.1
Code, guide to the checks, §A.2
Coherence, skeleton, §43.1
collect, Lemma 26.3
Collars, §34.1
Column test, Lemma 19.1
Comparison b, clopen, Lemma 33.5
Comparison B, ports, §43.2
Comparison ν with a firm token, §32.1
Comparison r, lifted vertices, (35)
Comparison, edge and face, Lemma 36.4
Complementary live triples, Corollary 28.7
Conflict κ(e, f ), pre-edges, Lemma 32.1
Constant width, wheel, Proposition 30.1
Contact, hard point, §6.3
Contact, near and far, §12.1
Context, sixfold test, §10.5
Coverage of squares, Proposition 14.7
Crossed crowns, Lemma 28.8
Crown, types D, P, §12
Crystal tie, shaft, Lemma 28.2
Curvature, orbit surface, §44.4
Cut and pose, §17.2
D
Dangerous positions F
T 
, Definition 37.1
Defect, product square, §41.3
Degree m(p), signed, §43.3
Dense directions, Corollary 4.2
Designations, simultaneous, Definition 21.1
Diagonals P
x
, R
x
, outside pair J
x
, §28
Double root, hole, Proposition 37.4
Dust, common locus, §6.2
Dust, exceptional joints, Lemma 33.3
Dust Conflict Rule, Lemma 34.3
Dyads, A(p, q), §21.2
E
Ears and root of a pod, §31.1
Edge–Face Rule, Lemma 36.4
Evaluation ev
p 
on V
g 
, §44.1
Exchange at a pod, Lemma 32.3
Exposed triple, Definition 31.6
F
Fan (fan.py), Proposition 9.1
Fault of a signal, §43.4
Finite obstruction, Corollary 4.1
Firm token, §32.1
Fivefold point, exclusion, Corollary 27.2
Flip, parity, §11.5
Flip, post token, §40.2
Flood principle, Lemma 10.4
Foot of a pod, Lemma 31.3

244 The chromatic number of the plane
Fork (pickfork, want), §27
Frame, corner to preferred, §24.2
Free choice of icons, §17.4
Frontier, limiting, §42.1
G
Gap code d, Definition 13.4, (16)
Gate ij, across and turn, §43.2
Ghost directions, §12.5
Goal (h, w), witness, §8.1
Goal, global literals, §8.2
H
Hairpin and star, §29.1
Harp (harpnotes.rs), §17
Heat bits, §13.3
Hexagon, tuning, §43.5
Hole for T , Definition 37.2
Holes, separated, Theorem 39.7
I
Icon, hit, §17.3
Icosahedron I, antipodal labels, §43.1
Influence zone Ω, Lemma 40.1
Interface graph E
x
, Lemma 6.4
Interpolation, simultaneous, Lemma 13.1
J
Joint, exceptional, §33
Joint word W
X 
, jumps W 
±
X 
, §13.1
Jump, pre-edge, Lemma 32.1
Jump, sixfold model, §10.1
Junction system, Lemma 35.7
K
Kings (lady.py), Lemma 15.1
Knot, single and double crowns, Lemma 28.4
knots.rs, tie tests, Lemma 28.2
L
Label and Staff, angular, §20
Label, skeleton, Definition 36.2
Label, wheel, §30.2
Landmark and location, Definition 17.3
Lane, §17.4
Legal pair and triple, Lemma 28.5
Lift of the other angle, §41.2
Light locus, Definition 35.1
Link, Choir layer, §21.2
Link, intersecting tiles, Lemma 38.2
Link, wheel, Theorem 30.3
Links, joining (tie), Lemma 22.1
Live pairs, graph, Lemma 6.16
Live subset of a palette, Definition 6.2
Live Voice, §21.3
Local finiteness of crowns, Lemma 12.6
M
Majority of three disks, §39.4
Map of a Bar, §24.1
Mark of a profile, §20
Mass, signed, Lemma 44.3
Mesh, formal steps, §9.1
Mode, probe response, §39.2
Monadic SAT, witness slots, §8.1
Monochromatic incidence p
Q
, (2)
Multiplicity m(x), palette, §6.1
Multiplicity k, wheel center, §43.1
N
Narrow arc, length ℓ
x
, Lemma 28.3
Narrow tie, tip, Lemma 28.2
Near bit, knots, §29.1
Near bit ν(s, t), §32.1
Neighbor Test, wheel-5, Lemma 31.7
Node types D, P, T, S, §13.2
Normal N
j 
, crown, §17.2
Note of a Track, §23.1
O
Observer Γ, §40.3
Obstacle, §40.2
Occurrence (p, d, q), §21.2
Opposite spokes, Lemma 32.2, Lemma 41.2
Orbit of an evaluation, §44.1
Ordinary map of stamps, Lemma 35.2
Outward iteration, Proposition 40.2
Oval, Lemma 26.2
P
Page of Worlds, §18
Palette M (x) = M
x
, §6.1
Pants argument, §40
Parity (pre.py), Theorem 11.1
Performance, serial or parallel, §19
Persistence Principle, Proposition 5.7
Phase, angular, modulo 1, §13.1
Phase, mesh, modulo h, §9.1
Phase comparison κ, §19
Pinning a seam, Corollary 12.5
Pinwheel, Lemma 28.6
Pipe, active or quiet, §13.2
Pipe census (parts.py, spines), Lemma 14.3
Pivot and spine view, §16.1
Pocket, Definition 37.1
Pod and partner, §31.1
Pointed color, §12.1
Polishing (polish.py), §14.4
Port (i
r 
, g
r 
), Band, §21.1
Port at a gate, §43.2
Portal, four shared colors, Lemma 28.2
Positions, low and high, §32.6
Post-edge and post token, §32.3
Posting of a Chord, §24.2
Preferred coordinates, §18
Probe, beam geometry, Lemma 7.3
Probe, junction responses, §39.1
Product increments, §41.3
Profile, crown, Definition 17.3
Profile, responses, §39.2

B Index of terminology 245
Protected walk, Lemma 41.1
Pulse graph, §19
Q
Queen (lady.py), Lemma 15.2
Quiet ties (unit.py), Lemma 28.1
R
Rail and sample, §9.1
Ray (d, q
0
, q
1
), §16.3
Ray support, warrants and asks, §22.2
Reach, post tokens, Lemma 32.8
Reached corner, Definition 13.4
Recurrence, cover, §5.4
Recurrence, wheels and doubles, Lemma 31.8
Regal model (regal.py), §14.1
Regular arc and reading, §6.4
Regular cover (H
i
), Definition 5.2
Relation, support of a signal, §19
Rhythm (rhythm.rs), §19
Ribbon (ribbon.py), Theorem 29.1
Ride and switch, §41.2
S
Sampling the carrier, Lemma 35.2
Sanctuary, Lemma 33.5
SAT (logic.py, solver.rs), Proposition 8.1
Scope, square sweep, §25
Sea, islands and tracks, §38
Seam of a crown, §12.3
Sectors at a crown, Theorem 12.4
Seed, survival in the skeleton, Lemma 36.6
Sending a voice, §43.6
Shape, square constraints, §24.1
Shapes, meetings in the plane, Lemma 31.5
Sheet, carrying a crown, Definition 20.1
Shield Rule, Lemma 36.5
Shot, square sweep, §25.1
Side S
U 
, §40.2
Signal, angle alphabet, §19
Signal, gate, §43.4
Signature, crown σ
x
, §28
Signature, node, §13.2
Signs along a chain, Theorem 29.1
Site, tidy, §34.4
Sixfold point (sixfold.py), Theorem 10.1
Skeleton, defining system, Definition 36.2
Skip comparison, §29.1
Slot, angular, §17.1
Slot, witness, §8.1
Solver guarantee, Proposition 8.1
Source invariant, Definition 16.1
Spindle tests, Lemma 32.7
Spine and pivot, §16.1
Square, geometric record, Definition 13.4
Square enumeration (squares.py), §14.3
Square Rule, lifted walks, Lemma 41.2
Staff, angular, §20
Stage and layers, §21.2
Stamp of a post token, Definition 35.1
Straddle Rule, Lemma 6.1
Stroke Rule, Lemma 6.6
Support minimization, §5.2
Surface of the orbit, §44.3, Proposition 44.6
Swap, §13.3
Sweep, Track and Notes, §23.1
Synchronization, jumps, Lemma 13.1
Synchronization, tokens, Lemma 33.5
T
Tame, through and solid colors, §7
Tangent and through tangent, §7
Telescope, §25.3
Through graph, §36.2
Tie, narrow, crystal or wide, Lemma 28.2
Tile, heavy tile, Lemma 35.3
Tiling, forbidden interval, Proposition 3.1
Tiling, products, Corollary 3.2
Token, angular payment, §13.3
Token, color component, §32.1
Trace Rule, Lemma 40.1
Track in a Sweep, §23.1
Trajectory, angular, §17.1
Transfer of colorability, Theorem 5.1
Trunk of a plane map, Lemma 36.1
U
Unit circle S(x), §6.1
V
Verification (verify.sh), §A.1
Virtual edge, Lemma 32.2
Visibility, Lemma 26.1
Voice, Band node, §21
Voice, icosahedral gate, Definition 43.2
Voice transport, Theorem 43.3
Votes of square assignments, §24.4
W
Weak measurable coloring, §5
Wheel-3 and wheel-5, Theorem 30.3
Wheel test, sixfold model, Lemma 10.2
Wind, far ends of Arms, Lemma 26.4
Winding test, Lemma 41.3
Witness of an exchange, Lemma 32.3
World, §18
Wound face, Theorem 38.1
X
XOR patterns of a pod, Lemma 31.1
Z
Zone, influence, Lemma 40.1
Zone, Sweep, §23.1

246 The chromatic number of the plane
References
[1] G. Ambrus, A. Csiszárik, M. Matolcsi, D. Varga and P. Zsámboki,
 The density of planar
sets avoiding unit distances, Math. Program. 207 (2024), 303–327.
[2] T. Bourgeat, M. Heinrich, P. Melotti and J.-M. Robert, A probabilistic Hadwiger–Nelson
problem, preprint, arXiv:1501.02441 (2015).
[3] L. Cruz-Filipe, M. Heule, W. Hunt, Jr., M. Kaufmann and P. Schneider-Kamp, Efficient
certified RAT verification, in Automated Deduction—CADE 26, Lecture Notes in Computer
Science 10395, Springer, Cham, 2017, 220–236.
[4] N. G. de Bruijn and P. Erdős, A colour problem for infinite graphs and a problem in the
theory of relations, Indag. Math. 13 (1951), 371–373.
[5] R. Dechter and J. Pearl, Tree-clustering schemes for constraint-processing, in Proceedings of
the Seventh National Conference on Artificial Intelligence (AAAI-88), 1988, 150–154.
[6] A. D. N. J. de Grey,
 The chromatic number of the plane is at least 5, Geombinatorics 28
(2018), 18–31. See also arXiv:1804.02385v3.
[7] A. D. N. J. de Grey and J. Parts,
 On lower bounds of the order of k-chromatic unit distance
graphs, Geombinatorics 32 (2022), 72–74.
[8] M. DeVos and B. Mohar, An analogue of the Descartes–Euler formula for infinite graphs
and Higuchi’s conjecture, Trans. Amer. Math. Soc. 359 (2007), no. 7, 3287–3300.
[9] Á. Dúcz, Measurable independence density equals the finite independence-ratio infimum in
the Euclidean plane, preprint, October 2026. Hexagon 2610.00171v1.
[10] Á. Dúcz and D. Varga, A unit-distance graph in the plane with independence ratio below
1/4, preprint, arXiv:2606.28157 (2026).
[11] G. Exoo, ε-unit distance graphs, Discrete Comput. Geom. 33 (2005), 117–123.
[12] G. Exoo and D. Ismailescu, The chromatic number of the plane is at least 5: a new proof,
Discrete Comput. Geom. 64 (2020), 216–226.
[13] K. J. Falconer, The realization of distances in measurable subsets covering R
n
, J. Combin.
Theory Ser. A 31 (1981), 184–189.
[14] S. Galán, Measurable density bounds hold for all colourings of the plane with algebraic
forbidden distances, preprint, version 8, October 11, 2026. Archived manuscript.
[15] D. Gale, The game of Hex and the Brouwer fixed-point theorem, Amer. Math. Monthly 86
(1979), no. 10, 818–827.
[16] H. Gwyn and J. Stavrianos, A finite graph approach to the probabilistic Hadwiger–Nelson
problem, Geombinatorics 32 (2022), 5–28.
[17] H. Hadwiger, Ungelöste Probleme, Nr. 40, Elem. Math. 16 (1961), 103–104.
[18] A. Hatcher, Algebraic Topology, Cambridge University Press, Cambridge, 2002.
[19] A. Hatcher, The Kirby torus trick for surfaces, preprint, arXiv:1312.3518v3 (2025).

References 247
[20] M. J. H. Heule, Computing small unit-distance graphs with chromatic number 5, Geombina-
torics 28 (2018), 32–50.
[21] H. Jung, Ueber die kleinste Kugel, die eine räumliche Figur einschliesst, J. Reine Angew.
Math. 123 (1901), 241–257.
[22] A. Ya. Kanel-Belov, V. A. Voronov and D. D. Cherkashin, On the chromatic number of an
infinitesimal plane layer, St. Petersburg Math. J. 29 (2018), 761–775. arXiv:1512.06444v2.
[23] A. S. Kechris, Classical Descriptive Set Theory, Graduate Texts in Mathematics 156,
Springer-Verlag, New York, 1995.
[24] D. G. Larman and C. A. Rogers, The realization of distances within sets in Euclidean space,
Mathematika 19 (1972), 1–24.
[25] S. Li and Y. Su, Every n points in the plane contain (m
1 
+ o(1)) n points with no unit
distance, preprint, arXiv:2610.15424 (2026).
[26] A. K. Mackworth,
 Consistency in networks of relations, Artificial Intelligence 8 (1977),
no. 1, 99–118.
[27] J. P. Marques-Silva and K. A. Sakallah, GRASP: A search algorithm for propositional
satisfiability, IEEE Trans. Comput. 48 (1999), no. 5, 506–521.
[28] E. E. Moise, Geometric Topology in Dimensions 2 and 3, Graduate Texts in Mathematics
47, Springer-Verlag, New York, 1977.
[29] L. Moser and W. Moser, Solution to Problem 10, Canad. Math. Bull. 4 (1961), 187–189.
[30] S. B. Myers, Riemannian manifolds with positive mean curvature, Duke Math. J. 8 (1941),
no. 2, 401–404.
[31] S. B. Nadler, Jr., Continuum Theory: An Introduction, Pure and Applied Mathematics 158,
Marcel Dekker, New York, 1992.
[32] C. O’Neill, M. Kirkby, Astra and Fable, Six colours suffice for every unit-distance graph
with at most 10,689 vertices or 245,510 edges, preprint, November 24, 2026. https://
charlesponeill.com/maths-releases/hadwiger-nelson/.
[33] OpenAI, Finite tests for Euclidean distance colorings, accompanying manuscript, 2026.
[34] OpenAI,
 The Euclidean plane is not five-colorable, preprint, September 23, 2026. OAI:
The-Euclidean-plane-is-not-five-colorable-September-23-2026.
[35] J. Parts, Graph minimization, focusing on the example of 5-chromatic unit-distance graphs
in the plane, Geombinatorics 29 (2020), 137–166.
[36] J. Parts, What percent of the plane can be properly 5- and 6-colored?, Geombinatorics 30
(2020), 25–39.
[37] J. Parts, The chromatic number of the plane is at least 5—a human-verifiable proof, Geom-
binatorics 30 (2020), 77–102.
[38] M. S. Payne, Unit distance graphs with ambiguous chromatic number, Electron. J. Combin.
16 (2009), Note 31.

248 The chromatic number of the plane
[39] D. Pritikin, All unit-distance graphs of order 6197 are 6-colorable, J. Combin. Theory Ser.
B 73 (1998), 159–163.
[40] A. Soifer, The 50th anniversary of one problem: the chromatic number of the plane & its
relatives, Part 1, Math. Competitions 16 (2003), no. 1, 9–41.
[41] G. Sokolov and V. Voronov, On the chromatic number of the plane for map-type colorings,
Discrete Math. 349 (2026), Article 115321. Preprint arXiv:2502.01958v1.
[42] S. P. Townsend,
 Every 5-coloured map in the plane contains a monochrome unit, J. Combin.
Theory Ser. A 30 (1981), 114–115.
[43] S. P. Townsend,
 Colouring the plane with no monochrome units, Geombinatorics 14 (2005),
184–193.
[44] A. Van Gelder, Verifying RUP proofs of propositional unsatisfiability, in International
Symposium on Artificial Intelligence and Mathematics (ISAIM 2008), Fort Lauderdale, FL,
2008.
[45] V. Voronov, The chromatic number of the plane with an interval of forbidden distances is at
least 7, preprint, arXiv:2304.10163v3 (2025).
[46] P. Walters, An Introduction to Ergodic Theory, Graduate Texts in Mathematics 79, Springer-
Verlag, New York, 1982.
[47] S. Warshall, A theorem on Boolean matrices, J. ACM 9 (1962), no. 1, 11–12.
[48] D. R. Woodall,
 Distances realized by sets covering the plane, J. Combin. Theory Ser. A 14
(1973), 187–200.