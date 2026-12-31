# Vector 3 Findings

Coxeter 723-ray cone facet structure and prime control, G2 associative
3-form versus coassociative 4-form sign recovery, and the odd-dimensional
skew obstruction on the Albert algebra.

Companion module: `vector3_coxeter_g2.py` (pure stdlib `int` and `Fraction`).
Reproduce with:

    PYTHONDONTWRITEBYTECODE=1 python3 -I -B vector3_coxeter_g2.py

Exit code 0, final line `ALL CHECKS PASSED` (119 PASS lines, 0 FAIL lines,
full log in `v3_full_run.log`). The module contains no float literals, no
division operator, no assertion statements, and no eval or exec. Sections
can also be run individually: `s1a`, `s1b`, `s1c`, `s1d`, `s2`, `s3`.

Octonion table used throughout (also the table of the round 3 primitives):
Fano lines (1,2,3), (1,4,5), (1,7,6), (2,4,6), (2,5,7), (3,4,7), (3,6,5)
with cyclic orientation e_a e_b = e_c. The composition law
|x y|^2 = |x|^2 |y|^2 is verified exactly on the complete polarization test
grid (1296 pairs, 0 failures).

## Target 3A: Coxeter 723-ray cone K_Cox - VERDICT: PROVED

**Units.** The Coxeter order is L = {u/2 : u in Z^8, u mod 2 in code} where
code is the XOR-closed set of 16 masks built from the Fano lines with the
0-to-a coordinate transpose (a = 1). It has exactly 240 units (16 integer
units plus 14 times 16 half-integer units). Verified exactly: the unit loop
is closed under the octonion product on all 240 x 240 = 57600 products
(0 failures), u times conjugate(u) = 1 for every unit, the composition law
holds on all 57600 unit pairs, and the Gram distribution is a single one:
each unit has inner product 1 with itself, 1/2 with 56 units, 0 with 126,
-1/2 with 56, -1 with its negative - exactly the E8 root system scaled by
1/sqrt(2).

**Rays.** The 723 rays of K_Cox in Q^27 (3 diagonal idempotents plus
3 x 240 off-diagonal rank-1 matrices E_i + E_j + F_ij(u)) are built,
distinct, and span Q^27. Per-slot unit reflections and S_3 slot
permutations preserve the ray set (verified on all 723 rays).

**Structure theorem (proved by exact rank analysis, validated
computationally).** For any centrally symmetric spanning unit set U in
Q^d with polytope P = conv(U), the facet normals of
K = cone(E_1, E_2, E_3, R_1(U), R_2(U), R_3(U)) are exactly, up to positive
scale and S_3 slot permutation,

    n = (0, 0, 1, z_1, z_2, 0),

where z_1, z_2 are facet equations of P (vertices of the polar
Q = {y : <y,u> <= 1}, i.e. <z_k, u> = 1 on a facet of P and < 1 off it).
Hence #facets(K) = 3 f(P)^2 with f(P) = #facets(P). The rank analysis:
an extreme ray of the dual cone needs active rank 3 + 3d - 1; the case
analysis forces exactly two zero diagonal entries, one full-active slot
(contributing 1 + d), and two facet-exposing slots, giving active rank
12 + dim F_1 + dim F_2, which equals 3 + 3d - 1 only when both faces are
facets of P. Validations: the C case (U = {+-1, +-i}, d = 2) gives exactly
48 = 3 x 4^2 extreme rays, an exact set match with complete brute-force
enumeration; the Z^8 case (16 units) gives 3 x 256^2 = 196608, matching
the settled 51-ray facet count; the incident-rank formula
12 + dim F_1 + dim F_2 is confirmed on samples.

**f(P) = 19440 for the Coxeter units.** The polar vertices form exactly two
orbits under the 120 unit reflections (root reflections generating W(E8)):
an O-orbit of size 2160 (orthoplex type, every vertex incident to exactly
14 units) and an S-orbit of size 17280 (simplex type, incidence exactly 8),
disjoint, total 19440. Every one of the 19440 orbit elements is verified
exactly as a genuine polar vertex (feasible against all 240 units with
active rank 8). Incidence double count: each of the 240 units lies on
exactly 702 polar vertices; total incidences 168480 = 2160 x 14 + 17280 x 8.

**Facet count.** #facets(K_Cox) = 3 x 19440^2 = 1133740800, in three
S_3-orbits by facet-pair type:
13996800 (O,O pairs) + 223948800 (mixed pairs) + 895795200 (S,S pairs)
= 1133740800.

**Prime control kill gate - coordinate level: PROVED {2,3}.** Factoring all
coordinates of all 19440 polar vertices: O-type reduced denominators lie in
{1,2} with numerator absolute values in {0,1}; S-type denominators lie in
{1,3} with numerator absolute values in {0,1,2} and numerator primes
subset {2}. Inner products <z,u> have denominators dividing 2 (O-type) and
3 (S-type). No prime >= 5 appears in any polar vertex coordinate, hence in
no primitive K_Cox facet-normal coordinate (the primitive normal for a
facet pair (F_1,F_2) is M times (0,0,1,z_1,z_2,0) with M the lcm of the
z-coordinate denominators, and its coordinate gcd is provably 1).

**Determinant level: prime 5 appears (both board claims hold).** 27
primitive facet normals were constructed independently and each verified
against all 723 rays: minimum inner product exactly 0 and incident-ray rank
exactly 26 (incidence counts 264 twice and 270 twenty-five times). The
determinant of the 27-normal matrix is exactly 640 = 2^7 x 5, so prime 5
appears at determinant level while every normal entry factors over {2,3}.
The 2x2 block [[3,1],[-1,3]] has determinant 10 and the coordinate pairs
(3,1), (-1,3) occur in slot 0, with 640 = 10 x 4^3 consistent. This
reconciles the board claims: coordinate-level {2,3} control and
determinant-level prime 5 are simultaneously true. Basis artifact
demonstrated: a non-unimodular basis change of determinant 5 introduces
prime 5 into coordinates (a coordinate 5/3 appears), while unimodular
(signed permutation) changes introduce no prime >= 5.

**Scoping.** The 19440 polar vertices are constructed and each verified
exactly (constructive lower bound), with the incidence double count
consistent; the exact total matches the classical facet classification of
the E8 root polytope 4_21 (N0 prior art: Gosset and Elte polytopes;
Coxeter 1946; Conway and Smith 2003). A full independent double-description
enumeration was started (pair-based DD with checkpointing, reached
k = 101 of 240 constraints) but not completed within the turn budget; the
upper bound "no further polar vertices" rests on the classical 4_21
classification plus the verified E8 Gram isomorphism, and is listed as
remaining scope rather than claimed as independently re-proved.

## Target 3B: G2 3-form phi versus 4-form psi - VERDICT: phi REFUTED, psi PROVED

**Setup.** phi(u,v,w) = <u, v w> on Im(O) = Q^7, verified alternating and
equal to <u, v cross w>. The 84-entry real table is the cup3 polarization
dataset on the chart V = (ONE, A, B, C, star(A,B), star(B,C), star(C,A)).

**Sign-blindness pairs (constructed and proven).** With
A0 = mk((1,0,-1)), B0 = mk((0,0,0), e0, e0, e1),
C0 = mk((0,0,0), e2, e4, e6), the directions j in {6, 16, 26} (perturbing
one imaginary coordinate of one slot of C) give dataset84(A0,B0,C0 +- t e_j)
identical on +t and -t. Proven exactly: every one of the 84 entries is a
polynomial in t of degree at most 2 with zero odd part (interpolated
exactly at t = 0..6; also checked at t = 1..7), while the table does move
with t (12, 3, 12 entries change at t = 1). The pair-relating involution is
exactly the reflection of the perturbed coordinate in the perturbed slot:
it fixes A0 and B0, maps C(t) to C(-t), and leaves the table invariant on
this chart.

**phi kill gate - REFUTED.** On the off-diagonal imaginary triples of
C0 +- t e_j, phi is exactly constant: phi(+t) = phi(-t) = 1 on all three
directions. The exact slope identity is

    slope = phi(Im e_j, Im x_a, Im x_b) = <Im e_j, (Im x_a) cross (Im x_b)> = 0

for all three directions (exact arithmetic; e.g. for j = 6 the slope is
<e3, e4 e6> = <e3, e2> = 0). A search over 11 triples x 27 directions found
no other sign-blindness pairs, and none with nonzero phi slope. Orientation
tests: general O(7) coordinate reflections do NOT scale phi by det (a sample
phi = 8 maps to -6 under a coordinate reflection); conjugation (-Id on
Im(O), det -1) scales phi by exactly -1; the pair-relating reflection
leaves phi invariant because the reflected direction lies in the vanishing
locus {u : <u, v cross w> = 0}. Verdict: a single phi evaluation does not
separate +t from -t on the settled sign-blindness pairs - G2 associative
3-form sign recovery is REFUTED, with the vanishing locus characterized as
u orthogonal to v cross w.

**Coassociative 4-form upgrade - PROVED.** The associator-based 4-form
psi(a,b,c,d) = (1/2) <[a,b,c], d> (alternating, verified) evaluates on the
three blind directions to exactly psi = -t, -t, +t (slopes (-1,-1,+1),
intercepts 0), so Q8 = -4 psi has slopes (4,4,-4) and separates +t from
-t. The framed reading -4 sum_j phi(e1, e_d, e_j) over d = 3,5,7 gives the
same slopes (4,4,-4). psi equals -phi on Hodge-complementary basis triples
(35 quads verified), and the collision involution leaves phi invariant
while flipping psi - psi is the orientation-odd witness that phi is not.

## Target 3C: odd-dimensional skew obstruction - VERDICT: PROVED

**Obstruction on dim 27.** det A = 0 for every 27 x 27 skew-symmetric
matrix over Q (parity proof det A = det(A^T) = det(-A) = -det A, plus 120
random exact Bareiss determinants all 0). Skew rank is even, so corank is
odd and at least 1 on dim 27: no nondegenerate skew form exists on
J_3(O).

**Minimal corank 1.** An explicit skew form of rank exactly 26 is
constructed with kernel exactly span(ONE) (the identity direction); its
restriction to the 26-dimensional trace-zero hyperplane is nondegenerate
(determinant of the restricted 26 x 26 Gram matrix = 2541865828329 != 0).

**Freudenthal 56.** On F = Q + J_3(O) + J_3(O)^v + Q (56 basis elements)
the canonical omega((a,X,xi,b),(a',X',xi',b')) = a b' - a' b + xi(X') -
xi'(X) is skew and nondegenerate (determinant of the 56 x 56 Gram matrix =
281474976710656 = 2^48 != 0), invariant under slot permutations and sign
flips (verified Jordan automorphisms) and under entrywise conjugation
(which is observed NOT to be a Jordan automorphism, 6 of 6 samples).

**Hessian ranks.** The Hessian of the cubic norm N has rank exactly 10 at
the rank-1 point E_1, 18 at a rank-2 point, and 27 at the rank-3 point
ONE - matching the settled {10, 18, 27}.

**Structural theorem.** No nondegenerate skew-symmetric form exists on the
odd-dimensional Albert space (dim 27); the minimal compatible corank is
exactly 1 with kernel the identity direction, and the form is nondegenerate
on the 26-dimensional trace-zero hyperplane; a canonical nondegenerate
symplectic form compatible with the Jordan structure exists on the
56-dimensional Freudenthal extension. The stabilizer dimensions
{78, 52, 61, 52} are classical values (E6 stabilizer of the cubic norm,
F4 stabilizer of the Jordan product) cited as N0 prior art (Jacobson 1968,
Springer and Veldkamp 2000); they are not re-derived in this module.

## Reproducibility and hygiene

- Module: `vector3_coxeter_g2.py`, run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B vector3_coxeter_g2.py`, exit 0, `ALL CHECKS PASSED`.
- No float literals, no division operator, no assert, no eval or exec in the module; no em or en dashes, no tracking codes, no host paths, no vendor names in either file.
- Supporting exploration scripts (explore_units.py, explore_orders.py, validate_kcone.py, hull_dd*.py, test_dd.py, explore_3b.py, search_3b.py, diag_3b.py, hull logs and checkpoints) are pre-sealing scratch and must stay outside any sealed manifest.
