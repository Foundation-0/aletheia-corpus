# Continuous Positivity Relaxations Cannot See Discrete Arithmetic: Exact Certificates from Three Frontier Vectors

## 1. Introduction

This manuscript reports three exact-arithmetic investigations unified by one
structural principle, the Descent-Obstruction Trichotomy: every wall
encountered in this study shares one hidden assumption, namely that a
continuous real positivity relaxation (a semidefinite program, a PolPos
table test, a real cubic-norm chart, a real moment sequence) can detect
discrete arithmetic residues or orientation-odd framing data. It cannot.
The uniform three-step chain is

    continuous real relaxation  ->  local arithmetic or parity residue  ->  framed integral oracle.

Vector 1 exhibits the chain for Seidel matrices at parameters (7, 30, 75);
Vector 2 for framed biextensions over the Gaussian integers mod powers of 3,
rank-2 regulator positivity over Q, and PolPos action on a symmetric
two-flag ambiguity kernel; Vector 3 for the 723-ray Coxeter cone on the
Albert algebra, the G2 associative 3-form versus the coassociative 4-form,
and the odd-dimensional skew obstruction. Every headline numeral in this
manuscript is bound to a live exact recomputation in the accompanying
verification bundle (see the technical report for scope and method).

All computations use pure integer and rational arithmetic. Scope labels
follow the study discipline: N0 marks established prior art that is not
claimed here, N1_prov marks symmetric refinements, rank formulas, and
couplings proved in this round, and N2_prov marks Hodge and filtration
applications proved in this round.

## 2. Scope discipline and prior art

The unrestricted rectangular-grid discrete-tomography kernel ideal and its
sharp widths are classified N0: they are due to Hajdu and Tijdeman (2001),
Theorem 1 and Remark 1, and are not claimed here. The classical facet
classification of the E8 root polytope 4_21 (Gosset-Elte figures) is
likewise N0. The settled bedrock of earlier rounds (the continuous
cubic-norm chart, the averaged two-anchor SDP case at (7, 30, 75), the
integral Jordan cones and octonion orders) is not reopened. Only symmetric
refinements, rank formulas, biextension couplings, and Hodge or filtration
interactions are scoped N1_prov or N2_prov.

## 3. Vector 1: the three-tier Seidel hierarchy at (7, 30, 75)

Let S be a Seidel matrix (zero diagonal, off-diagonal entries in {-1, +1})
of order n = 75, and let t_i count negative triangles through vertex i.

Theorem 3.1 (Tier 1, spectral). The Cauchy-Schwarz multiplicity bound gives
mult(-7) <= n(n-1) / (lam^2 + n - 1) = 5550 / 123, so mult(-7) <= 45.
The rank constraint mult(-7) >= n - d then forces d >= 30; the value d = 20
is spectrally impossible, and d = 30 forces mult(-7) = 45 exactly.

Theorem 3.2 (Tier 2, arithmetic). Exactly, tr(S^3) = n(n-1)(n-2) - 12 T^-,
where T^- is the total negative-triangle count. For n = 3 (mod 4) this gives
the universal law tr(S^3) = 2 (mod 4) for every Seidel matrix.

Theorem 3.3 (Tier 3, entrywise). With M = 77I + 4S - S^2 = 81I - (S-2I)^2,
the congruence M = 3J (mod 4) holds if and only if every q_ij (the count of
k with S_ik S_jk = -1) is even. This condition depends on actual entries,
not on the spectrum. The global subset margin is margin 630 = 2*315.

Passing spectrum. The formal spectrum (-7)^45, 9^9, 11^20, 14^1 has
tr(S) = 0, tr(S^2) = 5550, tr(S^3) = 20490 with 20490 = 2 (mod 4), and
T^- = 32055 integral, so it passes Tiers 1 and 2 and falls only to Tier 3.

Refuted spectrum. The char poly (x+7)^45 (x^2-21x+109)^15 has tr(S) = 0 and
tr(S^2) = 5550 but tr(S^3) = 20475, and 20475 = 3 (mod 4), violating the
Tier 2 law; no Seidel matrix realizes it.

Sphere-vs-cube obstruction. For any real S' with zero diagonal and
|S'_ij| <= 1, tr(S'^2) <= n(n-1) = 5550 with equality if and only if
|S'_ij| = 1 everywhere. Hence no single continuous matrix in [-1,1] can be
non-integral while preserving tr(S'^2) = 5550; real-SDP blindness must be
demonstrated in a pseudo-expectation or Terwilliger moment matrix, where
E[S_ij^2] = 1 without forcing individual entries to +-1. Target 1A is
therefore PARTIAL: the three-tier framework and the sphere-vs-cube
obstruction are proved, but an explicit moment-matrix witness at n = 75
remains open.

Gram determinants at angle one over 7. The 3-anchor (3x3) equiangular Gram
determinants over all 8 sign patterns are exactly {320, 324}/343. The
4-anchor (4x4) determinants over all 64 sign patterns are exactly
{2048, 2112, 2160}/2401 with counts 8, 48, 8. An earlier draft mislabeled
the anchor order; both computations are correct at their own orders.

Denominator structure. All three prior SDP denominators are divisible by
7^5 = 16807; in particular 45395707 = 7^5 * C(74,2) with C(74,2) = 2701,
linking the denominators to triangle counts.

Target 1B (PARTIAL). For the self-dual rank-1 even-weight biextension
F_PP(z) at c = 1, the pair beta = 1 (corner z = -1/2, 2-adic valuation -1,
not in Z_2) versus beta = 2 (z = -1, valuation 0, in Z_2) separates only on
2-integrality of the self-fusion corner; the full Clause 1-3 equivalence
proof remains open.

## 4. Vector 2: framed biextensions, regulator positivity, and two-flag kernels

Target 2A (framed recovery PROVED, unframed rescue REFUTED). Over
R_k = (Z/3^kZ)[i] one has (sigma-1)R_k = i(Z/3^kZ), so the cocycle class is
[c] = Re(c). The framed Gram matrix [[0, 2Re(c)], [2Re(c), 0]] is well
defined on classes and recovers [c] exactly, since 2 is invertible mod 3^k.
The oriented frame scalar tau = 2[c] is the minimal framing datum: it
determines [c], while det Gram = -4[c]^2 does not (classes 1 and 2 mod 3
both give determinant 2 mod 3). Under unframed gauge, the diagonal gauge
P = diag(1, sigma(w)) sends every nonzero c to a pure-imaginary coboundary
(kill instance: c = 1 maps to c' = i via P = diag(1, -i)), so the unframed
isomorphism class cannot recover [c].

Target 2B (Sylvester PROVED over Q; local-to-global sufficiency REFUTED).
For G = [[a, b], [b, c]], positive definiteness is equivalent to a > 0 and
det G > 0, verified three independent ways on all 343 symmetric integer
matrices with entries in [-3, 3]. The purity bridge holds exactly: every
rational eigenvalue lam of phi satisfies lam^2 = q. Yet local conditions do
not suffice globally: the datum Q = [[2,1],[1,2]], C_F = [[3,1],[1,3]],
phi = [[0,2],[2,0]], q = 4, G = [[1,2],[2,1]], q_G = 4 satisfies every local
condition (Q, C_F positive definite, phi C_F = C_F phi, phi^T Q phi = 4Q,
phi^T G phi = 4G, positive diagonal blocks, eigenvalues of phi exactly
+-2 with squares 4 = q) and yet det G = -3 < 0, so the regulator is
indefinite of signature (1, 1, 0). The exact rational curve of conductor 389
has Delta = 389, c4 = 112, c6 = -856, j = 1404928/389, and the invariant
identity holds exactly: 1404928 - 732736 = 672192 = 1728*389. Minimality of
the countermodel is ordering-dependent; see Erratum A in Section 7.

Target 2C (Hodge-Riemann blindness at scale PROVED, background-dependent).
The symmetric two-flag kernel splits as A = A+ - A- with A+ != A- nonnegative
tables having identical row and column margins, total mass, centroids, and
line sums in every kernel direction. Under the shifted-Pascal background
B_0 = bM, both B_0 + A+ and B_0 + A- satisfy the strict positivity reading
PolPos-R1 for all b >= b* with b* = 70 (width 4) and b* = 524 (width 7),
with exact Bareiss certificates, although the tables are distinct: the
positivity reading is blind to the two-flag ambiguity at all scales
b >= b*. The exact separation windows are 10 <= b <= 69 (width 4) and
101 <= b <= 523 (width 7), where only A- passes. Under the HR-signature
reading R2 no scale works for either table. The thresholds are not
background invariants: under the diagonal background bI the strict Hdg_1
pass set is empty for both tables at both widths (both fail at every
scale), while under the Pascal shift 3 background blindness recurs with
windows 7 <= b <= 77 and 84 <= b <= 703. Background-invariant facts: the
tables remain distinct with identical margins, mass, centroids, and line
sums, and PolPos verdicts are functions of the total table only.

## 5. Vector 3: the Coxeter cone, orientation-odd forms, and the skew obstruction

Target 3A (PROVED). The Coxeter order has exactly 240 units, closed under
the octonion product on all 240 x 240 = 57600 products, with E8 Gram
distribution (1, 56, 126, 56, 1). The 723 rays of the cone K_Cox are
distinct and span Q^27. The structure theorem gives facet normals
n = (0, 0, 1, z_1, z_2, 0) up to slot permutation, with z_1, z_2 polar
vertices, hence #facets = 3 f(P)^2 (validated by exact brute force in the
C case, 48 = 3 x 4^2, and by the settled Z^8 case, 196608). The polar
vertices form two orbits under the 120 root reflections, of sizes 2160
(orthoplex type, incidence 14) and 17280 (simplex type, incidence 8), so
f(P) = 19440 and

    facets(K_Cox) = 3*19440^2 = 1133740800,

in three slot-permutation orbits by facet-pair type:
13996800 + 223948800 + 895795200 = 1133740800. Prime control holds at
coordinate level: every coordinate of every polar vertex factors over
{2, 3} only (O-type denominators in {1, 2}, S-type in {1, 3}). At
determinant level prime 5 appears: the 27 primitive facet normals, each
verified against all 723 rays with minimum inner product exactly 0 and
incident rank exactly 26, have determinant 640 = 2^7*5. Both claims hold
simultaneously; a non-unimodular basis change of determinant 5 demonstrably
introduces prime 5 into coordinates, while unimodular changes do not.

Target 3B (phi REFUTED, psi upgrade PROVED). On the three sign-blindness
directions j = 6, 16, 26 the associative 3-form phi(u, v, w) = <u, vw> has
exact slope 0 (phi(+t) = phi(-t) = 1 on all three), with vanishing locus
u orthogonal to v cross w; G2 associative 3-form sign recovery is REFUTED.
The coassociative 4-form psi(a, b, c, d) = (1/2)<[a, b, c], d> evaluates to
-t, -t, +t on the three directions, so Q8 = -4*psi has slopes (4, 4, -4)
and separates +t from -t; the framed reading -4 sum_j phi(e1, e_d, e_j)
gives the same slopes. All 84 table entries are even polynomials in t with
zero odd part; the verified maximum degree is exactly 2 (the conservative
verification bound used by the module is 6, with evenness checked at
t = 1..7), and the moved-entry counts at t = 1 are exactly 12, 3, 12.

Target 3C (PROVED). Every skew-symmetric 27 x 27 matrix over Q has
determinant 0 (parity: det A = det(A^T) = det(-A) = -det A), so the corank
is odd and at least 1: no nondegenerate skew form exists on the
27-dimensional Albert space. An explicit corank-1 form of rank exactly 26
with kernel span(ONE) is nondegenerate on the 26-dimensional trace-zero
hyperplane, with restricted Gram determinant 2541865828329 = 3^26. On the
56-dimensional Freudenthal extension the canonical omega is skew and
nondegenerate with Gram determinant 281474976710656 = 2^48, invariant under
the verified Jordan automorphisms. The Hessian of the cubic norm has ranks
exactly 10, 18, 27 at rank-1, rank-2, and rank-3 points.

Scope honesty for Vector 3. The upper bound f(P) = 19440 rests on the
classical 4_21 classification (N0) plus the verified E8 Gram isomorphism; a
pair-based double-description enumeration was started (checkpoint k = 101
of 240 constraints) but not completed, and is listed as remaining scope
rather than claimed. The stabilizer dimensions 78, 52, 61, 52 are classical
values cited N0 and are not re-derived here.

## 6. The unified principle

Each vector instantiates the same chain. In Vector 1 the real relaxation
(Tr(S'^2) = 5550 with entries in [-1, 1]) is blind to the mod-4 residue
layers, which only the entrywise Tier 3 oracle sees. In Vector 2 the
unframed lattice gauge is blind to the cocycle class, which only the
oriented frame scalar tau recovers, and the PolPos positivity reading is
blind to the two-flag ambiguity at all large scales. In Vector 3 the
associative 3-form is blind to the sign of t, which only the
orientation-odd coassociative 4-form psi detects. Continuous real
positivity cannot see discrete arithmetic residues or orientation-odd
framing data; local parity residues and framed integral oracles can.

## 7. Errata and record notes

Erratum A (Vector 2, Target 2B minimality). The minimality of the
countermodel regulator Gram is ordering-dependent, not a mathematical
error. Under a |det|-first ordering with non-scalar phi the integer minimum
is |det G| = 1, achieved by G = [[1,-2],[-2,3]] with
phi = [[1,2],[2,-1]] (det -5), Q = [[1,-1],[-1,2]], C_F = I, q = q_G = 5.
The frozen datum G = [[1,-2],[-2,2]] with phi = [[0,-2],[-1,0]], q = q_G = 2
remains minimal under the (max-entry, then |det|) ordering with phi entries
in [-2, 2], because det = -1 requires max entry at least 3. The refutation
of local-to-global sufficiency stands under every ordering.

Erratum B (Vector 2, Target 2C background counts). The complete
b-independence filter counts 84 (width 4) and 736 (width 7) obstructing
inequalities; the stricter all-off-diagonal filter used in the frozen
findings counts 36 and 446. Both are nonempty and the empty-pass-set
conclusion is confirmed rigorously either way.

Erratum C (Vector 3, cubic norm convention). The module cubic norm uses
the opposite slot labeling: its triple term 2Re((x0 x1) x2) is missing one
conjugation, and the true term in the module layout is
2Re((x0*conj(x1))*x2), which equals the Albert determinant
2Re(x2 x0 conj(x1)) by cyclic invariance of the real part. The deviant
norm fails slot-permutation automorphism invariance (80 of 120 random
tests) and the published characteristic equation (20 of 20), while the
true norm passes both (0 failures) and matches the published formula; the
module jsharp is the adjoint of the deviant norm, not of the true norm.
The further diagnosis that the brief formula is correct under a cyclic
slot labeling is the vector author's claim, not independently
adversary-verified, and does not affect the ruling. Impact is limited:
Target 3A and the phi/psi conclusions are unaffected; the 84-entry table
structural claims (evenness, moved counts 12, 3, 12, maximum degree 2 with
zero odd part, reflection invariance) hold under both norm machineries,
but the table values differ between them; the Hessian ranks and the
Freudenthal and corank-1 determinants are robust. All verdicts stand under
both conventions.

Record notes. The frozen Vector 3 script emits 119 check-PASS lines plus
its final ALL CHECKS PASSED line (120 PASS-containing lines in total); no
mathematical content depends on the count. The verified maximum table
degree is exactly 2 while the module verification bound is 6; both
statements are consistent.

## 8. Verification summary

Every headline numeral above is bound to a live exact recomputation in the
accompanying bundle: a primary exact-rational generator, a zero-shared-code
independent verifier that re-derives every derived field with different
algorithms and checks the prose of this manuscript against live-computed
templates and section digests, and a mutation harness that demonstrates
detection of data, source-logic, prose, and fresh-write falsifications.
The independent zero-shared-code adversary program recorded
Total: 471 independent zero-shared-code checks across the three vectors and
the external-claim scrutiny, with zero unresolved failures. Full scope,
method, and mutation breakdown are in the technical report.

## References

[1] L. Hajdu and R. Tijdeman, Algebraic aspects of discrete tomography,
    J. reine angew. Math. 534 (2001), Theorem 1 and Remark 1.
[2] H. S. M. Coxeter, Regular and semi-regular polytopes: classification of
    the Gosset-Elte figures including the 8-dimensional polytope 4_21, 1946.
[3] J. H. Conway and D. A. Smith, On Quaternions and Octonions: Their
    Geometry, Arithmetic, and Symmetry, A K Peters (2003).
[4] N. Jacobson, Structure and Representations of Jordan Algebras,
    American Mathematical Society (1968).
[5] T. A. Springer and F. D. Veldkamp, Octonions, Jordan Algebras and
    Exceptional Groups, Springer-Verlag (2000).
[6] P. Lemmens and J. J. Seidel, Equiangular lines, J. Algebra 24 (1973).
[7] P. Delsarte, J.-M. Goethals and J. J. Seidel, Spherical codes and
    designs, Geom. Dedicata 6 (1977).
[8] J. C. Baez, The Octonions, Bull. Amer. Math. Soc. 39 (2002),
    145-205 (published formula for the Albert determinant).
