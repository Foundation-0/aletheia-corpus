# Vector 2 Findings

Framed biextension self-fusion over Z_3[i], rank-2 regulator positivity over Q,
and the PolPos action on the symmetric two-flag ambiguity kernel.

Companion module: `vector2_biext_flags.py` (pure stdlib `int` and `Fraction`).
Reproduce with:

    PYTHONDONTWRITEBYTECODE=1 python3 -I -B vector2_biext_flags.py

Exit code 0, final line `ALL CHECKS PASSED`. The module contains no float
literals, no division operator, no assertion statements, and no eval or exec.

## Scope and prior art

- N0 (established prior art, NOT claimed here): the unrestricted
  rectangular-grid line-sum kernel ideal prod_d (1 - x^a_d y^b_d) and the sharp
  width sum |a_d|, sum |b_d| over Z are due to L. Hajdu and R. Tijdeman,
  *Algebraic aspects of discrete tomography*, J. reine angew. Math. 534 (2001),
  Theorem 1 and Remark 1.
- N1_prov / N2_prov (claimed here, finite exact-verification scope only): the
  symmetric refinement G_S, the biextension couplings over Z_3[i], and the
  Hodge-Riemann positivity interactions. Every statement below is an exact
  computation over Z/3^kZ (k = 1, 2, 3), over Q, or over integer tables.

## Target 2A: framed self-fusion F_PP(z) over Z_3[i] vs cocycle blindness

Model. R_k = (Z/3^kZ)[i], element (a, b) meaning a + bi, conjugation
sigma(a + bi) = a - bi. Verified by exhaustive enumeration at k = 1, 2, 3:
(sigma - 1)R_k = {(0, b)} = i times (Z/3^kZ), so R_k/(sigma - 1)R_k is
Z/3^kZ via the real part, and the cocycle class is [c] = Re(c).

Framed biextension: lattice M = R_k^2 with ordered frame (e1, e2); the
sigma-sesquilinear pairing h_c(x, y) = c x1 sigma(y2) + sigma(c) x2 sigma(y1)
has matrix H_c = [[0, c], [sigma(c), 0]]; the self-fusion pairing is
F_PP(z) = Tr(h_c(z, z)). The quadratic identity F(z + w) = F(z) + F(w) + 2B(z, w)
with B = Tr h and the exact polarization B = (F(z+w) - F(z) - F(w)) times 2^{-1}
were verified on samples at every k.

Framed recovery (PROVED). The framed Gram matrix is
G(c) = [[0, 2Re(c)], [2Re(c), 0]], verified for every c at k = 1, 2, 3; it is
well defined on cocycle classes (c and c + (sigma - 1)r give equal Grams), and
[c] = G_01 times 2^{-1} mod 3^k exactly (2 is invertible mod 3^k). So the
framed isomorphism class canonically recovers [c] in R/(sigma - 1)R = Z_3.

Unframed gauge and the kill gate (REFUTED). Under P in GL_2(R_k) the matrix
transforms as H maps to P^T H sigma(P), with determinant law
det(P^T H sigma(P)) = N(det P) det(H), verified on all 5760 elements of
GL_2(F_9) and on 200 sampled GL_2(R_k) matrices at k = 2, 3. For EVERY nonzero
c at k = 1, 2, 3 (8, 80, 728 elements respectively) the diagonal gauge
P = diag(1, sigma(w)) with w = i sigma(u0), where c = 3^v u0 with u0 a unit and
v = v_3(c), satisfies P^T H_c sigma(P) = H_{c'} with
c' = c w = 3^v i N(u0), which is pure imaginary, hence a coboundary of
class 0, and det P = sigma(w) is a unit. Kill instance: c = 1 (class 1, a unit
of Z_3) is gauged to c' = i (class 0) by P = diag(1, -i). Over F_9 the full
unframed orbit of H_1 under all 5760 gauges has 60 elements and contains H_i.
Conclusion: an unframed lattice gauge trivializes every nonzero cocycle, in
particular unit classes c in Z_3^x; the unframed isomorphism class cannot
recover [c] (classes 1 and 0 merge) and retains only v_3(c) through
det H_c = -N(c), whose unit-ness is gauge invariant. Unframed biextension
rescue is REFUTED.

Minimal framing datum. The oriented frame scalar
tau = Tr(h_c(e1, e2)) = 2[c] in Z/3^kZ is necessary and sufficient for
visibility of [c]: tau determines [c] exactly; det Gram = -4[c]^2 does not
(classes 1 and 2 mod 3 both give det 2 mod 3, verified); and no unframed
invariant determines [c] (the c = 1 versus c = i counterexample above). So the
exact minimal framing datum is the single oriented frame value tau, one scalar
in Z/3^kZ, equivalently the ordered frame itself.

Verdict 2A: framed recovery PROVED; unframed rescue REFUTED (kill gate
triggered); minimal framing datum characterized as tau = 2[c].

## Target 2B: rank-2 biextension regulator positivity over Q

Model. A rank-2 datum is (Q, C_F, phi, q, G, q_G) over Q with Q, C_F symmetric
positive definite, phi C_F = C_F phi, phi^T Q phi = q Q (q-similitude),
phi^T G phi = q_G G (regulator coupling), and G the symmetric regulator Gram
with local block-sign agreement G_11 > 0, G_22 > 0. Regulator positivity means
G positive definite.

Necessary and sufficient condition (PROVED over Q). For
G = [[a, b], [b, c]]: G is positive definite if and only if a > 0 and
det G = ac - b^2 > 0 (Sylvester). Verified three independent ways on all 343
symmetric integer matrices with entries in [-3, 3]: leading principal minors,
exact signature via Sturm chains, and completing the square
ax^2 + 2bxy + cy^2 = a(x + (b/a)y)^2 + ((ac - b^2)/a) y^2, with the identity
itself verified exactly on rational samples.

Purity bridge (verified exactly). For all 108 pairs (phi, Q) in the search box
with Q positive definite and phi^T Q phi = qQ, q > 0, every rational eigenvalue
lambda of phi satisfies lambda^2 = q exactly. A commuting positive definite C_F
always exists (the identity); the countermodel below uses a nontrivial one.

Kill gate countermodel (local-to-global sufficiency REFUTED).
Q = [[2, 1], [1, 2]], C_F = [[3, 1], [1, 3]], phi = [[0, 2], [2, 0]], q = 4,
G = [[1, 2], [2, 1]], q_G = 4. All local conditions hold exactly: Q and C_F
positive definite, phi C_F = C_F phi, phi^T Q phi = 4Q, phi^T G phi = 4G,
G_11 = G_22 = 1 > 0; and the bridge conclusion holds (the eigenvalues of phi
are exactly 2 and -2, with squares 4 = q). Yet det G = -3 < 0 and
signature(G) = (1, 1, 0): the regulator is indefinite (Lorentzian).
Minimal countermodel search over integer boxes: the minimal regulator Gram is
G = [[1, -2], [-2, 2]] (det = -2, positive diagonal blocks), realized by the
full datum phi = [[0, -2], [-1, 0]] with q = q_G = 2 and positive definite
polarizations from the searched family.

Exact rational rank-2 curve model (conductor 389, rank 2).
E: y^2 + y = x^3 + x^2 - 2x with P = (0, 0), Q = (1, 0), both verified on the
curve. Exact Fraction group law verified (associativity samples, inverses);
168 distinct points nP + mQ for |n|, |m| <= 6 with no relation found
(independence in the box). Invariants: Delta = 389, c4 = 112, c6 = -856,
j = 1404928/389. Exact multiples: 2P = (3, 5), 2Q = (6, -16),
P + Q = (-2, -1), P - Q = (-1, -2). Scope note: canonical heights are real
valued and outside exact-Q scope; the regulator test family therefore uses
exact rational Gram matrices, with the positive member G = [[2, 1], [1, 2]]
(det 3 > 0) representing the regulator-positive case (the regulator of this
curve is known to be positive) and the countermodels above representing
Lorentzian cases.

Verdict 2B: the Sylvester necessary and sufficient condition is PROVED over Q;
the purity bridge is verified exactly; local-to-global sufficiency is REFUTED
with explicit minimal countermodels.

## Target 2C: PolPos action on the symmetric two-flag ambiguity kernel

Kernel. G_S(x, y) = (1 - x)(1 - y)(1 - xy)(y - x)^2 prod_{s in S}
(1 - x^s y)(1 - x y^s). Computed exactly:

- S = empty: width deg_x = deg_y = 4 (formula 4 + sum(s + 1) verified); rank
  (positive coefficient mass) = 8; support 14 (7 positive, 7 negative entries).
- S = {2}: width 7; rank 12; support 22 (11 positive, 11 negative entries).

Both are symmetric under swapping x and y. Splitting A = A^+ - A^- coefficient
wise gives A^+, A^- >= 0 with A^+ != A^-, and verified identical: row margins,
column margins, total mass, first moments (centroids (2, 2) and (7/2, 7/2)),
and line sums in every kernel direction (1, 0), (0, 1), (1, 1), (1, -1) with
multiplicity 2, (s, 1), (1, s) for s in S, checked both by polynomial
divisibility (Laurent substitution) and directly on the tables. So A^+ and A^-
are distinct nonnegative tables with identical margins, weights, positions
(centroids), and slopes (relative-position projections).

Tables (rows indexed by x-exponent 0..width):

S = empty, A^+:
    [0, 0, 1, 0, 0]
    [0, 0, 1, 0, 1]
    [1, 1, 0, 0, 0]
    [0, 0, 0, 2, 0]
    [0, 1, 0, 0, 0]
S = empty, A^-:
    [0, 0, 0, 1, 0]
    [0, 2, 0, 0, 0]
    [0, 0, 0, 1, 1]
    [1, 0, 1, 0, 0]
    [0, 0, 1, 0, 0]
S = {2}, A^+:
    [0, 0, 1, 0, 0, 0, 0, 0]
    [0, 0, 1, 0, 0, 1, 0, 0]
    [1, 1, 0, 0, 0, 0, 0, 0]
    [0, 0, 0, 0, 0, 1, 0, 0]
    [0, 0, 0, 0, 0, 0, 0, 1]
    [0, 1, 0, 1, 0, 0, 0, 0]
    [0, 0, 0, 0, 0, 0, 2, 0]
    [0, 0, 0, 0, 1, 0, 0, 0]
S = {2}, A^-:
    [0, 0, 0, 1, 0, 0, 0, 0]
    [0, 2, 0, 0, 0, 0, 0, 0]
    [0, 0, 0, 0, 1, 0, 1, 0]
    [1, 0, 0, 0, 0, 0, 0, 0]
    [0, 0, 1, 0, 0, 0, 0, 0]
    [0, 0, 0, 0, 0, 0, 1, 1]
    [0, 0, 1, 0, 0, 1, 0, 0]
    [0, 0, 0, 0, 0, 1, 0, 0]

Common margins: (1, 2, 2, 2, 1) at width 4 and (1, 2, 2, 1, 1, 2, 2, 1) at
width 7.

PolPos definitions (exact, on the symmetric table T = B_0 + A^± with
background B_0 = b M, M_ij = binom(i + j + 2, i + 1), the shifted Pascal
table, itself verified strictly Hdg_1, positive definite, signature (n, 0, 0)):

- Hdg_1 strict: all 2x2 minors > 0 (all row pairs and column pairs) and all
  interior row and column log-concavity gaps > 0.
- Hdg_2, reading R1 (positivity): T positive definite (Sylvester) and the
  primitive restriction to the sum-zero hyperplane positive definite.
- Hdg_2, reading R2 (HR signature): signature(T) = (1, n - 1, 0) with the
  primitive restriction negative definite (the positive definite variant was
  tracked as well).

Method. Every Hdg_1 inequality of T(b) = bM + A is a quadratic in b with
positive leading coefficient; exact integer pass sets were computed per
inequality (integer square root root analysis) and intersected exactly; each of
the 130 (width 4) and 880 (width 7) quadratics was brute-force validated for
b in [0, 45); positive-definiteness thresholds were computed by exact monotone
binary search; all interval results were re-validated end to end against direct
table computation at sample scales; signatures were computed exactly via
characteristic polynomials and Sturm chains counted with multiplicity.

Results.

Width 4 (S = empty, n = 5). Hdg_1 strict holds for all b >= 7 (A^+) and
b >= 4 (A^-). Under R1: A^+ passes from b = 70, A^- passes from b = 10, and
BOTH pass from b = 70. Under R2: no scale b gives signature (1, 4, 0) with a
definite primitive restriction for either table (complete scan of all candidate
scales; beyond the positive-definiteness threshold the signature is (5, 0, 0)).

Width 7 (S = {2}, n = 8). Hdg_1 strict holds for all b >= 7 (A^+) and b >= 8
(A^-). Under R1: A^+ passes from b = 524, A^- from b = 101, BOTH from b = 524.
Under R2: no scale works for either table (complete scan).

Certificates at the minimal both-pass scale (Bareiss leading principal minors,
all positive; minimum 2x2 minor; minimum log-concavity gap; signatures):

- Width 4, b* = 70. A^+ side: minors 140, 14700, 1352260, 95118520, 106320622;
  min minor 14700, min log gap 4480, signature (5, 0, 0), primitive (4, 0, 0).
  A^- side: minors 140, 14980, 1607200, 191710540, 18409913622; min minor
  14980, min log gap 4690, signature (5, 0, 0), primitive (4, 0, 0).
- Width 7, b* = 524. A^+ side: minors 1048, 823728, 574411944, 365438689920,
  195813977640576, 63607634012129136, 13307255722541163744,
  166293276341695107744; min minor 823728, min log gap 271432, signature
  (8, 0, 0), primitive (7, 0, 0). A^- side: minors 1048, 825824, 588690944,
  411528996320, 303603149035066, 281226615632588192, 412779786854339069606,
  661637301572573731098320; min minor 825824, min log gap 270908, signature
  (8, 0, 0), primitive (7, 0, 0).

Verdict 2C (scale dependent; both kill-gate branches occur under R1).

- Blindness branch PROVED: for every b >= b* with b* = 70 (width 4) and
  b* = 524 (width 7), BOTH B_0 + A^+ and B_0 + A^- satisfy full PolPos (R1)
  strictly with exact Bareiss certificates, although A^+ != A^- have identical
  margins, masses, centroids, and line sums in all kernel directions. The
  exact minimal background scale is B_0 = b* M. Hodge-Riemann positivity in
  the positivity reading is blind to the symmetric two-flag ambiguity at all
  scales b >= b*.
- Separation window (exact, also computed): for 10 <= b <= 69 (width 4) and
  101 <= b <= 523 (width 7) exactly one of the two tables passes PolPos-R1
  (A^- passes while A^+ fails), so PolPos-R1 does separate the ambiguity at
  intermediate background scales.
- Under the HR-signature reading R2, PolPos is unsatisfiable for both tables
  at every scale (complete exact scan), so that reading neither separates nor
  certifies either table.

Background-family invariance test (second and third backgrounds). To test
whether the separation windows and the A^- precedence are invariants or
specific to the primary background, the same exact interval analysis was run
for B_0 = b M with three further backgrounds (all positive definite):

- M = identity (diagonal b I). The strict Hdg_1 pass set is EMPTY for both
  A^+ and A^- at both widths: 36 (width 4) and 446 (width 7) b-independent
  obstructing inequalities per table, for example the adjacent 2x2 block at
  rows (0, 1), columns (2, 3), which evaluates to 0 for both A^+ and A^- and
  does not involve b at all. Hence under B_0 = b I both tables fail PolPos-R1
  at EVERY scale b >= 0 (b I + A^± is positive definite from b = 2, but Hdg_1
  never holds): no separation and no blindness certificate under this
  background.
- M = Pascal + identity. The background itself has minimum log-concavity gap
  -5, and the exact strict Hdg_1 pass set is again EMPTY for both tables at
  both widths: both fail PolPos-R1 at every scale.
- M = Pascal shift 3, M_ij = binom(i + j + 3, i + 2) (itself strictly Hdg_1
  and positive definite). Width 4: A^+ passes R1 from b = 78, A^- from b = 7,
  BOTH from b = 78 (separation window 7 <= b <= 77). Width 7: A^+ from
  b = 704, A^- from b = 84, BOTH from b = 704 (window 84 <= b <= 703). The R2
  signature reading is again empty at every scale for both tables.

Conclusion of the invariance test. The exact thresholds (70, 524) and windows
([10, 69], [101, 523]) are specific to the primary shifted-Pascal background,
NOT background invariants. The A^- precedence (A^- passes at a lower scale
than A^+) recurs across both totally positive backgrounds tested (10 vs 70 and
7 vs 78 at width 4; 101 vs 524 and 84 vs 704 at width 7). The qualitative
blindness phenomenon (both tables strictly PolPos at all sufficiently large
scales) recurs across the totally positive background family, while the
non-totally-positive backgrounds tested (diagonal, Pascal + identity) make
strict Hdg_1 unsatisfiable for both tables at every scale. Background-invariant
facts: A^+ != A^- as tables with identical margins, mass, centroids, and line
sums in all kernel directions, and PolPos verdicts are functions of the total
table B_0 + A^± only.

Honest scope: all 2C thresholds are exact for the stated background families
(shifted Pascal, identity, Pascal + identity, Pascal shift 3); other positive
backgrounds give different numerical thresholds. All 2A results are exact at
k = 1, 2, 3 and stable in k; all 2B results are exact over Q.

## File manifest

- `vector2_biext_flags.py`: standalone exact module, exit 0 under
  PYTHONDONTWRITEBYTECODE=1 python3 -I -B.
- `VECTOR2_FINDINGS.md`: this note.
