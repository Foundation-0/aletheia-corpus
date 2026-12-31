# selftest_v2.py - known-answer tests for verify_v2_independent machinery
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
import verify_v2_independent as V

fails = []


def expect(name, got, want):
    if got != want:
        fails.append(name + ": got " + str(got) + " want " + str(want))


Q = V.Q

# det_int_exact vs known determinants
expect("det 2x2", V.det_int_exact([[1, 2], [3, 4]]), -2)
expect("det 3x3", V.det_int_exact([[2, 1, 0], [1, 3, 1], [0, 1, 2]]), 8)
expect("det identity 8x8", V.det_int_exact(
    [[1 if i == j else 0 for j in range(8)] for i in range(8)]), 1)
M = [[3 * i + j - 4 for j in range(6)] for i in range(6)]
d = V.det_int_exact(M)
# cross-check with cofactor on Fractions
Mf = [[Q(M[i][j]) for j in range(6)] for i in range(6)]
expect("det 6x6 vs cofactor", d, V.det_cof(Mf))
# big determinant (CRT stress)
Big = [[(i * 7 + j * 13) % 1000 - 500 for j in range(8)] for i in range(8)]
expect("det 8x8 big vs cofactor", V.det_int_exact(Big),
       V.det_cof([[Q(x) for x in row] for row in Big]))

# poly_from_values: p(x) = x^3 - 6x^2 + 11x - 6 through x=0..3
vals = [V.p_eval([Q(-6), Q(11), Q(-6), Q(1)], Q(x)) for x in range(4)]
vals = [int(v) for v in vals]
p = V.poly_from_values(vals)
expect("poly_from_values cubic", p, [Q(-6), Q(11), Q(-6), Q(1)])
# degree < number of points
vals2 = [3, 7, 11, 15]  # p(x) = 4x + 3
p2 = V.poly_from_values(vals2)
expect("poly_from_values linear", p2, [Q(3), Q(4)])

# sturm root counting on known polys (Sturm counts roots in (lo, hi])
# p = (x-1)(x-2)(x-3) = x^3 - 6x^2 + 11x - 6
p = [Q(-6), Q(11), Q(-6), Q(1)]
seq = V.sturm_chain(p)
expect("roots (0,inf)", V.count_roots_open(seq, Q(0), None), 3)
expect("roots (0,2] (2 is a root, included)", V.count_roots_open(seq, Q(0), Q(2)), 2)
expect("roots (0,5/2)", V.count_roots_open(seq, Q(0), Q(5, 2)), 2)
expect("roots (2,inf) (2 excluded, p(2)=0 handled by caller)", V.count_roots_open(seq, Q(2), None), 1)
expect("no_roots_from 4", V.no_roots_from(p, 4), True)
expect("no_roots_from 2 (root at 2)", V.no_roots_from(p, 2), False)
expect("positive_from 4", V.positive_from(p, 4), True)
expect("positive_from 0", V.positive_from(p, 0), False)
# p = x^2 - 2 (irrational roots +/- sqrt2)
p = [Q(-2), Q(0), Q(1)]
seq = V.sturm_chain(p)
expect("sqrt2 roots (0,inf)", V.count_roots_open(seq, Q(0), None), 1)
expect("sqrt2 no_roots_from 2", V.no_roots_from(p, 2), True)
expect("sqrt2 no_roots_from 1", V.no_roots_from(p, 1), False)
# repeated roots: p = (x-1)^2 (x+1) = x^3 - x^2 - x + 1
p = [Q(1), Q(-1), Q(-1), Q(1)]
seq = V.sturm_chain(p)
expect("repeated: distinct roots (-inf,0)", V.sturm_V_neginf(seq) - V.sturm_V(seq, Q(0)), 1)
expect("repeated: distinct roots (0,inf)", V.count_roots_open(seq, Q(0), None), 1)

# signature of known matrices
expect("sig [[1,2],[2,1]]", V.signature_frac([[Q(1), Q(2)], [Q(2), Q(1)]]), (1, 1, 0))
expect("sig [[2,1],[1,2]]", V.signature_frac([[Q(2), Q(1)], [Q(1), Q(2)]]), (2, 0, 0))
expect("sig diag(1,-2,3)", V.signature_frac(
    [[Q(1), Q(0), Q(0)], [Q(0), Q(-2), Q(0)], [Q(0), Q(0), Q(3)]]), (2, 1, 0))
expect("sig zero 2x2", V.signature_frac([[Q(0), Q(0)], [Q(0), Q(0)]]), (0, 0, 2))
expect("sig [[0,1],[1,0]]", V.signature_frac([[Q(0), Q(1)], [Q(1), Q(0)]]), (1, 1, 0))
expect("sig rank1", V.signature_frac([[Q(1), Q(1)], [Q(1), Q(1)]]), (1, 0, 1))
# random symmetric integer matrices: signature vs eigenvalue sign count
# via char poly rational roots where possible; cross-check PD-ness vs Sylvester
rng = V.Lcg(1234)
for _ in range(30):
    n = 2 + (rng.next() % 3)
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            v = rng.next() % 7 - 3
            A[i][j] = v
            A[j][i] = v
    Af = [[Q(x) for x in row] for row in A]
    sig = V.signature_frac(Af)
    if sum(sig) != n:
        fails.append("signature sum != n")
    # PD check vs leading minors (Sylvester) when all leading minors > 0
    lead = True
    for k in range(1, n + 1):
        Mk = [[Q(A[i][j]) for j in range(k)] for i in range(k)]
        if V.det_cof(Mk) <= 0:
            lead = False
            break
    if lead and sig != (n, 0, 0):
        fails.append("PD matrix signature wrong: " + str(sig))

# leading_minor_polys on a small case: M = I, A = 0 -> minors all b^k
polys = V.leading_minor_polys([[1, 0], [0, 1]], [[0, 0], [0, 0]])
expect("minor polys I", [V.p_eval(p, Q(5)) for p in polys], [Q(5), Q(25)])
# M = [[2,1],[1,2]], A = 0: minors b*2, b^2*3
polys = V.leading_minor_polys([[2, 1], [1, 2]], [[0, 0], [0, 0]])
expect("minor polys M2", [V.p_eval(p, Q(3)) for p in polys], [Q(6), Q(27)])

# ring Z/9Z[i]: (1+i)^2 = 2i, norm(1+i) = 2, inverse check
m = 9
x = (1, 1)
expect("ring square", V.r_mul(m, x, x), (0, 2))
expect("ring norm", V.r_norm(m, x), 2)
xi = V.r_inv(m, x)
expect("ring inverse", V.r_mul(m, x, xi), (1, 0))
expect("ring unit", V.r_is_unit(m, (1, 1)), True)
expect("ring nonunit", V.r_is_unit(m, (3, 0)), False)
# sigma-1 image at k=2 is imaginary line
img = set()
for r in V.r_all(9):
    img.add(V.r_sub(9, V.r_sigma(9, r), r))
expect("sigma-1 image k=2", img, set((0, b) for b in range(9)))

# curve 389 group law known answers
a1, a2, a3, a4, a6 = Q(0), Q(1), Q(1), Q(-2), Q(0)
P = (Q(0), Q(0))
Qp = (Q(1), Q(0))
expect("curve 2P", V.curve_mul(2, P, a1, a2, a3, a4, a6), (Q(3), Q(5)))
expect("curve P+Q", V.curve_add(P, Qp, a1, a2, a3, a4, a6), (Q(-2), Q(-1)))
expect("curve -P", V.curve_neg(P, a1, a3), (Q(0), Q(-1)))
expect("curve P+(-P)=O", V.curve_add(P, V.curve_neg(P, a1, a3), a1, a2, a3, a4, a6), None)
expect("curve 3P on curve", V.curve_on(V.curve_mul(3, P, a1, a2, a3, a4, a6), a1, a2, a3, a4, a6), True)
# 2P + P = 3P consistency
expect("curve 2P+P=3P",
       V.curve_add(V.curve_mul(2, P, a1, a2, a3, a4, a6), P, a1, a2, a3, a4, a6),
       V.curve_mul(3, P, a1, a2, a3, a4, a6))

# 2C kernel expansion: S=empty G_S coefficient sanity
G = V.build_G([])
T = V.table_of(G)
expect("kernel width4 size", len(T), 5)
Ap, Am = V.split_pm(T)
expect("kernel mass", V.mass(Ap), 8)
expect("kernel mass minus", V.mass(Am), 8)
expect("kernel row sums vanish (dir (1,0))",
       all(v == 0 for v in V.line_sums(T, 1, 0).values()), True)
expect("kernel line sums vanish (dir (1,1))",
       all(v == 0 for v in V.line_sums(T, 1, 1).values()), True)
expect("kernel line sums vanish (dir (1,-1))",
       all(v == 0 for v in V.line_sums(T, 1, -1).values()), True)
G2 = V.build_G([2])
T2 = V.table_of(G2)
expect("kernel width7 size", len(T2), 8)
Ap2, Am2 = V.split_pm(T2)
expect("kernel2 mass", V.mass(Ap2), 12)
expect("kernel2 dir (2,1) vanishes",
       all(v == 0 for v in V.line_sums(T2, 2, 1).values()), True)
expect("kernel2 dir (1,2) vanishes",
       all(v == 0 for v in V.line_sums(T2, 1, 2).values()), True)
# A+ and A- equal line sums in kernel directions
for (a, b) in [(1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (1, 2)]:
    expect("equal line sums dir " + str((a, b)),
           V.line_sums(Ap2, a, b) == V.line_sums(Am2, a, b), True)

if fails:
    print("SELFTEST V2 FAILURES:")
    for f in fails:
        print("  " + f)
else:
    print("SELFTEST V2 ALL OK")
