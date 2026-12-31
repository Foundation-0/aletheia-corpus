import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
# tool self-test: known-answer checks for the independent algorithms
from fractions import Fraction
import verify_v1_independent as V

fails = []

def expect(name, got, want):
    if got != want:
        fails.append(name + ": got " + str(got) + " want " + str(want))

# cofactor det vs known values
expect("det2", V.det_cof([[Fraction(1), Fraction(2)], [Fraction(3), Fraction(4)]]), Fraction(-2))
M3 = [[Fraction(0), Fraction(1), Fraction(2)], [Fraction(1), Fraction(0), Fraction(3)], [Fraction(2), Fraction(3), Fraction(0)]]
expect("det3 symmetric", V.det_cof(M3), Fraction(12))
# det_mod agreement with det_cof on random integer matrices
rng = V.Lcg(99)
for t in range(20):
    n = 2 + (rng.next() % 4)
    A = [[(rng.next() % 7) - 3 for _ in range(n)] for _ in range(n)]
    Af = [[Fraction(A[i][j]) for j in range(n)] for i in range(n)]
    d = V.det_cof(Af)
    if d.denominator != 1:
        fails.append("noninteger det")
        continue
    di = d.numerator
    for p in (101, 103, 107):
        expect("det_mod p=" + str(p), V.det_mod(A, p), di % p)
# leverrier char poly: [[0,1],[1,0]] has char poly x^2 - 1
c = V.charpoly_leverrier([[0, 1], [1, 0]])
expect("charpoly swap", [int(x) for x in c], [1, 0, -1])
# [[2,0],[0,3]] char poly (x-2)(x-3) = x^2 -5x +6
c = V.charpoly_leverrier([[2, 0], [0, 3]])
expect("charpoly diag", [int(x) for x in c], [1, -5, 6])
# root multiplicity
expect("rootmult", V.root_mult_int([1, -5, 6], 2), 1)
expect("rootmult double", V.root_mult_int([1, -4, 4], 2), 2)
expect("rootmult none", V.root_mult_int([1, -5, 6], 7), 0)
# floor_div_pos
expect("floor 5550/123", V.floor_div_pos(5550, 123), 45)
expect("floor 10/3", V.floor_div_pos(10, 3), 3)
expect("floor 0/5", V.floor_div_pos(0, 5), 0)
# comb2
expect("comb2 74", V.comb2(74), Fraction(2701))
# matmul_int vs naive
A = [[1, 2], [3, 4]]
B = [[5, 6], [7, 8]]
expect("matmul", V.matmul_int(A, B), [[19, 22], [43, 50]])
# check() can fail: force a failure and confirm FAIL increments
before = V.FAIL[0]
V.check("deliberate failure probe", False)
if V.FAIL[0] != before + 1:
    fails.append("check() FAIL path broken")
V.FAIL[0] = before
# neg_triangles on a known matrix: triangle with one negative edge
S = [[0, 1, 1], [1, 0, -1], [1, -1, 0]]
expect("neg_triangles", V.neg_triangles(S, 0), 1)
expect("q_count", V.q_count(S, 0, 1), 1)
# gram det multiset 3x3 known answer
res = V.gram_det_multiset(3, 7)
expect("gram3 set", set(res.keys()), {Fraction(320, 343), Fraction(324, 343)})

if fails:
    print("SELFTEST FAILURES:")
    for f in fails:
        print("  " + f)
else:
    print("SELFTEST ALL OK (" + "known-answer checks passed)")
