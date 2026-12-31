#!/usr/bin/env python3
"""norm_audit_replay_r4.py -- read-only standalone exact normalization replay for
Savant-4M-Sweep-12 risk R-4 (G8 128-vs-64 scale conflict between math0#519 / math0#521
and the math0#523 controls).

Run:  PYTHONDONTWRITEBYTECODE=1 python3 -I -B norm_audit_replay_r4.py

Guarantees:
  * zero writes to disk (no __pycache__: -B + PYTHONDONTWRITEBYTECODE=1; -I isolates)
  * zero network, zero git
  * the two shipped verifiers are IMPORTED read-only (their __main__ guards mean import
    runs no checks); every number they produce is cross-checked against an independent
    first-principles oracle built below from raw Fano-plane octonion multiplication and
    honest 3x3 Hermitian octonion matrix products X o Y = (XY + YX)/2 -- no shared code,
    no shared tables with either verifier's fast coordinate code.
  * all arithmetic exact: ints and fractions.Fraction inside a hand-rolled
    biquadratic ring Q(sqrt2, sqrt3) (basis 1, sqrt2, sqrt3, sqrt6), so the normalized
    controls (1/sqrt3, 1/sqrt6 scalings) are computed directly, not by homogeneity argument.

Exit code 0 iff every check passes.
"""
import sys
from fractions import Fraction as F

BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics"
sys.path.insert(0, BASE + "/opus63_glennie_g8_j3o_global")
sys.path.insert(0, BASE + "/opus64_j3o_g9_octonionic_mubs")
import verify_glennie_global_j3o as m63   # math0#519 verifier (read-only import)
import verify_j3o_g9_mubs as m64          # math0#521 verifier (read-only import)

FAILURES = []


def check(name, cond, detail=""):
    print(("PASS " if cond else "FAIL ") + name + (("  -- " + str(detail)) if detail else ""))
    if not cond:
        FAILURES.append(name)
    return cond


# ---------------------------------------------------------------------------
# Ring MQ = Q(sqrt2, sqrt3), basis (1, sqrt2, sqrt3, sqrt6), exact Fractions.
# ---------------------------------------------------------------------------
_MUL = {}
for _j in range(4):
    _MUL[(0, _j)] = (1, _j)
    _MUL[(_j, 0)] = (1, _j)
_MUL[(1, 1)] = (2, 0)   # sqrt2*sqrt2 = 2
_MUL[(1, 2)] = (1, 3)   # sqrt2*sqrt3 = sqrt6
_MUL[(2, 1)] = (1, 3)
_MUL[(1, 3)] = (2, 2)   # sqrt2*sqrt6 = 2*sqrt3
_MUL[(3, 1)] = (2, 2)
_MUL[(2, 2)] = (3, 0)   # sqrt3*sqrt3 = 3
_MUL[(2, 3)] = (3, 1)   # sqrt3*sqrt6 = 3*sqrt2
_MUL[(3, 2)] = (3, 1)
_MUL[(3, 3)] = (6, 0)   # sqrt6*sqrt6 = 6


class MQ:
    """a + b*sqrt2 + c*sqrt3 + d*sqrt6 with a,b,c,d in Q."""
    __slots__ = ("c",)

    def __init__(self, a=0, b=0, c=0, d=0):
        self.c = (F(a), F(b), F(c), F(d))

    def __add__(s, o):
        o = MQ._coerce(o)
        return MQ(*[x + y for x, y in zip(s.c, o.c)])

    __radd__ = __add__

    def __sub__(s, o):
        o = MQ._coerce(o)
        return MQ(*[x - y for x, y in zip(s.c, o.c)])

    def __rsub__(s, o):
        return MQ._coerce(o) - s

    def __neg__(s):
        return MQ(*[-x for x in s.c])

    def __mul__(s, o):
        if isinstance(o, (int, F)):
            o = F(o)
            return MQ(*[x * o for x in s.c])
        o = MQ._coerce(o)
        acc = [F(0)] * 4
        for i in range(4):
            if s.c[i] == 0:
                continue
            for j in range(4):
                if o.c[j] == 0:
                    continue
                coef, k = _MUL[(i, j)]
                acc[k] += coef * s.c[i] * o.c[j]
        return MQ(*acc)

    __rmul__ = __mul__

    def __eq__(s, o):
        if isinstance(o, (int, F)):
            o = MQ(o)
        return isinstance(o, MQ) and s.c == o.c

    def __hash__(s):
        return hash(s.c)

    def __repr__(s):
        return "MQ%s" % (s.c,)

    @staticmethod
    def _coerce(o):
        return o if isinstance(o, MQ) else MQ(o)


Z = MQ(0)
ONE = MQ(1)
INV_SQRT3 = MQ(0, 0, F(1, 3), 0)   # sqrt3/3 = 1/sqrt3
INV_SQRT6 = MQ(0, 0, 0, F(1, 6))   # sqrt6/6 = 1/sqrt6


def mq_int(n):
    return MQ(F(n))


def to_frac(x):
    """MQ -> Fraction, asserting the irrational parts vanish (exact rationality check)."""
    assert isinstance(x, MQ) and x.c[1] == 0 and x.c[2] == 0 and x.c[3] == 0, "non-rational: %r" % x
    return x.c[0]


def vec_to_frac(v):
    return [to_frac(x) for x in v]


# ---------------------------------------------------------------------------
# First-principles oracle: octonions from the seven oriented Fano lines,
# honest 3x3 Hermitian octonion matrices, X o Y = (XY + YX)/2.  No code or
# tables shared with either verifier's fast 27-coordinate implementation.
# ---------------------------------------------------------------------------
FANO = ((1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 4, 7), (1, 7, 6), (2, 5, 7), (3, 6, 5))


def fano_table():
    t = {}
    for i in range(8):
        t[(0, i)] = t[(i, 0)] = (1, i)
        if i:
            t[(i, i)] = (-1, 0)
    for line in FANO:
        for r in range(3):
            a, b, c = line[r], line[(r + 1) % 3], line[(r + 2) % 3]
            t[(a, b)], t[(b, a)] = (1, c), (-1, c)
    return t


FT = fano_table()


def omul(x, y):
    """octonion product; x, y are 8-lists of MQ."""
    r = [Z] * 8
    for i in range(8):
        if x[i] == Z:
            continue
        for j in range(8):
            if y[j] == Z:
                continue
            s, k = FT[(i, j)]
            r[k] = r[k] + (x[i] * y[j] if s == 1 else -(x[i] * y[j]))
    return r


def oconj(x):
    return [x[0]] + [-v for v in x[1:]]


def oadd(x, y):
    return [a + b for a, b in zip(x, y)]


def oscal(c, x):
    return [c * a for a in x]


def E8(i):
    """octonion unit e_i as MQ 8-list."""
    return [ONE if k == i else Z for k in range(8)]


# 27-coordinate convention (same slot notation as the issue: x1 = X23, x2 = X31, x3 = X12):
# X = (d1, d2, d3 | x1, x2, x3), each slot an octonion (8 coords).
def to_mat(x):
    M = [[None] * 3 for _ in range(3)]
    for i in range(3):
        M[i][i] = [x[i]] + [Z] * 7
    M[1][2] = list(x[3:11])
    M[2][1] = oconj(x[3:11])
    M[2][0] = list(x[11:19])
    M[0][2] = oconj(x[11:19])
    M[0][1] = list(x[19:27])
    M[1][0] = oconj(x[19:27])
    return M


def from_mat(M):
    return ([M[0][0][0], M[1][1][0], M[2][2][0]] + list(M[1][2])
            + list(M[2][0]) + list(M[0][1]))


def madd(X, Y):
    return [[oadd(X[i][j], Y[i][j]) for j in range(3)] for i in range(3)]


def msub(X, Y):
    return [[oadd(X[i][j], oscal(-1, Y[i][j])) for j in range(3)] for i in range(3)]


def mscal(c, X):
    return [[oscal(c, X[i][j]) for j in range(3)] for i in range(3)]


def mmul(X, Y):
    return [[_osum([omul(X[i][k], Y[k][j]) for k in range(3)]) for j in range(3)] for i in range(3)]


def _osum(xs):
    r = [Z] * 8
    for x in xs:
        r = oadd(r, x)
    return r


def mjordan(X, Y):
    """X o Y = (XY + YX)/2 -- the honest Jordan product, no shortcuts."""
    return mscal(F(1, 2), madd(mmul(X, Y), mmul(Y, X)))


def mU(X, Y):
    """U_X Y = 2 X o (X o Y) - (X o X) o Y."""
    return msub(mscal(2, mjordan(X, mjordan(X, Y))), mjordan(mjordan(X, X), Y))


def mtriple(X, Y, Z):
    """standard Jordan triple product {X,Y,Z} = (XoY)oZ + (ZoY)oX - (XoZ)oY."""
    return msub(madd(mjordan(mjordan(X, Y), Z), mjordan(mjordan(Z, Y), X)),
                mjordan(mjordan(X, Z), Y))


def mH8(X, Y, Z):
    """Textbook Glennie H8 exactly as defined in the pinned math0#519 manuscript
    (MANUSCRIPT.md line 25):  with {X,Y,Z} = 2((XoY)oZ + (ZoY)oX - (XoZ)oY),
        H8(X,Y,Z) = {U_X U_Y Z, Z, X o Y} - U_X U_Y U_Z (X o Y)."""
    w = mjordan(X, Y)
    return msub(mscal(2, mtriple(mU(X, mU(Y, Z)), Z, w)),
                mU(X, mU(Y, mU(Z, w))))


def mG8(A, B, C):
    """G8(A,B,C) = H8(A,B,C) - H8(B,A,C)  (math0#519 manuscript line 25)."""
    return msub(mH8(A, B, C), mH8(B, A, C))


def mtraceform(X, Y):
    """<X,Y> = tr(X o Y) = sum of the real diagonal parts of X o Y."""
    T = mjordan(X, Y)
    return T[0][0][0] + T[1][1][0] + T[2][2][0]


def mQ_comm(A, B, C):
    """Q(A,B,C) = <C, (U_B U_A - U_A U_B) U_C (A o B)>  (manuscript eq. 1.7, RHS)."""
    w = mU(C, mjordan(A, B))
    comm = msub(mU(B, mU(A, w)), mU(A, mU(B, w)))
    return mtraceform(C, comm)


def mQ_via_G8(A, B, C):
    """Q(A,B,C) = (1/3)<G8(A,B,C), C>  (manuscript eq. 1.7, LHS)."""
    return mtraceform(mG8(A, B, C), C) * F(1, 3)


def oracle_G8_vec(A, B, C):
    """27-vector of the textbook G8 (MQ entries)."""
    return from_mat(mG8(to_mat(A), to_mat(B), to_mat(C)))


def oracle_Q(A, B, C):
    return mQ_comm(to_mat(A), to_mat(B), to_mat(C))


def oracle_norm2_G8(A, B, C):
    G = mG8(to_mat(A), to_mat(B), to_mat(C))
    return mtraceform(G, G)


def oracle_ip_vec(u, v):
    """trace form on 27-vectors via honest matrices."""
    return mtraceform(to_mat(u), to_mat(v))


# ---------------------------------------------------------------------------
# Control triples (math0#523 issue text, slot notation (23,31,12))
# ---------------------------------------------------------------------------
def ctrl_A():
    """A = (0 | 1, 1, e1)."""
    return [Z] * 3 + E8(0) + E8(0) + E8(1)


def ctrl_B1():
    """B = (0 | e2, e4, e7)  (issue sign convention: Q = -4)."""
    return [Z] * 3 + E8(2) + E8(4) + E8(7)


def ctrl_B2():
    """B = (0 | 1+e2, 1+e4, 1+e6)."""
    one = E8(0)
    return [Z] * 3 + oadd(one, E8(2)) + oadd(one, E8(4)) + oadd(one, E8(6))


def ctrl_C():
    """C = diag(1, 0, -1)."""
    return [ONE, Z, -ONE] + [Z] * 24


def scale_vec(s, v):
    return [s * x for x in v]


# deterministic LCG for random dense integer triples
class LCG:
    def __init__(self, seed):
        self.s = seed

    def next(self, lo=-3, hi=3):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return lo + (self.s >> 33) % (hi - lo + 1)

    def vec(self):
        return [mq_int(self.next()) for _ in range(27)]


def frac_vec_of_int_vec(v):
    return [F(int(x.c[0])) for x in v]


# ===========================================================================
print("=== R-4 exact normalization replay: first-principles oracle vs m63 (math0#519) vs m64 (math0#521) vs math0#523 controls ===")
print("ring: Q(sqrt2,sqrt3) exact Fractions; oracle: raw Fano octonions + honest 3x3 matrix Jordan product")
print()

# --- 0. sanity: oracle octonion table is alternative and norm-multiplicative on samples
rng = LCG(12345)
ok_alt = True
ok_norm = True
for _ in range(20):
    x = [mq_int(rng.next()) for _ in range(8)]
    y = [mq_int(rng.next()) for _ in range(8)]
    z = [mq_int(rng.next()) for _ in range(8)]
    # alternative: (xx)y = x(xy)
    lhs = omul(omul(x, x), y)
    rhs = omul(x, omul(x, y))
    ok_alt = ok_alt and lhs == rhs
    # norm multiplicative: |xy|^2 = |x|^2 |y|^2
    n = lambda u: sum((v * v for v in u), Z)
    ok_norm = ok_norm and n(omul(x, y)) == n(x) * n(y)
check("O0.oracle_octonions_alternative_and_norm_multiplicative", ok_alt and ok_norm, "20 random triples")

# --- 0b. cross-validate the trace form: m63.ip (fast METRIC) vs honest matrix trace form
ok_ip = True
for _ in range(10):
    u = [mq_int(rng.next()) for _ in range(27)]
    v = [mq_int(rng.next()) for _ in range(27)]
    uf, vf = frac_vec_of_int_vec(u), frac_vec_of_int_vec(v)
    ok_ip = ok_ip and m63.ip(uf, vf) == to_frac(oracle_ip_vec(u, v)) and m64.ip(uf, vf) == to_frac(oracle_ip_vec(u, v))
check("O0b.trace_form_fast_METRIC_equals_honest_matrix_trace_form", ok_ip, "10 random vector pairs, m63.ip and m64.ip")

# --- 1. manuscript eq. (1.7): Q = (1/3)<G8,C> = <C,(U_B U_A - U_A U_B) U_C (A o B)>
ok_eq17 = True
for _ in range(6):
    A, B, C = rng.vec(), rng.vec(), rng.vec()
    ok_eq17 = ok_eq17 and mQ_via_G8(to_mat(A), to_mat(B), to_mat(C)) == mQ_comm(to_mat(A), to_mat(B), to_mat(C))
check("O1.manuscript_eq_1.7_both_forms_of_Q_agree", ok_eq17, "6 random dense triples, oracle only")

# --- 2. scale relations on random dense integer triples (componentwise, exact)
ok_s1 = ok_s2 = ok_s3 = ok_s4 = ok_s5 = ok_euler = True
n_rand = 6
for _ in range(n_rand):
    A, B, C = rng.vec(), rng.vec(), rng.vec()
    Af, Bf, Cf = frac_vec_of_int_vec(A), frac_vec_of_int_vec(B), frac_vec_of_int_vec(C)
    g_or = oracle_G8_vec(A, B, C)                       # textbook G8 (MQ)
    g_or_f = vec_to_frac(g_or)                           # rational on integer triples
    q_or = to_frac(oracle_Q(A, B, C))
    g63 = m63.G8_128(Af, Bf, Cf)
    g64 = m64.G8x64(Af, Bf, Cf)
    gr64 = m64.grad128(Af, Bf, Cf)
    gr63 = m63.grad128(Af, Bf, Cf)
    q63 = m63.Q128(Af, Bf, Cf)
    q64 = m64.Q128(Af, Bf, Cf)
    ok_s1 = ok_s1 and g63 == [128 * t for t in g_or_f]          # m63.G8_128 = 128 * textbook G8
    ok_s2 = ok_s2 and g64 == g63                                 # m64.G8x64 = m63.G8_128 (same vector)
    ok_s3 = ok_s3 and gr64 == g64 and gr63 == g63                # grad128 = G8x64 = G8_128
    ok_s4 = ok_s4 and q63 == q64 == 128 * q_or                   # Q128 = 128 * Q
    ok_s5 = ok_s5 and m63.ip(g_or_f, Cf) == 3 * q_or             # <G8_textbook, C> = 3Q (Euler)
    ok_euler = ok_euler and to_frac(oracle_ip_vec(g_or, C)) == 3 * q_or
check("S1.m63.G8_128_=_128_x_textbook_G8", ok_s1, "%d random dense triples, all 27 components" % n_rand)
check("S2.m64.G8x64_=_m63.G8_128_(same_vector_despite_names)", ok_s2, "%d random dense triples" % n_rand)
check("S3.m64.grad128_=_m64.G8x64_=_m63.grad128_=_m63.G8_128", ok_s3, "%d random dense triples" % n_rand)
check("S4.m63.Q128_=_m64.Q128_=_128_x_oracle_Q", ok_s4, "%d random dense triples" % n_rand)
check("S5.<textbook_G8,C>_=_3Q_(Euler,_fast_ip)", ok_s5, "%d random dense triples" % n_rand)
check("S5b.<textbook_G8,C>_=_3Q_(Euler,_honest_oracle_ip)", ok_euler, "%d random dense triples" % n_rand)

# --- 3. first-principles gradient identity: textbook G8 = grad_C Q
# cubic extraction: p(C+H) - p(C-H) - 2p(H) = 2<grad p(C), H> for all 27 basis directions H
ok_grad = True
dirs = 0
for _ in range(3):
    A, B, C = rng.vec(), rng.vec(), rng.vec()
    g_or = oracle_G8_vec(A, B, C)
    for k in range(27):
        H = [ONE if i == k else Z for i in range(27)]
        Cp = [c + h for c, h in zip(C, H)]
        Cm = [c - h for c, h in zip(C, H)]
        lhs = oracle_Q(A, B, Cp) - oracle_Q(A, B, Cm) - 2 * oracle_Q(A, B, H)
        rhs = 2 * oracle_ip_vec(g_or, H)
        ok_grad = ok_grad and lhs == rhs
        dirs += 1
check("G1.textbook_G8_=_grad_C_Q_(cubic_extraction_all_27_directions)", ok_grad, "%d direction evaluations on 3 random triples, oracle only" % dirs)

# --- 4. multidegree of G8: (3,3,2) -- degree 3 in A, 3 in B, 2 in C
# (consistent with G8 = grad_C Q8 where Q8 has multidegree (3,3,3); the associative
# word form H8 = 1/2(xyzyxzxy + yxzxyzyx) shows x^3 y^3 z^2).  Exact integer scales:
ok_hom = True
for _ in range(4):
    A, B, C = rng.vec(), rng.vec(), rng.vec()
    g = oracle_G8_vec(A, B, C)
    ok_hom = ok_hom and oracle_G8_vec(scale_vec(mq_int(2), A), B, C) == [8 * t for t in g]
    ok_hom = ok_hom and oracle_G8_vec(A, scale_vec(mq_int(3), B), C) == [27 * t for t in g]
    ok_hom = ok_hom and oracle_G8_vec(A, B, scale_vec(mq_int(2), C)) == [4 * t for t in g]
check("H1.G8_multidegree_(3,3,2)_exact_integer_scales", ok_hom, "2A/3B/2C scalings on 4 random triples (deg 3,3,2)")

# --- 5. math0#523 Control 1 (issue sign convention B = +(0|e2,e4,e7)): Q=-4, ||G8||^2=72
A1, B1, C1 = ctrl_A(), ctrl_B1(), ctrl_C()
q1 = to_frac(oracle_Q(A1, B1, C1))
n1 = to_frac(oracle_norm2_G8(A1, B1, C1))
g1 = vec_to_frac(oracle_G8_vec(A1, B1, C1))
ip1 = to_frac(oracle_ip_vec(oracle_G8_vec(A1, B1, C1), C1))
check("C1.unnormalized_Q_=_-4", q1 == F(-4), "Q = %s" % q1)
check("C1.unnormalized_||G8||^2_=_72", n1 == F(72), "||G8||^2 = %s" % n1)
check("C1.unnormalized_<G8,C>_=_3Q_=_-12", ip1 == F(-12), "<G8,C> = %s" % ip1)
# cross-checks against the shipped verifiers on the same triple
A1f, B1f, C1f = frac_vec_of_int_vec(A1), frac_vec_of_int_vec(B1), frac_vec_of_int_vec(C1)
check("C1.xcheck_m63.Q128_=_-512", m63.Q128(A1f, B1f, C1f) == -512, "m63.Q128 = %s" % m63.Q128(A1f, B1f, C1f))
check("C1.xcheck_m64.Q128_=_-512", m64.Q128(A1f, B1f, C1f) == -512)
check("C1.xcheck_m63.G8_128_=_128x_oracle", m63.G8_128(A1f, B1f, C1f) == [128 * t for t in g1])
check("C1.xcheck_m64.G8x64_=_m63.G8_128", m64.G8x64(A1f, B1f, C1f) == m63.G8_128(A1f, B1f, C1f))
check("C1.xcheck_m64.grad128_=_m64.G8x64", m64.grad128(A1f, B1f, C1f) == m64.G8x64(A1f, B1f, C1f))
# m64's own normalized quantity on this triple: g8_m64 = G8x64/64 = 2x textbook
n1_m64scale = m64.ip([t * F(1, 64) for t in m64.G8x64(A1f, B1f, C1f)],
                     [t * F(1, 64) for t in m64.G8x64(A1f, B1f, C1f)])
check("C1.m64_scale_(G8x64/64)_||.||^2_=_288_=_4x72", n1_m64scale == F(288), "||G8x64/64||^2 = %s" % n1_m64scale)
ip_m64scale = m64.ip([t * F(1, 64) for t in m64.G8x64(A1f, B1f, C1f)], C1f)
check("C1.m64_scale_<G8x64/64,C>_=_6Q_=_-24", ip_m64scale == F(-24), "<G8x64/64,C> = %s" % ip_m64scale)

# --- 6. Control 1 normalized (A/sqrt3, B/sqrt3): Q=-4/27, ||G8||^2=8/81 -- computed directly in Q(sqrt2,sqrt3)
A1n = scale_vec(INV_SQRT3, A1)
B1n = scale_vec(INV_SQRT3, B1)
q1n = oracle_Q(A1n, B1n, C1)
n1n = oracle_norm2_G8(A1n, B1n, C1)
check("C1n.normalized_Q_=_-4/27", q1n == MQ(F(-4, 27)), "Q = %r" % q1n)
check("C1n.normalized_||G8||^2_=_8/81", n1n == MQ(F(8, 81)), "||G8||^2 = %r" % n1n)
check("C1n.normalized_<G8,C>_=_3Q", oracle_ip_vec(oracle_G8_vec(A1n, B1n, C1), C1) == 3 * q1n)
# cross-check with m64's own K-field witness (witness_K has B negated -> Q=+4/27)
wA, wB, wC = m64.witness_K()
qw = m64.K.lift(m64.Q128(wA, wB, wC)) * F(1, 128)
gw = m64.scal(F(1, 128), m64.G8x64(wA, wB, wC))
nw = m64.K.lift(m64.ip(gw, gw))
check("C1n.xcheck_m64.witness_K_Q_=_+4/27_(B_negated)", qw == F(4, 27), "Q = %s" % qw)
check("C1n.xcheck_m64.witness_K_||G8x64/128||^2_=_8/81", nw == F(8, 81), "||G8x64/128||^2 = %s" % nw)
gw64 = m64.scal(F(1, 64), m64.G8x64(wA, wB, wC))
check("C1n.xcheck_m64.witness_K_||G8x64/64||^2_=_32/81_(m64_claimed_scale)",
      m64.K.lift(m64.ip(gw64, gw64)) == F(32, 81))

# --- 7. math0#523 Control 2: B = (0|1+e2,1+e4,1+e6): Q=0, ||G8||^2=40; normalized (A/sqrt3, B/sqrt6): 5/729
A2, B2, C2 = ctrl_A(), ctrl_B2(), ctrl_C()
q2 = to_frac(oracle_Q(A2, B2, C2))
n2 = to_frac(oracle_norm2_G8(A2, B2, C2))
g2 = oracle_G8_vec(A2, B2, C2)
check("C2.unnormalized_Q_=_0", q2 == F(0), "Q = %s" % q2)
check("C2.unnormalized_||G8||^2_=_40_(Q=0_but_G8!=0)", n2 == F(40) and any(t != Z for t in g2), "||G8||^2 = %s" % n2)
A2n = scale_vec(INV_SQRT3, A2)
B2n = scale_vec(INV_SQRT6, B2)
q2n = oracle_Q(A2n, B2n, C2)
n2n = oracle_norm2_G8(A2n, B2n, C2)
check("C2n.normalized_Q_=_0", q2n == Z, "Q = %r" % q2n)
check("C2n.normalized_||G8||^2_=_5/729", n2n == MQ(F(5, 729)), "||G8||^2 = %r" % n2n)
# homogeneity cross-check of the normalized value: 40 / (3^3 * 6^3) = 40/5832 = 5/729
check("C2n.homogeneity_crosscheck_40/5832_=_5/729", F(40, 5832) == F(5, 729))

# --- 8. opus63 canonical(1) cross-check (B negated vs issue control): Q=+4, Q128=512, ||G8_128/128||^2=72
cA, cB, cC = m63.canonical(1)
cAf, cBf, cCf = ([F(t) for t in cA], [F(t) for t in cB], [F(t) for t in cC])
check("X1.m63.canonical(1)_Q128_=_512", m63.Q128(cAf, cBf, cCf) == 512)
gc = m63.G8_128(cAf, cBf, cCf)
check("X1.m63.canonical(1)_||G8_128/128||^2_=_72", m63.ip([t * F(1, 128) for t in gc], [t * F(1, 128) for t in gc]) == F(72))
check("X1.m63.canonical(1)_<G8_128/128,C>_=_12_=_3Q", m63.ip([t * F(1, 128) for t in gc], cCf) == F(12))
check("X1.m64.G8x64(canonical(1))_=_m63.G8_128(canonical(1))", m64.G8x64(cAf, cBf, cCf) == gc)
check("X1.m64.grad128(canonical(1))_=_m63.G8_128(canonical(1))", m64.grad128(cAf, cBf, cCf) == gc)

# --- 9. Banach-bound arithmetic (opus64 MANUSCRIPT section 6): exact Fractions
# M = (4/27) * 2^(-3/2)  =>  M^2 = (16/729)/8 = 2/729
M2 = F(4, 27) ** 2 * F(1, 8)
check("B1.M^2_=_2/729", M2 == F(2, 729), "M^2 = %s" % M2)
# opus64: ||G8_m64||^2 = 4||grad Q8||^2 <= 4*(3M*|C|^2)^2 with |C|^2=2  =>  4*36*M^2 = 32/81
check("B2.opus64_bound_4*36*M^2_=_32/81_(their_doubled_G8)", 4 * 36 * M2 == F(32, 81), "4*36*M^2 = %s" % (4 * 36 * M2))
# rescaled to the standard/textbook G8 = grad_C Q8: ||G8||^2 <= 36*M^2 = 8/81
check("B3.standard_bound_36*M^2_=_8/81_(textbook_G8)", 36 * M2 == F(8, 81), "36*M^2 = %s" % (36 * M2))
check("B4.ratio_32/81_=_4x_8/81_(the_4x_norm^2_discrepancy)", F(32, 81) == 4 * F(8, 81))
# attained: normalized control 1 gives exactly 8/81 (checked in C1n) => sharp
check("B5.sharpness_8/81_attained_at_normalized_canonical_triple", n1n == MQ(F(8, 81)))

# --- 10. summary of exact scale factors
print()
print("=== EXACT SCALE FACTORS (all verified componentwise above) ===")
print("textbook G8 (math0#519 manuscript line 25; = math0#523 control G8; = grad_C Q8):  G8_std")
print("  m63.G8_128      = 128 * G8_std   (verify_glennie_global_j3o.py:692-693)")
print("  m64.G8x64       = 128 * G8_std   (verify_j3o_g9_mubs.py:421-422)  -- SAME vector as m63.G8_128")
print("  m64.grad128     = 128 * G8_std   (verify_j3o_g9_mubs.py:439-449) -- = nabla_C(128 Q8)")
print("  m64 manuscript/verifier 'G8' = G8x64/64 = 2 * G8_std  (verify_j3o_g9_mubs.py:1342)")
print("  => m64's <G8,C>=6Q8 and sup||G8||^2=32/81 are exactly 2x / 4x the math0#523 control")
print("     <G8,C>=3Q and ||G8||^2 = 72 unnormalized / 8/81 normalized.")
print("  => m64's Banach argument proves ||2*grad Q8||^2 <= 32/81, i.e. ||grad Q8||^2 <= 8/81,")
print("     which IS the standard sharp bound sup||G8_std||^2 = 8/81 (attained at the canonical triple).")

print()
if FAILURES:
    print("RESULT: FAIL (%d failures): %s" % (len(FAILURES), FAILURES))
    sys.exit(1)
print("RESULT: ALL CHECKS PASS (0 failures)")
sys.exit(0)
