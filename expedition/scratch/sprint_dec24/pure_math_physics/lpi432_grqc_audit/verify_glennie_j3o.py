#!/usr/bin/env python3
"""verify_glennie_j3o.py -- clean-room, zero-float exact verifier for the Glennie G8
claims of Paper VI ("Octonionic Reality") of lukehutch/gr-qc @ c49d9242af04.

Written from first principles (standard textbook definitions: Cayley-Dickson doubling,
Hermitian 3x3 matrices with the symmetrised product, McCrimmon's H8/G8 form of Glennie's
degree-8 s-identity).  No code or text from the audited repository is reused.  Paper VI is
cited only for WHAT it claims (equation labels), never for how it computes.

Arithmetic: int and fractions.Fraction only, plus a tiny exact field QSqrt = Q(sqrt2, sqrt3)
(elements a + b*sqrt2 + c*sqrt3 + d*sqrt6 with Fraction coefficients) for the irrational
4/27 attainment point.  There is no floating point anywhere and no bare `assert`:
every check goes through `CHECK(name, condition, detail)` which records the outcome; the
script exits 0 iff every check passed (exit 1 otherwise), so it behaves identically under
`python3 -O`.

Run:  python3 -I -B verify_glennie_j3o.py [--json OUT.json]
"""
import json
import sys
from fractions import Fraction as F
from itertools import permutations

RESULTS = []


def CHECK(name, cond, detail=""):
    ok = bool(cond)
    RESULTS.append({"check": name, "pass": ok, "detail": str(detail)})
    return ok


# ---------------------------------------------------------------------------
# 0. Exact field Q(sqrt2, sqrt3): basis (1, r2, r3, r6)
# ---------------------------------------------------------------------------
# Basis element m (0..3) of Q(sqrt2, sqrt3) is sqrt(prod of primes whose bit is set in m):
# m=0 -> 1, m=1 -> sqrt2, m=2 -> sqrt3, m=3 -> sqrt6.  Then basis(m)*basis(n) equals
# sqfree_scale(m & n) * basis(m ^ n), a generic structure-constant rule for multiquadratic fields.
SQRT_PRIMES = (2, 3)


def sqfree_scale(mask):
    out = 1
    for bit, prime in enumerate(SQRT_PRIMES):
        if (mask >> bit) & 1:
            out *= prime
    return out


class QSqrt:
    __slots__ = ("c",)

    def __init__(self, a=0, b=0, c=0, d=0):
        self.c = (F(a), F(b), F(c), F(d))

    @staticmethod
    def lift(x):
        return x if isinstance(x, QSqrt) else QSqrt(x)

    def __add__(self, o):
        o = QSqrt.lift(o)
        return QSqrt(*[self.c[m] + o.c[m] for m in range(4)])

    __radd__ = __add__

    def __neg__(self):
        return QSqrt(*[-t for t in self.c])

    def __sub__(self, o):
        return self + (-QSqrt.lift(o))

    def __rsub__(self, o):
        return QSqrt.lift(o) - self

    def __mul__(self, o):
        o = QSqrt.lift(o)
        out = [F(0)] * 4
        for m in range(4):
            if self.c[m] == 0:
                continue
            for n in range(4):
                if o.c[n] != 0:
                    out[m ^ n] += sqfree_scale(m & n) * self.c[m] * o.c[n]
        return QSqrt(*out)

    __rmul__ = __mul__

    def __eq__(self, o):
        return self.c == QSqrt.lift(o).c

    def __hash__(self):
        return hash(self.c)

    def __repr__(self):
        return "QSqrt%s" % (tuple(str(t) for t in self.c),)


def is_zero(x):
    return x == 0


# ---------------------------------------------------------------------------
# 1. Cayley-Dickson algebras R(1), C(2), H(4), O(8) via signed basis tables
#    doubling rule (a,b)(c,d) = (a c - conj(d) b, d a + b conj(c))
# ---------------------------------------------------------------------------
def cd_basis_product(n, i, j):
    """Return (sign, k) with e_i e_j = sign * e_k in the dimension-n CD algebra."""
    if n == 1:
        return 1, 0
    h = n // 2
    ia, ib = (i, None) if i < h else (None, i - h)
    ja, jb = (j, None) if j < h else (None, j - h)

    def conj_sign(k):  # conj(e_k) = +e_0 if k==0 else -e_k
        return 1 if k == 0 else -1

    if ia is not None and ja is not None:      # (x,0)(y,0) = (xy, 0)
        s, k = cd_basis_product(h, ia, ja)
        return s, k
    if ia is not None and jb is not None:      # (x,0)(0,y) = (0, y x)
        s, k = cd_basis_product(h, jb, ia)
        return s, k + h
    if ib is not None and ja is not None:      # (0,x)(y,0) = (0, x conj(y))
        s, k = cd_basis_product(h, ib, ja)
        return s * conj_sign(ja), k + h
    # (0,x)(0,y) = (-conj(y) x, 0)
    s, k = cd_basis_product(h, jb, ib)
    return -s * conj_sign(jb), k


class Alg:
    def __init__(self, n, table=None):
        self.n = n
        if table is None:
            table = [[cd_basis_product(n, i, j) for j in range(n)] for i in range(n)]
        self.table = table
        self.terms = [(i, j, s, k) for i in range(n) for j in range(n) for (s, k) in [table[i][j]]]

    def zero(self):
        return tuple(F(0) for _ in range(self.n))

    def one(self):
        return tuple(F(1) if i == 0 else F(0) for i in range(self.n))

    def e(self, k, coef=1):
        return tuple(F(coef) if i == k else F(0) for i in range(self.n))

    def mul(self, x, y):
        out = [0] * self.n
        for i, j, s, k in self.terms:
            xi = x[i]
            if is_zero(xi):
                continue
            yj = y[j]
            if is_zero(yj):
                continue
            out[k] = out[k] + (xi * yj if s > 0 else -(xi * yj))
        return tuple(out)

    @staticmethod
    def add(x, y):
        return tuple(a + b for a, b in zip(x, y))

    @staticmethod
    def sub(x, y):
        return tuple(a - b for a, b in zip(x, y))

    @staticmethod
    def scale(c, x):
        return tuple(c * a for a in x)

    @staticmethod
    def conj(x):
        return (x[0],) + tuple(-a for a in x[1:])

    @staticmethod
    def re(x):
        return x[0]

    @staticmethod
    def re_mul(x, y):
        """Re(x y) = x0 y0 - sum_k xk yk in every Cayley-Dickson algebra (checked in A0)."""
        acc = x[0] * y[0]
        for a, b in zip(x[1:], y[1:]):
            acc = acc - a * b
        return acc

    @staticmethod
    def norm2(x):
        acc = 0
        for a in x:
            acc = acc + a * a
        return acc


def fano_table(triples):
    """Octonion signed table from a list of oriented Fano triples (a,b,c): e_a e_b = e_c."""
    t = [[None] * 8 for _ in range(8)]
    for i in range(8):
        t[0][i] = (1, i)
        t[i][0] = (1, i)
    for i in range(1, 8):
        t[i][i] = (-1, 0)
    for (a, b, c) in triples:
        for (x, y, z) in ((a, b, c), (b, c, a), (c, a, b)):
            t[x][y] = (1, z)
            t[y][x] = (-1, z)
    return t


# ---------------------------------------------------------------------------
# 2. Hermitian 3x3 (or nxn) matrices over an algebra; Jordan structure
# ---------------------------------------------------------------------------
class Herm:
    def __init__(self, A, n=3):
        self.A = A
        self.n = n

    def zero(self):
        return [[self.A.zero() for _ in range(self.n)] for _ in range(self.n)]

    def ident(self):
        return [[self.A.one() if i == j else self.A.zero() for j in range(self.n)] for i in range(self.n)]

    def build(self, diag, off):
        """diag: list of n scalars; off: dict {(i,j): alg element} for i<j."""
        M = self.zero()
        for i in range(self.n):
            M[i][i] = self.A.e(0, diag[i]) if not isinstance(diag[i], tuple) else diag[i]
        for (i, j), u in off.items():
            M[i][j] = u
            M[j][i] = self.A.conj(u)
        return M

    def matmul(self, X, Y):
        A = self.A
        n = self.n
        Z = self.zero()
        for i in range(n):
            for j in range(n):
                acc = A.zero()
                for k in range(n):
                    acc = A.add(acc, A.mul(X[i][k], Y[k][j]))
                Z[i][j] = acc
        return Z

    def add(self, X, Y):
        return [[self.A.add(X[i][j], Y[i][j]) for j in range(self.n)] for i in range(self.n)]

    def sub(self, X, Y):
        return [[self.A.sub(X[i][j], Y[i][j]) for j in range(self.n)] for i in range(self.n)]

    def scale(self, c, X):
        return [[self.A.scale(c, X[i][j]) for j in range(self.n)] for i in range(self.n)]

    def jordan(self, X, Y):
        return self.scale(F(1, 2), self.add(self.matmul(X, Y), self.matmul(Y, X)))

    def tr(self, X):
        acc = 0
        for i in range(self.n):
            acc = acc + X[i][i][0]
        return acc

    def inner(self, X, Y):
        return self.tr(self.jordan(X, Y))

    def U(self, X, Y):
        return self.sub(self.scale(2, self.jordan(X, self.jordan(X, Y))), self.jordan(self.jordan(X, X), Y))

    # --- Hermitian-exploiting fast paths (used only in `protocol`; equality to the generic
    #     definitions is re-proved on the protocol inputs) ---------------------------------
    def jordan_h(self, X, Y):
        A, n = self.A, self.n
        Z = self.zero()
        for i in range(n):
            acc = 0
            for k in range(n):
                acc = acc + A.re_mul(X[i][k], Y[k][i])
            Z[i][i] = A.e(0, 0)
            Z[i][i] = (acc,) + Z[i][i][1:]
            for j in range(i + 1, n):
                s = A.zero()
                for k in range(n):
                    s = A.add(s, A.add(A.mul(X[i][k], Y[k][j]), A.mul(Y[i][k], X[k][j])))
                s = A.scale(F(1, 2), s)
                Z[i][j] = s
                Z[j][i] = A.conj(s)
        return Z

    def inner_h(self, X, Y):
        acc = 0
        for i in range(self.n):
            for k in range(self.n):
                acc = acc + self.A.re_mul(X[i][k], Y[k][i])
        return acc

    def U_h(self, X, Y):
        j = self.jordan_h
        return self.sub(self.scale(2, j(X, j(X, Y))), j(j(X, X), Y))

    def triple(self, X, Y, Z):
        j = self.jordan
        return self.scale(2, self.sub(self.add(j(j(X, Y), Z), j(j(Z, Y), X)), j(j(X, Z), Y)))

    def is_zero(self, X):
        return all(is_zero(c) for row in X for el in row for c in el)

    def equal(self, X, Y):
        return self.is_zero(self.sub(X, Y))

    def is_hermitian(self, X):
        return all(self.A.conj(X[i][j]) == X[j][i] for i in range(self.n) for j in range(self.n)) and \
            all(all(is_zero(c) for c in X[i][i][1:]) for i in range(self.n))

    # --- Glennie (McCrimmon form) ---------------------------------------
    def H8(self, X, Y, Z):
        UXUYZ = self.U(X, self.U(Y, Z))
        XY = self.jordan(X, Y)
        first = self.triple(UXUYZ, Z, XY)
        second = self.U(X, self.U(Y, self.U(Z, XY)))
        return self.sub(first, second)

    def G8(self, X, Y, Z):
        return self.sub(self.H8(X, Y, Z), self.H8(Y, X, Z))

    def Qop(self, A_, B_, C_):
        """Operational witness <C, (U_B U_A - U_A U_B) U_C (A o B)>."""
        w = self.U(C_, self.jordan(A_, B_))
        return self.inner(C_, self.sub(self.U(B_, self.U(A_, w)), self.U(A_, self.U(B_, w))))

    # --- generic cubic norm data (valid for n = 3) -------------------------
    def charpoly(self, X):
        X2 = self.jordan(X, X)
        X3 = self.jordan(X, X2)
        T = self.tr(X)
        t2 = self.tr(X2)
        t3 = self.tr(X3)
        S = (T * T - t2) * F(1, 2)
        N = t3 * F(1, 3) - T * t2 * F(1, 2) + T * T * T * F(1, 6)
        return T, S, N, X2, X3


# ---------------------------------------------------------------------------
# 3. deterministic pseudo-random rationals (no `random` module state issues)
# ---------------------------------------------------------------------------
class LCG:
    def __init__(self, seed):
        self.s = seed % (2 ** 61 - 1) or 1

    def nxt(self):
        self.s = (self.s * 1103515245 * 48271 + 12345) % (2 ** 61 - 1)
        return self.s

    def frac(self, lo=-3, hi=3, den=4):
        span = (hi - lo) * den
        return F(lo) + F(self.nxt() % (span + 1), den)


def rand_alg(A, rng):
    return tuple(rng.frac() for _ in range(A.n))


def rand_herm(H, rng):
    diag = [rng.frac() for _ in range(H.n)]
    off = {(i, j): rand_alg(H.A, rng) for i in range(H.n) for j in range(i + 1, H.n)}
    return H.build(diag, off)


# ---------------------------------------------------------------------------
# 4. tiny exact multivariate polynomial ring over Q (for inequality certificates)
# ---------------------------------------------------------------------------
class Poly:
    def __init__(self, terms=None, nv=7):
        self.nv = nv
        self.t = {}
        if terms:
            for m, c in terms.items():
                if c != 0:
                    self.t[m] = F(c)

    @staticmethod
    def var(i, nv):
        m = [0] * nv
        m[i] = 1
        return Poly({tuple(m): 1}, nv)

    @staticmethod
    def const(c, nv):
        return Poly({tuple([0] * nv): c}, nv)

    def __add__(self, o):
        o = o if isinstance(o, Poly) else Poly.const(o, self.nv)
        r = dict(self.t)
        for m, c in o.t.items():
            r[m] = r.get(m, 0) + c
        return Poly(r, self.nv)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.t.items()}, self.nv)

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Poly) else Poly.const(o, self.nv)))

    def __rsub__(self, o):
        return Poly.const(o, self.nv) - self

    def __mul__(self, o):
        o = o if isinstance(o, Poly) else Poly.const(o, self.nv)
        r = {}
        for m1, c1 in self.t.items():
            for m2, c2 in o.t.items():
                m = tuple(a + b for a, b in zip(m1, m2))
                r[m] = r.get(m, 0) + c1 * c2
        return Poly(r, self.nv)

    __rmul__ = __mul__

    def is_zero(self):
        return all(c == 0 for c in self.t.values())


# ---------------------------------------------------------------------------
# 4b. operational protocol: sequential Lueders instruments
# ---------------------------------------------------------------------------
def spectral(Hm, X):
    """Spin-1 spectral projectors (P+, P0, P-) of X with X^3 = X."""
    X2 = Hm.jordan(X, X)
    I = Hm.ident()
    return (Hm.scale(F(1, 2), Hm.add(X2, X)), Hm.sub(I, X2), Hm.scale(F(1, 2), Hm.sub(X2, X)))


def herm_basis(Hm):
    """Real basis of the Hermitian matrices (27 elements for J3(O))."""
    A = Hm.A
    out = []
    for i in range(Hm.n):
        out.append(Hm.build([1 if k == i else 0 for k in range(Hm.n)], {}))
    for i in range(Hm.n):
        for j in range(i + 1, Hm.n):
            for k in range(A.n):
                out.append(Hm.build([0] * Hm.n, {(i, j): A.e(k)}))
    return out


def protocol(Hm, A_, B_, C_):
    """Expand <C, (U_B U_A - U_A U_B) U_C (A o B)> into joint sequential-Lueders probabilities.

    L_A = 1/2 (U_{P+} - U_{I-P+} - U_{P-} + U_{I-P-});  U_X = 2U_{P+} + 2U_{P-} - U_{P+ + P-};
    B = Q+ - Q- (rank-1 eigenstates as preparations, weights +-1); readout C = R+ - R-.
    Settings: rho(2) x L_A-instrument(2) x {C,A,B} sharp|coarse (2^3) x order(2) = 64.
    Zero-weight outcomes (P0/R0/complements) are kept for the normalisation check.

    Speed-ups (each PROVED inside this function, otherwise the run fails):
      * every rank-1 projector P used satisfies U_P(E) = <P,E> P on all basis elements E
        (hence for all Y by linearity of U_P);
      * U_{I-P}(Y) = Y - 2 P o Y + U_P(Y) for idempotent P (checked against the generic U);
      * jordan_h / inner_h agree exactly with the generic definitions on the inputs."""
    I = Hm.ident()
    Pp, P0, Pm = spectral(Hm, A_)
    Qp, Q0, Qm = spectral(Hm, B_)
    Rp, R0, Rm = spectral(Hm, C_)
    half = F(1, 2)
    proofs = True
    basis = herm_basis(Hm)
    for P in (Pp, P0, Pm, Qp, Q0, Qm, Rp, R0, Rm):
        proofs &= Hm.equal(Hm.jordan_h(P, P), P) and Hm.tr(P) == 1
        for E in basis:
            proofs &= Hm.equal(Hm.U_h(P, E), Hm.scale(Hm.inner_h(P, E), P))
    Yt = Hm.add(Hm.add(A_, Hm.scale(F(2, 3), B_)), Hm.jordan(B_, C_))
    proofs &= Hm.equal(Hm.jordan_h(A_, Yt), Hm.jordan(A_, Yt)) and Hm.inner_h(B_, Yt) == Hm.inner(B_, Yt)
    proofs &= Hm.equal(Hm.U(Hm.sub(I, Pp), Yt), Hm.add(Hm.sub(Yt, Hm.scale(2, Hm.jordan(Pp, Yt))), Hm.U(Pp, Yt)))

    def r1(P):
        return ("r1", P)

    def co(P):  # the projector I - P with P rank-1
        return ("co", P)

    def fastU(proj, X):
        kind, P = proj
        if kind == "r1":
            return Hm.scale(Hm.inner_h(P, X), P)
        return Hm.add(Hm.sub(X, Hm.scale(2, Hm.jordan_h(P, X))), Hm.scale(Hm.inner_h(P, X), P))

    def sharp(p, z, m):
        return [(r1(p), 2), (r1(m), 2), (r1(z), 0)]

    def coarse(p, z, m):
        return [(co(z), -1), (r1(z), 0)]

    cache = {}

    def U(key, proj, X):
        k = (key, id(X))
        if k not in cache:
            cache[k] = (fastU(proj, X), X)  # keep X alive so id() stays unique
        return cache[k][0]

    readout = [(Rp, 1), (Rm, -1), (R0, 0)]
    n_tr, n_set = 0, 0
    sum_wp, sum_abs, sum_w2 = 0, 0, 0
    all_norm, wsum_zero = True, True
    min_p = max_p = None
    min_p_all = None
    v_s, V_ind = [], 0
    for rho, cr in ((Qp, 1), (Qm, -1)):
        for li, la in enumerate((((r1(Pp), half), (co(Pp), -half)), ((r1(Pm), -half), (co(Pm), half)))):
            for cm in (sharp, coarse):
                for am in (sharp, coarse):
                    for bm in (sharp, coarse):
                        for order in ("BA", "AB"):
                            n_set += 1
                            st2 = am(Pp, P0, Pm) if order == "BA" else bm(Qp, Q0, Qm)
                            st3 = bm(Qp, Q0, Qm) if order == "BA" else am(Pp, P0, Pm)
                            osg = 1 if order == "BA" else -1
                            tag2 = ("A" if order == "BA" else "B") + (am.__name__ if order == "BA" else bm.__name__)
                            tag3 = ("B" if order == "BA" else "A") + (bm.__name__ if order == "BA" else am.__name__)
                            ptot, swp, sw2p, swsum = 0, 0, 0, 0
                            for i0, (p0, w0) in enumerate(la):
                                s0 = U(("L", li, i0), p0, rho)
                                for i1, (p1, w1) in enumerate(cm(Rp, R0, Rm)):
                                    s1 = U(("C", cm.__name__, i1), p1, s0)
                                    for i2, (p2, w2) in enumerate(st2):
                                        s2 = U((tag2, i2), p2, s1)
                                        for i3, (p3, w3) in enumerate(st3):
                                            s3 = U((tag3, i3), p3, s2)
                                            for (rl, wr) in readout:
                                                p = Hm.inner_h(rl, s3)
                                                w = osg * wr * cr * (w0 * w1) * (w2 * w3)
                                                ptot = ptot + p
                                                swsum = swsum + w
                                                min_p_all = p if min_p_all is None else _mn(min_p_all, p)
                                                if w != 0:
                                                    n_tr += 1
                                                    swp = swp + w * p
                                                    sw2p = sw2p + w * w * p
                                                    sum_abs += abs(w)
                                                    sum_w2 += w * w
                                                    min_p = p if min_p is None else _mn(min_p, p)
                                                    max_p = p if max_p is None else _mx(max_p, p)
                                                    V_ind = V_ind + w * w * p * (1 - p)
                            all_norm &= (ptot == 1)
                            wsum_zero &= (swsum == 0)
                            sum_wp = sum_wp + swp
                            v_s.append(sw2p - swp * swp)
    V64 = 0
    for v in v_s:
        V64 = V64 + v
    return {"n_tracked": n_tr, "n_settings": n_set, "sum_wp": sum_wp, "sum_abs_w": sum_abs,
            "sum_w2": sum_w2, "all_normalised": all_norm, "setting_wsum_zero": wsum_zero,
            "min_p": min_p, "max_p": max_p, "min_p_all": min_p_all if not isinstance(min_p_all, QSqrt) else 0,
            "v_s": v_s, "V64": V64, "V_indep": V_ind, "shortcut_proofs": proofs}


def _mn(a, b):
    if isinstance(a, QSqrt) or isinstance(b, QSqrt):
        return a  # ordering not needed over Q(sqrt2,sqrt3) (only rational-point ranges are claimed)
    return a if a <= b else b


def _mx(a, b):
    if isinstance(a, QSqrt) or isinstance(b, QSqrt):
        return a
    return a if a >= b else b


def ceil_frac(x):
    x = F(x)
    return -((-x.numerator) // x.denominator)


def isqrt(n):
    if n < 0:
        raise ValueError("isqrt of negative")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def sqrt_sum_bracket(vals, K=10 ** 15):
    """Certified lower/upper rational bounds on sum_s sqrt(v_s) (v_s >= 0 rational)."""
    lo, hi = F(0), F(0)
    for v in vals:
        v = F(v)
        if v < 0:
            raise ValueError("negative variance")
        n, d = v.numerator, v.denominator
        r = isqrt(n * d * K * K)
        lo += F(r, d * K)
        hi += F(r + 1, d * K)
    return lo, hi


def dec(x, digits):
    x = F(x)
    s = "-" if x < 0 else ""
    x = abs(x)
    q = x.numerator * 10 ** digits // x.denominator
    return s + str(q // 10 ** digits) + "." + str(q % 10 ** digits).zfill(digits)


# ---------------------------------------------------------------------------
# 5. the checks
# ---------------------------------------------------------------------------
# Oriented Fano lines as stated in Paper VI (mathematical data, re-encoded): "ijk" means e_i e_j = e_k.
PAPER_FANO_LINES = "123 145 246 347 176 257 365"
PAPER_FANO = [tuple(int(ch) for ch in word) for word in PAPER_FANO_LINES.split()]


def main(argv):
    out_json = None
    if "--json" in argv:
        out_json = argv[argv.index("--json") + 1]
    rng = LCG(20261230)

    R, Cx, Hq, O = Alg(1), Alg(2), Alg(4), Alg(8)
    # ---- 5.0 algebra sanity -------------------------------------------------
    OF = Alg(8, fano_table(PAPER_FANO))
    CHECK("A0.cd_table_equals_paper_fano_table",
          all(O.table[i][j] == OF.table[i][j] for i in range(8) for j in range(8)),
          "CD doubling with e_{4+k}=e_k*l reproduces the 7 oriented Fano triples")
    alt_ok, nm_ok = True, True
    for _ in range(6):
        x, y = rand_alg(O, rng), rand_alg(O, rng)
        alt_ok &= O.mul(x, O.mul(x, y)) == O.mul(O.mul(x, x), y)
        alt_ok &= O.mul(O.mul(y, x), x) == O.mul(y, O.mul(x, x))
        nm_ok &= O.norm2(O.mul(x, y)) == O.norm2(x) * O.norm2(y)
    CHECK("A0.octonions_alternative", alt_ok)
    CHECK("A0.octonion_norm_multiplicative", nm_ok)
    e1, e2, e4 = O.e(1), O.e(2), O.e(4)
    assoc = O.sub(O.mul(O.mul(e1, e2), e4), O.mul(e1, O.mul(e2, e4)))
    CHECK("A0.octonions_nonassociative", O.norm2(assoc) == 4, "(e1 e2)e4 - e1(e2 e4) = %s" % (assoc,))
    hq_assoc = True
    for _ in range(4):
        x, y, z = (rand_alg(Hq, rng) for _ in range(3))
        hq_assoc &= Hq.mul(Hq.mul(x, y), z) == Hq.mul(x, Hq.mul(y, z))
    CHECK("A0.quaternions_associative", hq_assoc)
    rm_ok = True
    for _ in range(4):
        x, y = rand_alg(O, rng), rand_alg(O, rng)
        rm_ok &= O.re_mul(x, y) == O.mul(x, y)[0]
    CHECK("A0.re_mul_matches_full_product", rm_ok)

    J = Herm(O, 3)
    # ---- 5.1 J3(O) is a Jordan algebra with associative trace form ---------
    jor, herm, tf, uadj, ch = True, True, True, True, True
    for _ in range(3):
        X, Y, Z = rand_herm(J, rng), rand_herm(J, rng), rand_herm(J, rng)
        X2 = J.jordan(X, X)
        jor &= J.equal(J.jordan(J.jordan(X, Y), X2), J.jordan(X, J.jordan(Y, X2)))
        herm &= J.is_hermitian(J.jordan(X, Y))
        tf &= J.inner(J.jordan(X, Y), Z) == J.inner(X, J.jordan(Y, Z))
        uadj &= J.inner(J.U(X, Y), Z) == J.inner(Y, J.U(X, Z))
        T, S, N, X2_, X3 = J.charpoly(X)
        CH = J.add(J.sub(X3, J.scale(T, X2_)), J.sub(J.scale(S, X), J.scale(N, J.ident())))
        ch &= J.is_zero(CH)
    CHECK("A1.J3O_jordan_identity", jor)
    CHECK("A1.J3O_product_hermitian", herm)
    CHECK("A1.J3O_trace_form_associative", tf)
    CHECK("A1.J3O_U_selfadjoint", uadj)
    CHECK("A1.J3O_cayley_hamilton_cubic", ch)
    # the octonionic matrix product itself is NOT associative (sanity that O is really used)
    X, Y, Z = rand_herm(J, rng), rand_herm(J, rng), rand_herm(J, rng)
    CHECK("A1.J3O_matrix_product_nonassociative",
          not J.equal(J.matmul(J.matmul(X, Y), Z), J.matmul(X, J.matmul(Y, Z))))

    # ---- (a) G8 vanishes on special Jordan algebras --------------------------
    for name, Alg_, n, trials in (("H3(R)", R, 3, 3), ("H3(C)", Cx, 3, 3), ("H3(H)", Hq, 3, 3),
                                  ("H4(R)", R, 4, 1), ("H4(H)", Hq, 4, 1), ("H2(O)=JSpin9", O, 2, 3)):
        Hs = Herm(Alg_, n)
        ok = True
        for _ in range(trials):
            X, Y, Z = rand_herm(Hs, rng), rand_herm(Hs, rng), rand_herm(Hs, rng)
            ok &= Hs.is_zero(Hs.G8(X, Y, Z))
        CHECK("a.G8_vanishes_on_" + name, ok, "%d random rational triples" % trials)
    # sanity: H8 alone is NOT an identity on special algebras (so (a) is non-vacuous)
    Hs = Herm(Hq, 3)
    X, Y, Z = rand_herm(Hs, rng), rand_herm(Hs, rng), rand_herm(Hs, rng)
    CHECK("a.H8_alone_nonzero_on_H3(H)", not Hs.is_zero(Hs.H8(X, Y, Z)))

    # ---- (b) G8 nonzero on J3(O) ---------------------------------------------
    nz = 0
    for _ in range(3):
        X, Y, Z = rand_herm(J, rng), rand_herm(J, rng), rand_herm(J, rng)
        nz += not J.is_zero(J.G8(X, Y, Z))
    CHECK("b.G8_nonzero_on_random_J3O", nz == 3, "%d/3 random triples give G8 != 0" % nz)

    # Paper-VI family (eq:glennie_poly coordinates; F12 = entry (1,2) 'c', F23 = 'a', F31 = 'b')
    def F12(u):
        return {(0, 1): u}

    def F23(u):
        return {(1, 2): u}

    def F31(u):  # entry (3,1) = b  <=> entry (1,3) = conj(b)
        return {(0, 2): O.conj(u)}

    def elem(parts, Alg_=O, Herm_=J):
        off = {}
        for p in parts:
            for k, v in p.items():
                off[k] = Alg_.add(off[k], v) if k in off else v
        return Herm_.build([0, 0, 0], off)

    def fam(a1, a2, b1, b2, c1, c2, c3, Alg_=O, Herm_=J, c1dir=None):
        one = Alg_.one()
        d4 = c1dir if c1dir is not None else Alg_.e(4)
        A_ = elem([F12(Alg_.scale(a1, Alg_.e(1))), F23(Alg_.scale(a2, one))], Alg_, Herm_)
        B_ = elem([F12(Alg_.scale(b1, Alg_.e(2))), F31(Alg_.scale(b2, one))], Alg_, Herm_)
        C_ = elem([F23(Alg_.scale(c1, d4)), F31(Alg_.scale(c2, Alg_.e(2))), F12(Alg_.scale(c3, one))], Alg_, Herm_)
        return A_, B_, C_

    def poly_rhs(a1, a2, b1, b2, c1, c2, c3):
        return 2 * a1 * a1 * a2 * b1 * b2 * c1 * c1 * (b2 * c2 + b1 * c3)

    rat = (F(3, 5), F(4, 5), F(3, 5), F(4, 5), F(2, 3), F(2, 3), F(1, 3))
    A_, B_, C_ = fam(*rat)
    G = J.G8(A_, B_, C_)
    CHECK("b.G8_nonzero_on_paper_rational_witness", not J.is_zero(G))
    g_entries = {"diag": [str(G[i][i][0]) for i in range(3)],
                 "G12": [str(c) for c in G[0][1]], "G23": [str(c) for c in G[1][2]],
                 "G31": [str(c) for c in G[2][0]]}

    # ---- (c) Paper VI quantitative claims ------------------------------------
    # c1: (1/3)<G8(A,B,C),C> == Qop(A,B,C)  on random GENERAL elements
    ok = True
    for _ in range(3):
        X, Y, Z = rand_herm(J, rng), rand_herm(J, rng), rand_herm(J, rng)
        ok &= J.inner(J.G8(X, Y, Z), Z) * F(1, 3) == J.Qop(X, Y, Z)
    CHECK("c1.witness_def_trace_identity_random_J3O", ok)
    # c2: associative null of Qop on special algebras of several sizes
    ok = True
    for Alg_, n in ((R, 3), (Cx, 3), (Hq, 3), (R, 5), (Hq, 4)):
        Hs = Herm(Alg_, n)
        X, Y, Z = rand_herm(Hs, rng), rand_herm(Hs, rng), rand_herm(Hs, rng)
        ok &= Hs.Qop(X, Y, Z) == 0
    CHECK("c2.Qop_associative_null_Hn(R,C,H)", ok)
    # c2b: mismatched-B' (naive unweighted preparation) breaks the null -> genuine caveat
    Hs = Herm(R, 4)
    X, Y, Z = rand_herm(Hs, rng), rand_herm(Hs, rng), rand_herm(Hs, rng)
    Yp = rand_herm(Hs, rng)
    w = Hs.U(Z, Hs.jordan(X, Yp))
    mism = Hs.inner(Z, Hs.sub(Hs.U(Y, Hs.U(X, w)), Hs.U(X, Hs.U(Y, w))))
    CHECK("c2b.null_requires_same_B_in_both_slots", mism != 0, "mismatch value %s" % mism)

    # c3: spectra of family members on a rational unit-sphere point are {1,0,-1}
    spec_ok = True
    for M in (A_, B_, C_):
        T, S, N, _, _ = J.charpoly(M)
        spec_ok &= (T == 0 and S == -1 and N == 0)
    CHECK("c3.family_spin1_spectrum_at_rational_witness", spec_ok)
    # c3': exact PROOF of eq:glennie_poly as a polynomial identity on all of R^7:
    # both sides are multi-homogeneous of degree (3,3,3) in (a),(b),(c);
    # unisolvent sets: 4 projective points in P^1 for a and for b, the 10-point principal
    # lattice {i+j+k=3} for c.  Agreement on the 4*4*10 tensor grid => identity.
    P1 = [(F(1), F(0)), (F(0), F(1)), (F(1), F(1)), (F(1), F(2))]
    P2 = [(F(i), F(j), F(3 - i - j)) for i in range(4) for j in range(4 - i)]
    ok, cnt = True, 0
    for (a1, a2) in P1:
        for (b1, b2) in P1:
            for (c1, c2, c3) in P2:
                Am, Bm, Cm = fam(a1, a2, b1, b2, c1, c2, c3)
                ok &= J.Qop(Am, Bm, Cm) == poly_rhs(a1, a2, b1, b2, c1, c2, c3)
                cnt += 1
    CHECK("c3.eq_glennie_poly_exact_identity_160pt_interpolation", ok and cnt == 160, "%d grid points" % cnt)
    # c4: the rational witness value
    q0 = J.Qop(A_, B_, C_)
    CHECK("c4.rational_witness_equals_1408_over_15625", q0 == F(1408, 15625), "Q = %s" % q0)
    CHECK("c4.A_B_antisymmetry_at_witness", J.Qop(B_, A_, C_) == -q0)
    # c5: 4/27 is the exact maximum of |poly| on the product of unit spheres (certificate)
    nv = 7
    a1, a2, b1, b2, c1, c2, c3 = (Poly.var(i, nv) for i in range(nv))
    t = Poly.var(0, 1)
    lemma_t = (Poly.const(F(4, 27), 1) - t * (1 - t) * (1 - t)) - (t - F(1, 3)) * (t - F(1, 3)) * (Poly.const(F(4, 3), 1) - t)
    CHECK("c5.lemma_t(1-t)^2<=4/27_via_SOS_factor", lemma_t.is_zero(),
          "4/27 - t(1-t)^2 = (t-1/3)^2 (4/3-t) >= 0 on [0,1]")
    lag = (b1 * b1 + b2 * b2) * (c2 * c2 + c3 * c3) - (b2 * c2 + b1 * c3) * (b2 * c2 + b1 * c3) - (b2 * c3 - b1 * c2) * (b2 * c3 - b1 * c2)
    CHECK("c5.lagrange_identity_cauchy_schwarz", lag.is_zero())
    amgm = (b1 * b1 + b2 * b2) - 2 * b1 * b2 - (b1 - b2) * (b1 - b2)
    CHECK("c5.amgm_2|b1b2|<=1", amgm.is_zero())
    # chain (all factors >= 0 on the spheres):
    #  Q^2 = 4*(a1^4 a2^2)*(b1^2 b2^2)*(b2c2+b1c3)^2*c1^4
    #     <= 4*(4/27)*(1/4)*(c2^2+c3^2)*c1^4 = (4/27)*(1-c1^2)*c1^4 <= (4/27)^2
    Qp = poly_rhs(a1, a2, b1, b2, c1, c2, c3)
    fact = 4 * (a1 * a1 * a1 * a1 * a2 * a2) * (b1 * b1 * b2 * b2) * ((b2 * c2 + b1 * c3) * (b2 * c2 + b1 * c3)) * (c1 * c1 * c1 * c1)
    CHECK("c5.Q^2_factorisation", (Qp * Qp - fact).is_zero())
    # attainment, evaluated DIRECTLY in J3(O) over the exact field Q(sqrt2,sqrt3)
    r2, r3, r6 = QSqrt(0, 1), QSqrt(0, 0, 1), QSqrt(0, 0, 0, 1)
    a1s, a2s = r6 * F(1, 3), r3 * F(1, 3)          # sqrt(2/3), 1/sqrt3
    b1s = b2s = r2 * F(1, 2)                       # 1/sqrt2
    c1s, c2s = r6 * F(1, 3), r6 * F(1, 6)          # sqrt(2/3), 1/sqrt6
    c3s = c2s
    unit = (a1s * a1s + a2s * a2s == 1) and (b1s * b1s + b2s * b2s == 1) and (c1s * c1s + c2s * c2s + c3s * c3s == 1)
    CHECK("c5.max_point_on_unit_spheres", unit)
    OQ = Alg(8)
    OQ_one = tuple(QSqrt(1) if i == 0 else QSqrt(0) for i in range(8))
    OQ.one = lambda: OQ_one
    OQ.zero = lambda: tuple(QSqrt(0) for _ in range(8))
    OQ.e = lambda k, coef=1: tuple(QSqrt.lift(coef) if i == k else QSqrt(0) for i in range(8))
    JQ = Herm(OQ, 3)
    Am, Bm, Cm = fam(a1s, a2s, b1s, b2s, c1s, c2s, c3s, OQ, JQ)
    qmax = JQ.Qop(Am, Bm, Cm)
    CHECK("c5.family_max_4/27_attained_exactly_in_J3O_over_Q(r2,r3)", qmax == QSqrt(F(4, 27)), "Q = %r" % (qmax,))
    spec_ok = True
    for M in (Am, Bm, Cm):
        T, S, N, _, _ = JQ.charpoly(M)
        spec_ok &= (T == QSqrt(0) and S == QSqrt(-1) and N == QSqrt(0))
    CHECK("c5.max_point_observables_spin1", spec_ok)
    # c6: mixing law Q(A,B,C(phi)) = q0 sin^2 phi on 7 distinct rational circle points
    # (Q is a polynomial of degree <=3 in (cos,sin); difference is a trig poly of degree <=3
    #  with >6 zeros => identically zero on the circle)
    ok, anti, even, cnt = True, True, True, 0
    for tt in (F(0), F(1, 2), F(1, 3), F(2), F(-1, 2), F(3), F(-3, 4)):
        cs, sn = (1 - tt * tt) / (1 + tt * tt), 2 * tt / (1 + tt * tt)
        d = O.add(O.scale(cs, O.e(3)), O.scale(sn, O.e(4)))
        Am, Bm, Cm = fam(*rat, c1dir=d)
        q = J.Qop(Am, Bm, Cm)
        ok &= q == F(1408, 15625) * sn * sn
        anti &= J.Qop(Bm, Am, Cm) == -q
        dm = O.add(O.scale(cs, O.e(3)), O.scale(-sn, O.e(4)))
        Am2, Bm2, Cm2 = fam(*rat, c1dir=dm)
        even &= J.Qop(Am2, Bm2, Cm2) == q
        cnt += 1
    CHECK("c6.mixing_law_q0_sin2phi_7pt_exact", ok and cnt == 7)
    CHECK("c6.mixing_law_AB_antisymmetry", anti)
    CHECK("c6.mixing_law_even_in_phi", even)
    # c6': associative control phi=0 (C inside H0-matrices) gives exactly 0
    Am, Bm, Cm = fam(*rat, c1dir=O.e(3))
    CHECK("c6.associative_control_phi0_zero", J.Qop(Am, Bm, Cm) == 0)
    # c7: Lueders-Peirce dictionary for a spin-1 X
    X = A_
    Xsq = J.jordan(X, X)
    Pp = J.scale(F(1, 2), J.add(Xsq, X))
    Pm = J.scale(F(1, 2), J.sub(Xsq, X))
    I3 = J.ident()
    idem = J.equal(J.jordan(Pp, Pp), Pp) and J.equal(J.jordan(Pm, Pm), Pm) and J.is_zero(J.jordan(Pp, Pm))
    CHECK("c7.spin1_spectral_projectors_idempotent_orthogonal", idem)
    ok1, ok2 = True, True
    for _ in range(2):
        Y = rand_herm(J, rng)
        lhs = J.U(X, Y)
        rhs = J.sub(J.add(J.scale(2, J.U(Pp, Y)), J.scale(2, J.U(Pm, Y))), J.U(J.add(Pp, Pm), Y))
        ok1 &= J.equal(lhs, rhs)
        lx = J.jordan(X, Y)
        rx = J.scale(F(1, 2), J.add(J.sub(J.U(Pp, Y), J.U(J.sub(I3, Pp), Y)), J.sub(J.U(J.sub(I3, Pm), Y), J.U(Pm, Y))))
        ok2 &= J.equal(lx, rx)
    CHECK("c7.U_X_dictionary", ok1)
    CHECK("c7.L_X_dictionary", ok2)
    # c8: Peirce rank-1 renewal U_P(Y) = <P,Y> P for diagonal and an octonionic rank-1 idempotent
    E1 = J.build([1, 0, 0], {})
    # octonionic rank-1 idempotent P = v v^dagger / |v|^2 with v = (2, e1+e4, e2) (|v|^2=7):
    v = [O.scale(2, O.one()), O.add(O.e(1), O.e(4)), O.e(2)]
    nv2 = sum((O.norm2(x) for x in v), F(0))
    P = [[O.scale(F(1) / nv2, O.mul(v[i], O.conj(v[j]))) for j in range(3)] for i in range(3)]
    okP = J.is_hermitian(P) and J.equal(J.jordan(P, P), P) and J.tr(P) == 1
    CHECK("c8.octonionic_rank1_idempotent_valid", okP)
    ok = True
    for Pr in (E1, P):
        for _ in range(2):
            Y = rand_herm(J, rng)
            ok &= J.equal(J.U(Pr, Y), J.scale(J.inner(Pr, Y), Pr))
    CHECK("c8.peirce_rank1_renewal", ok)
    # c9: corollary structure (shift invariance, S3 antisymmetry, rank-1 & 2-generated vanishing)
    X, Y, Z = rand_herm(J, rng), rand_herm(J, rng), rand_herm(J, rng)
    base = J.Qop(X, Y, Z)
    CHECK("c9.random_general_Qop_nonzero", base != 0, "Q = %s" % base)
    sh = J.Qop(J.add(X, J.scale(F(5, 3), I3)), Y, Z) == base and \
        J.Qop(X, J.add(Y, J.scale(F(-2), I3)), Z) == base and \
        J.Qop(X, Y, J.add(Z, J.scale(F(7, 2), I3))) == base
    CHECK("c9.shift_invariance_each_slot", sh)
    args = (X, Y, Z)
    s3 = True
    for perm in permutations(range(3)):
        inv = sum(1 for i in range(3) for j in range(i + 1, 3) if perm[i] > perm[j])
        s3 &= J.Qop(*(args[p] for p in perm)) == (base if inv % 2 == 0 else -base)
    CHECK("c9.total_S3_antisymmetry", s3)
    CHECK("c9.vanishes_if_C_rank1_projector", J.Qop(X, Y, P) == 0 and J.Qop(P, Y, Z) == 0 and J.Qop(X, P, Z) == 0)
    two_gen = J.Qop(X, Y, J.add(J.jordan(X, Y), J.jordan(X, X))) == 0 and J.Qop(X, Y, J.U(X, Y)) == 0 \
        and J.Qop(X, Y, X) == 0
    CHECK("c9.vanishes_on_2generated_C_in_Alg(A,B)_shirshov_cohn", two_gen)
    # c9': homogeneity degree 3 in each slot
    hom = J.Qop(J.scale(2, X), Y, Z) == 8 * base and J.Qop(X, Y, J.scale(-3, Z)) == -27 * base
    CHECK("c9.homogeneous_degree3_each_slot", hom)

    # ---- (c11) the 864-term / 64-setting sequential Lueders protocol ----------
    pr = protocol(J, A_, B_, C_)
    CHECK("c11.fast_path_shortcuts_proved", pr["shortcut_proofs"],
          "Peirce renewal on the 27-element basis for all 9 spectral projectors; U_(I-P) identity; fast==generic")
    CHECK("c11.term_count_864_settings_64", pr["n_tracked"] == 864 and pr["n_settings"] == 64,
          "%d tracked terms, %d settings" % (pr["n_tracked"], pr["n_settings"]))
    CHECK("c11.reconstruction_sum_w_p_equals_Qop", pr["sum_wp"] == F(1408, 15625), "sum w_i p_i = %s" % pr["sum_wp"])
    CHECK("c11.every_setting_normalised_sum_p_eq_1", pr["all_normalised"])
    CHECK("c11.all_probabilities_nonnegative", pr["min_p_all"] >= 0)
    CHECK("c11.weight_l1_2000_l2_5832", pr["sum_abs_w"] == 2000 and pr["sum_w2"] == 5832,
          "sum|w|=%s sum w^2=%s" % (pr["sum_abs_w"], pr["sum_w2"]))
    CHECK("c11.per_setting_weight_sum_zero", pr["setting_wsum_zero"])
    mn, mx = pr["min_p"], pr["max_p"]
    # the paper's range is an outward-rounded 6-decimal enclosure: check containment + tightness
    CHECK("c11.prob_range_enclosed_by_[0.003361,0.077828]_and_tight",
          F(3361, 10 ** 6) <= mn < F(3362, 10 ** 6) and F(77827, 10 ** 6) < mx <= F(77828, 10 ** 6),
          "exact min %s (~%s), max %s (~%s)" % (mn, dec(mn, 9), mx, dec(mx, 9)))
    V64 = pr["V64"]
    CHECK("c11.V64_exact_rational_claim", V64 == F(75992271569998, 1483154296875), "V64 = %s" % V64)
    M64 = ceil_frac(25 * V64 / (F(1408, 15625) ** 2))
    CHECK("c11.M64_uniform_shots_157746", M64 == 157746, "M64 = %d" % M64)
    Vind = pr["V_indep"]
    CHECK("c11.V_indep_rounds_to_50.4725", F(5047245, 10 ** 5) <= Vind < F(5047255, 10 ** 5), "V_indep = %s" % dec(Vind, 7))
    lo, hi = sqrt_sum_bracket(pr["v_s"])
    q0sq = F(1408, 15625) ** 2
    nlo, nhi = ceil_frac(25 * lo * lo / q0sq), ceil_frac(25 * hi * hi / q0sq)
    CHECK("c11.neyman_total_7585912_certified_bracket", nlo == nhi == 7585912, "bracket ceil = [%d, %d]" % (nlo, nhi))
    # at the irrational family maximum, over Q(sqrt2, sqrt3)
    Am, Bm, Cm = fam(a1s, a2s, b1s, b2s, c1s, c2s, c3s, OQ, JQ)
    prq = protocol(JQ, Am, Bm, Cm)
    CHECK("c11.max_point_fast_path_shortcuts_proved", prq["shortcut_proofs"])
    CHECK("c11.max_point_reconstruction_4/27", prq["sum_wp"] == QSqrt(F(4, 27)))
    CHECK("c11.max_point_normalised", prq["all_normalised"])
    vs_rat = all(v.c[1:] == (0, 0, 0) for v in prq["v_s"])
    CHECK("c11.max_point_every_v_s_rational", vs_rat)
    if vs_rat:
        Vmax = sum((v.c[0] for v in prq["v_s"]), F(0))
        CHECK("c11.V64max_exact_36466/729", Vmax == F(36466, 729), "V64max = %s" % Vmax)
        Mmax = ceil_frac(25 * Vmax / (F(4, 27) ** 2))
        CHECK("c11.M64max_56979", Mmax == 56979, "M64max = %d" % Mmax)

    n_pass = sum(r["pass"] for r in RESULTS)
    report = {"n_checks": len(RESULTS), "n_pass": n_pass, "all_pass": n_pass == len(RESULTS),
              "G8_at_paper_rational_witness": g_entries, "checks": RESULTS}
    for r in RESULTS:
        print(("PASS " if r["pass"] else "FAIL ") + r["check"] + ("  -- " + r["detail"] if r["detail"] else ""))
    print("SUMMARY %d/%d checks passed" % (n_pass, len(RESULTS)))
    if out_json:
        with open(out_json, "w", encoding="utf-8") as fh:
            json.dump(report, fh, indent=1)
    return 0 if n_pass == len(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
