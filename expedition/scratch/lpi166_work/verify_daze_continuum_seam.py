#!/usr/bin/env python3
"""LPI-166 exact probes at the continuum x DAZE seam.

Part A (exact, Fraction / Gaussian rationals, zero floats):
  A1  Julia cell, Cayley dilation law, Poisson form of -Im B
  A2  Schur inlet M = diag(B) - Q: extension identity, dissipative inheritance,
      determinant factorisation, Green-trace identity, master quotient
  A3  failure of the variational (energy-split) half for non-Hermitian M
  A4  unit-circle case: M Hermitian, Haynsworth inertia additivity, saturation kernel,
      one-port master = bordered Gram (continuum bordered_bessel / saturation_kernel)
  A5  inertia: Krein form is congruence-invariant, the J-defect is definite;
      contrast with the continuum PT 2x2 metric transition
  A6  Henriksson local factor = closed one-cell Julia return; integrality = degenerate cell
  A7  star four-point obstruction for arbitrary positive arms (generalised tripod)
  A8  Clock embedding t_p = 1 - p^(-k): valid clock iff k >= 1; tap identity; star != chain
Part B (floating point, numpy, labelled NUMERIC): real primes
  B1  B_p(s) = -i kappa_p coth((s-1/2) log p / 2); reflection symmetry M(1-conj s) = M(s)^*
  B2  W unitary, identity (8.3), spectrum of M(s) strictly in lower half plane off the line
  B3  Weyl count of finite-cut line states vs T*theta(X)/(2 pi) vs zeta zero count
Exit code 0 and final line PASS iff every check holds.
"""
import sys
from fractions import Fraction as Fr
from itertools import product

FAILS = []
COUNTS = {}


def check(name, cond):
    COUNTS[name] = COUNTS.get(name, 0) + 1
    if not cond:
        FAILS.append(name)


class C:
    """Gaussian rational a + b i."""
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re = Fr(re)
        self.im = Fr(im)

    @staticmethod
    def of(x):
        return x if isinstance(x, C) else C(x, 0)

    def __add__(self, o):
        o = C.of(o)
        return C(self.re + o.re, self.im + o.im)

    __radd__ = __add__

    def __neg__(self):
        return C(-self.re, -self.im)

    def __sub__(self, o):
        return self + (-C.of(o))

    def __rsub__(self, o):
        return C.of(o) - self

    def __mul__(self, o):
        o = C.of(o)
        return C(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __rmul__ = __mul__

    def conj(self):
        return C(self.re, -self.im)

    def nsq(self):
        return self.re * self.re + self.im * self.im

    def inv(self):
        n = self.nsq()
        if n == 0:
            raise ZeroDivisionError
        return C(self.re / n, -self.im / n)

    def __truediv__(self, o):
        return self * C.of(o).inv()

    def __rtruediv__(self, o):
        return C.of(o) * self.inv()

    def __eq__(self, o):
        o = C.of(o)
        return self.re == o.re and self.im == o.im

    def __hash__(self):
        return hash((self.re, self.im))

    def __pow__(self, n):
        r = C(1)
        for _ in range(n):
            r = r * self
        return r

    def __repr__(self):
        return f"({self.re}+{self.im}i)"


I = C(0, 1)


def mat(n, m, f):
    return [[C.of(f(i, j)) for j in range(m)] for i in range(n)]


def mmul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), C(0)) for j in range(len(B[0]))]
            for i in range(len(A))]


def madd(A, B, s=1):
    return [[A[i][j] + s * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def adj(A):
    return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A[0]))]


def eye(n):
    return mat(n, n, lambda i, j: 1 if i == j else 0)


def det(A):
    A = [row[:] for row in A]
    n = len(A)
    d = C(1)
    for c in range(n):
        p = next((r for r in range(c, n) if not A[r][c] == 0), None)
        if p is None:
            return C(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d = d * A[c][c]
        iv = A[c][c].inv()
        for r in range(c + 1, n):
            f = A[r][c] * iv
            if not f == 0:
                for k in range(c, n):
                    A[r][k] = A[r][k] - f * A[c][k]
    return d


def inv(A):
    n = len(A)
    M = [A[i][:] + eye(n)[i] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if not M[r][c] == 0)
        M[c], M[p] = M[p], M[c]
        iv = M[c][c].inv()
        M[c] = [x * iv for x in M[c]]
        for r in range(n):
            if r != c and not M[r][c] == 0:
                f = M[r][c]
                M[r] = [M[r][k] - f * M[c][k] for k in range(2 * n)]
    return [row[n:] for row in M]


def sub(A, rows, cols):
    return [[A[i][j] for j in cols] for i in rows]


def quad(x, A, y):
    """x^* A y for column lists x, y."""
    n = len(A)
    return sum((x[i].conj() * A[i][j] * y[j] for i in range(n) for j in range(len(y))), C(0))


def charpoly_real(A):
    """Faddeev-LeVerrier; returns real coefficients c_0..c_n of det(tI - A) (Hermitian A)."""
    n = len(A)
    Mk = eye(n)
    cs = [C(1)]
    for k in range(1, n + 1):
        AM = mmul(A, Mk)
        tr = sum((AM[i][i] for i in range(n)), C(0))
        ck = -tr / k
        cs.append(ck)
        Mk = madd(AM, [[ck * e for e in row] for row in eye(n)])
    assert all(c.im == 0 for c in cs)
    return [c.re for c in cs]  # leading first


def inertia(A):
    """(n+, n-, n0) of a Hermitian matrix over Q(i), exactly, by Descartes on real-rooted charpoly."""
    n = len(A)
    cs = charpoly_real(A)  # t^n + c1 t^(n-1) + ... + cn
    n0 = 0
    while n0 < n and cs[n - n0] == 0:
        n0 += 1
    red = cs[: n - n0 + 1]

    def changes(seq):
        s = [x for x in seq if x != 0]
        return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0))

    npos = changes(red)
    return (npos, n - n0 - npos, n0)


def lcg(seed):
    s = seed
    while True:
        s = (s * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        yield (s >> 33)


def small(g, lo=-4, hi=4, den=(1, 2, 3)):
    return Fr(lo + next(g) % (hi - lo + 1), den[next(g) % len(den)])


def theta(r, z):
    return (z - r) / (1 - r * z)


def cayleyB(th):
    return -I * (1 + th) / (1 - th)


# ---------------------------------------------------------------- A1
def part_A1():
    rs = [Fr(1, 2), Fr(3, 5), Fr(-2, 7), Fr(1, 3), Fr(5, 13), Fr(-4, 5)]
    zs = [C(Fr(a, 4), Fr(b, 4)) for a, b in product(range(-6, 7), repeat=2)]
    for r in rs:
        kappa = (1 - r) / (1 + r)
        for z in zs:
            if (1 - r * z) == 0:
                continue
            th = theta(r, z)
            lhs = 1 - th.nsq()
            rhs = (1 - r * r) * (1 - z.nsq()) / (1 - r * z).nsq()
            check("A1.julia_defect", lhs == rhs)
            if (1 - th) == 0 or (1 - z) == 0:
                continue
            B = cayleyB(th)
            check("A1.cayley_dilation", B == kappa * cayleyB(z))
            check("A1.minus_im_B_defect", -B.im == (1 - th.nsq()) / (1 - th).nsq())
            check("A1.minus_im_B_poisson", -B.im == kappa * (1 - z.nsq()) / (1 - z).nsq())
            n = z.nsq()
            check("A1.sign", (-B.im > 0) == (n < 1) and (-B.im == 0) == (n == 1))
            if not z == 0:
                zr = z.conj().inv()  # reflection s -> 1 - conj(s)
                if not (1 - r * zr) == 0 and not (1 - theta(r, zr)) == 0:
                    check("A1.reflection_theta", theta(r, zr) == th.conj().inv() if not th == 0 else True)
                    check("A1.reflection_B", cayleyB(theta(r, zr)) == B.conj())


# ---------------------------------------------------------------- A2 / A3
def rand_cell(g, inside=True):
    r = [Fr(1, 2), Fr(1, 3), Fr(3, 5), Fr(2, 7), Fr(5, 13)][next(g) % 5]
    while True:
        z = C(small(g, -3, 3, (4, 5)), small(g, -3, 3, (4, 5)))
        n = z.nsq()
        if z == 0 or (1 - z) == 0 or (1 - r * z) == 0:
            continue
        if inside and n < 1:
            break
        if (not inside) and n > 1:
            z2 = theta(r, z)
            if not (1 - z2) == 0:
                break
    return r, z


def rand_herm(g, n, psd=False, m=None):
    if psd:
        m = m or n + 1
        J = mat(n, m, lambda i, j: C(small(g, -2, 2), small(g, -2, 2)))
        return mmul(J, adj(J))
    H = mat(n, n, lambda i, j: 0)
    for i in range(n):
        H[i][i] = C(small(g))
        for j in range(i + 1, n):
            H[i][j] = C(small(g), small(g))
            H[j][i] = H[i][j].conj()
    return H


def schur_inlet(M):
    n = len(M)
    rest = list(range(1, n))
    Mpp = sub(M, rest, rest)
    Mp0 = sub(M, rest, [0])
    M0p = sub(M, [0], rest)
    Mi = inv(Mpp)
    t = mmul(Mi, Mp0)
    f1 = M[0][0] - mmul(M0p, t)[0][0]
    xs = [C(1)] + [-t[i][0] for i in range(n - 1)]
    return f1, xs, Mpp


def part_A2_A3():
    g = lcg(166)
    split_fail = 0
    for trial in range(60):
        n = 2 + trial % 4
        inside = trial % 3 != 2
        cells = [rand_cell(g, inside) for _ in range(n)]
        Bs = [cayleyB(theta(r, z)) for r, z in cells]
        Q = rand_herm(g, n, psd=(trial % 2 == 0))
        M = madd(mat(n, n, lambda i, j: Bs[i] if i == j else 0), Q, -1)
        rest = list(range(1, n))
        if det(sub(M, rest, rest)) == 0:
            continue
        f1, xs, Mpp = schur_inlet(M)
        col = [[x] for x in xs]
        Mx = mmul(M, col)
        check("A2.extension_K_E_eq_J_S", Mx[0][0] == f1 and all(Mx[i][0] == 0 for i in rest))
        check("A2.inlet_one", xs[0] == 1)
        check("A2.E*_K_E_eq_S", quad(xs, M, xs) == f1)
        H = [-b.im for b in Bs]  # -Im M = diag(-Im B) exactly, since Q is Hermitian
        form = sum(H[i] * xs[i].nsq() for i in range(n))
        check("A2.minus_im_f1_eq_defect_form", -f1.im == form)
        nx = sum(x.nsq() for x in xs)
        if inside:
            check("A2.dissipative_inheritance", -f1.im >= min(H) * nx and min(H) > 0 and nx >= 1)
            check("A2.f1_nonzero_right", not f1 == 0)
            check("A2.M_injective_right", not det(M) == 0)
        else:
            check("A2.accretive_inheritance_left", f1.im >= min(-h for h in H) * nx and max(H) < 0)
            check("A2.f1_nonzero_left", not f1 == 0)
        check("A2.det_M_eq_f1_det_Mperp", det(M) == f1 * det(Mpp))
        Binv = mat(n, n, lambda i, j: Bs[i].inv() if i == j else 0)
        dphys = det(madd(eye(n), mmul(Binv, Q), -1))
        Bi_p = sub(Binv, rest, rest)
        dperp = det(madd(eye(n - 1), mmul(Bi_p, sub(Q, rest, rest)), -1))
        check("A2.eq_8_33_fredholm_factor", dphys == f1 / Bs[0] * dperp)
        check("A2.green_trace_S_eq_inv_Ginv00", (inv(M)[0][0]).inv() == f1)
        # left Schur vector: xt^* M = f1 e0^T  (bilinear, not sesquilinear-symmetric)
        Ms = adj(M)
        f1s, xt, _ = schur_inlet(Ms)
        check("A2.left_vector_conj", f1s == f1.conj())
        y = [C(small(g), small(g)) for _ in range(n)]
        check("A2.two_sided_pairing", quad(xt, M, y) == f1 * y[0])
        # A3: variational energy split (continuum energy_split) on a non-Hermitian M
        v = y[0]
        w = [y[1 + i] + mmul(inv(Mpp), sub(M, rest, [0]))[i][0] * v for i in range(n - 1)]
        split = f1 * v.nsq() + quad(w, Mpp, w)
        if not quad(y, M, y) == split:
            split_fail += 1
        # ... while its imaginary (Hermitian-part) shadow is exact:
        Hm = mat(n, n, lambda i, j: H[i] if i == j else 0)
        check("A3.im_part_is_plain_form", -quad(y, M, y).im == quad(y, Hm, y).re)
    check("A3.energy_split_fails_somewhere_nonhermitian", split_fail > 0)
    COUNTS["A3.energy_split_failures"] = split_fail

    # master (8.13) and the quotient property: eliminate Green interior, then tail primes
    g = lcg(8813)
    for trial in range(25):
        n, m = 2 + trial % 3, 2 + trial % 2
        cells = [rand_cell(g) for _ in range(n)]
        Bs = [cayleyB(theta(r, z)) for r, z in cells]
        while True:
            L = mat(m, m, lambda i, j: C(small(g)) if j <= i else 0)
            AG = mmul(L, adj(L))
            if not det(AG) == 0:
                break
        Gam = mat(n, m, lambda i, j: C(small(g, -2, 2)))
        Q = mmul(Gam, mmul(inv(AG), adj(Gam)))
        N = m + n
        master = mat(N, N, lambda i, j: 0)
        for i in range(m):
            for j in range(m):
                master[i][j] = AG[i][j]
        for i in range(n):
            for j in range(m):
                master[m + i][j] = Gam[i][j]
                master[j][m + i] = Gam[i][j].conj()
            master[m + i][m + i] = Bs[i]
        M = madd(mat(n, n, lambda i, j: Bs[i] if i == j else 0), Q, -1)
        bidx = list(range(m, N))
        iidx = list(range(m))
        Lam = madd(sub(master, bidx, bidx),
                   mmul(sub(master, bidx, iidx), mmul(inv(AG), sub(master, iidx, bidx))), -1)
        check("A2.master_schur_is_B_minus_Q", Lam == M)
        f1, xs, _ = schur_inlet(M)
        # one-shot elimination of everything except the inlet e0 = index m
        order = [m] + iidx + list(range(m + 1, N))
        P = sub(master, order, order)
        f1b, xsb, _ = schur_inlet(P)
        check("A2.quotient_property", f1b == f1)
        check("A2.det_master", det(master) == det(AG) * det(M))
        # kernel lift (text under 8.13): x in ker(B-Q) lifts to (-AG^{-1} Gam^* x, x) -- test as identity
        x = [[C(small(g), small(g))] for _ in range(n)]
        up = [[-e[0]] for e in mmul(inv(AG), mmul(adj(Gam), x))]
        res = mmul(master, up + x)
        Mx = mmul(M, x)
        check("A2.kernel_lift_identity",
              all(res[i][0] == 0 for i in range(m)) and all(res[m + i][0] == Mx[i][0] for i in range(n)))


# ---------------------------------------------------------------- A4
CIRCLE = [C(Fr(a * a - b * b, a * a + b * b), Fr(2 * a * b, a * a + b * b))
          for a, b in [(2, 1), (3, 2), (4, 1), (1, 2), (1, 3), (5, 2), (2, 3), (1, 4), (4, 3), (-3, 1)]]


def part_A4():
    g = lcg(4040)
    seen = set()
    for trial in range(50):
        n = 2 + trial % 4
        rs = [[Fr(1, 2), Fr(1, 3), Fr(3, 5), Fr(2, 7)][next(g) % 4] for _ in range(n)]
        zs = [CIRCLE[next(g) % len(CIRCLE)] for _ in range(n)]
        Bs = [cayleyB(theta(r, z)) for r, z in zip(rs, zs)]
        check("A4.B_real_on_circle", all(b.im == 0 for b in Bs))
        check("A4.theta_unimodular", all(theta(r, z).nsq() == 1 for r, z in zip(rs, zs)))
        Q = rand_herm(g, n, psd=True)
        M = madd(mat(n, n, lambda i, j: Bs[i] if i == j else 0), Q, -1)
        check("A4.M_hermitian", M == adj(M))
        rest = list(range(1, n))
        if det(sub(M, rest, rest)) == 0:
            continue
        f1, xs, Mpp = schur_inlet(M)
        check("A4.f1_real", f1.im == 0)
        sg = (1, 0, 0) if f1.re > 0 else ((0, 1, 0) if f1.re < 0 else (0, 0, 1))
        inM, inP = inertia(M), inertia(Mpp)
        check("A4.haynsworth", inM == tuple(a + b for a, b in zip(inP, sg)))
        seen.add(inM)
        # force saturation: shift Q_00 by f1 -> new f1 = 0, explicit kernel = normalised inlet state
        Q2 = [row[:] for row in Q]
        Q2[0][0] = Q2[0][0] + f1
        M2 = madd(mat(n, n, lambda i, j: Bs[i] if i == j else 0), Q2, -1)
        f2, xs2, _ = schur_inlet(M2)
        Mx = mmul(M2, [[x] for x in xs2])
        check("A4.saturation_f1_zero", f2 == 0)
        check("A4.saturation_kernel_inlet_one", all(e[0] == 0 for e in Mx) and xs2[0] == 1)
        check("A4.saturation_inertia_gains_zero", inertia(M2) == tuple(a + b for a, b in zip(inP, (0, 0, 1))))
        check("A4.det_zero_iff", det(M2) == 0)
    COUNTS["A4.distinct_inertias_seen"] = len(seen)

    # one-port master = continuum `border G v H`:  G = A_G (PD), v = Gamma^* e_p, H = B_p (real on the line)
    g = lcg(8888)
    for trial in range(40):
        m = 2 + trial % 3
        while True:
            L = mat(m, m, lambda i, j: C(small(g)) if j <= i else 0)
            G = mmul(L, adj(L))
            if not det(G) == 0:
                break
        v = [[C(small(g, -2, 2))] for _ in range(m)]
        r = [Fr(1, 2), Fr(1, 3), Fr(3, 5)][trial % 3]
        z = CIRCLE[trial % len(CIRCLE)]
        H = cayleyB(theta(r, z))
        e = mmul(adj(v), mmul(inv(G), v))[0][0]  # = Q_pp
        slack = H - e  # = (B - Q)_pp = M_pp
        border = [G[i][:] + [v[i][0]] for i in range(m)] + [[v[i][0].conj() for i in range(m)] + [H]]
        check("A4.border_det", det(border) == det(G) * slack)
        inb = inertia(border)
        psd = inb[1] == 0
        check("A4.border_psd_iff_slack", psd == (slack.re >= 0))
        # saturate: H := e
        border2 = [row[:] for row in border]
        border2[m][m] = e
        kv = [[x[0]] for x in mmul(inv(G), v)] + [[C(-1)]]
        check("A4.saturation_kernel_vector", all(x[0] == 0 for x in mmul(border2, kv)))


# ---------------------------------------------------------------- A5
def part_A5():
    J = [[C(1), C(0)], [C(0), C(-1)]]
    r, d = Fr(3, 5), Fr(4, 5)
    A = [[C(1 / d), C(-r / d)], [C(-r / d), C(1 / d)]]
    check("A5.gate_cell_J_unitary", mmul(adj(A), mmul(J, A)) == J)
    signs = set()
    for w in [C(Fr(1, 2), Fr(1, 3)), C(Fr(3, 5), Fr(4, 5)), C(Fr(3, 2), Fr(1, 2)), C(Fr(1, 4), 0),
              C(0, 1), C(2, 1), C(Fr(5, 13), Fr(12, 13))]:
        z = w * w  # z^(1/2) = w exactly
        P = [[w, C(0)], [C(0), w.inv()]]
        T = mmul(A, P)
        TJT = mmul(adj(T), mmul(J, T))
        az = w.nsq()  # |z| = |w|^2 rational
        check("A5.pascalTransfer_metric", TJT == [[C(az), C(0)], [C(0), C(-1 / az)]])
        check("A5.sylvester_inertia_invariant", inertia(TJT) == (1, 1, 0))
        defect = madd(J, TJT, -1)
        ind = inertia(defect)
        expect = (2, 0, 0) if az < 1 else ((0, 0, 2) if az == 1 else (0, 2, 0))
        check("A5.J_defect_definite_sign", ind == expect)
        check("A5.SU11_iff_unimodular", (TJT == J) == (az == 1))
        signs.add(ind)
    check("A5.three_regimes_seen", signs == {(2, 0, 0), (0, 0, 2), (0, 2, 0)})
    # n-cell current form I - Z^*Z: all eigenvalues cross together
    for zs, exp in [([C(Fr(1, 2)), C(Fr(1, 3), Fr(1, 3)), C(0, Fr(1, 5))], (3, 0, 0)),
                    ([C(Fr(3, 5), Fr(4, 5)), C(0, 1), C(-1)], (0, 0, 3)),
                    ([C(2), C(1, 1), C(0, 3)], (0, 3, 0))]:
        D = mat(3, 3, lambda i, j: 1 - zs[i].nsq() if i == j else 0)
        check("A5.current_form_inertia", inertia(D) == exp)
    # continuum PT metric G_PT(gamma,kappa) = [[kappa, -i gamma],[i gamma, kappa]]: ONE eigenvalue crosses
    for gam, kap, exp in [(1, 2, (2, 0, 0)), (2, 2, (1, 0, 1)), (3, 2, (1, 1, 0))]:
        G = [[C(kap), C(0, -gam)], [C(0, gam), C(kap)]]
        check("A5.PT_metric_inertia", inertia(G) == exp)
    # hence no shared inertia path: DAZE path never visits a mixed signature
    check("A5.no_mixed_signature_on_DAZE_path", (1, 1, 0) not in signs and (1, 0, 1) not in signs)
    # generator level: eta = sigma_z, H = lam * sigma_z is eta-pseudo-Hermitian iff lam real
    for lam in [C(2, 0), C(2, 1), C(0, -3), C(-5, 0)]:
        Hm = [[lam, C(0)], [C(0), -lam]]
        check("A5.pseudo_hermitian_iff_lambda_real", (mmul(J, Hm) == mmul(adj(Hm), J)) == (lam.im == 0))


# ---------------------------------------------------------------- A6
def part_A6():
    g = lcg(25)
    for trial in range(300):
        t = small(g, -6, 6, (1, 2, 3, 5))
        X = C(small(g, -3, 3, (1, 2, 3)), small(g, -3, 3, (1, 2, 3)))
        P = 1 - t * X - (X ** 24) * (X - t)
        check("A6.P_expand", P == 1 - t * X + t * X ** 24 - X ** 25)
        check("A6.modulus_identity", (1 - t * X).nsq() - (X - t).nsq() == (1 - t * t) * (1 - X.nsq()))
        if not (1 - t * X) == 0:
            th = theta(t, X)
            check("A6.closed_return_factorisation", P == (1 - t * X) * (1 - (X ** 24) * th))
    # integrality of the 2x2 cell C_t = [[-t, d],[d, t]], d^2 = 1 - t^2
    integral_cells = [t for t in range(-5, 6) if 1 - t * t >= 0 and int(1 - t * t) in (0, 1)]
    check("A6.integral_cell_iff_t_in_-1_0_1", integral_cells == [-1, 0, 1])
    for X in [C(Fr(1, 2), Fr(1, 3)), C(2, -1), C(0, 1)]:
        check("A6.t=0_transparent", 1 - X ** 25 == 1 - 0 * X - (X ** 24) * (X - 0))
        check("A6.t=1_total_reflection", 1 - X - (X ** 24) * (X - 1) == (1 - X) * (1 + X ** 24))
        check("A6.t=-1_total_reflection", 1 + X - (X ** 24) * (X + 1) == (1 + X) * (1 - X ** 24))
    # bordered Gram of the cell: [[1, t],[t, 1]] PSD iff |t| <= 1, slack = d^2, saturation kernel (t, -1)
    for t in [Fr(-3, 2), Fr(-1), Fr(-1, 2), Fr(0), Fr(1, 3), Fr(1), Fr(12, 11)]:
        bd = [[C(1), C(t)], [C(t), C(1)]]
        check("A6.cell_border_psd_iff", (inertia(bd)[1] == 0) == (abs(t) <= 1))
        check("A6.cell_border_det_is_d2", det(bd) == 1 - t * t)
        if abs(t) == 1:
            check("A6.cell_saturation_kernel", all(e[0] == 0 for e in mmul(bd, [[C(t)], [C(-1)]])))


# ---------------------------------------------------------------- A7
def part_A7():
    g = lcg(7)
    for trial in range(200):
        n = 1 + trial % 5
        ell = [Fr(1 + next(g) % 9, 1 + next(g) % 5) for _ in range(n)]
        K = mat(n, n, lambda i, j: ell[i] * ell[i] if i == j else -ell[i] * ell[j])
        # K_ij = (d(i,o)^2 + d(j,o)^2 - d(i,j)^2)/2 for the star path metric
        for i in range(n):
            for j in range(n):
                dij = 0 if i == j else ell[i] + ell[j]
                check("A7.kernel_formula", K[i][j] == (ell[i] ** 2 + ell[j] ** 2 - dij ** 2) / 2)
        v = [C(1 / e) for e in ell]
        check("A7.energy_n(2-n)", quad(v, K, v) == n * (2 - n))
        prod = Fr(1)
        for e in ell:
            prod *= e * e
        check("A7.det_closed_form", det(K) == Fr(2) ** (n - 1) * (2 - n) * prod)
        if n >= 3:
            check("A7.not_psd", inertia(K)[1] >= 1)
        else:
            check("A7.psd_small", inertia(K)[1] == 0)
        # resistance slots: K^res = diag(ell) > 0  (orthogonal sqrt-embedding)
        Kr = mat(n, n, lambda i, j: (ell[i] + ell[j] - (0 if i == j else ell[i] + ell[j])) / 2)
        check("A7.resistance_slots_diag", Kr == mat(n, n, lambda i, j: ell[i] if i == j else 0))
    # unit tripod reproduces continuum numbers (-3, -4) and Cayley-Menger -32 / 4/3
    K = mat(3, 3, lambda i, j: 1 if i == j else -1)
    check("A7.tripod_-3", quad([C(1)] * 3, K, [C(1)] * 3) == -3)
    check("A7.tripod_det_-4", det(K) == -4)

    def cm(d2):
        return det([[C(0)] + [C(1)] * 4] + [[C(1)] + [C(d2[a][b]) for b in range(4)] for a in range(4)])

    def star(r):
        return [[0 if i == j else r[i] + r[j] for j in range(4)] for i in range(4)]
    check("A7.CM_resistance_4/3", cm(star([0, 1, Fr(1, 2), Fr(1, 3)])) == Fr(4, 3))
    sp = star([0, 1, 1, 1])
    check("A7.CM_squared_path_-32", cm([[x * x for x in row] for row in sp]) == -32)


# ---------------------------------------------------------------- A8
def part_A8():
    primes = [2, 3, 5, 7, 11, 13]
    for k in [-2, -1, 0, 1, 2, 3]:  # 1 - 2 sigma = -k, i.e. sigma = (1+k)/2
        t = [1 - Fr(p) ** (-k) if k >= 0 else 1 - Fr(p) ** (-k) for p in primes]
        pos = all(x > 0 for x in t)
        mono = all(a < b for a, b in zip(t, t[1:]))
        check("A8.clock_valid_iff_sigma_gt_half", (pos and mono) == (k >= 1))
        if k >= 1:
            n = len(t)
            G = mat(n, n, lambda i, j: min(t[i], t[j]))
            step = [t[0]] + [t[i] - t[i - 1] for i in range(1, n)]
            Dl = mat(n, n, lambda i, j: 1 if i == j else (-1 if j == i - 1 else 0))
            K = mmul(adj(Dl), mmul(mat(n, n, lambda i, j: 1 / step[i] if i == j else 0), Dl))
            check("A8.clock_inverse", mmul(G, K) == eye(n))
            taps = [0, 2, 5]
            hid = [1, 3, 4]
            resp = madd(sub(K, taps, taps),
                        mmul(sub(K, taps, hid), mmul(inv(sub(K, hid, hid)), sub(K, hid, taps))), -1)
            check("A8.tap", resp == inv(sub(G, taps, taps)))
            # DAZE current form is diag(t) (star), not min(t_i,t_j) (chain):
            Dg = mat(n, n, lambda i, j: t[i] if i == j else 0)
            check("A8.star_ne_chain", not Dg == G)
            # same diagonal, different geometry: chain minus star is the off-diagonal overlap
            check("A8.same_diagonal", all(Dg[i][i] == G[i][i] for i in range(n)))
            # trace obstruction: sum of clock diagonal >= n * t_first
            check("A8.trace_lower_bound", sum(t) >= n * t[0] and t[0] > 0)


# ---------------------------------------------------------------- Part B (numeric)
def part_B():
    try:
        import numpy as np
    except Exception:  # pragma: no cover
        print("NUMERIC  numpy unavailable; part B skipped")
        return
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    ell = np.log(np.array(primes, float))
    r = np.array(primes, float) ** -0.5
    kap = (1 - r) / (1 + r)
    rng = np.random.default_rng(166)

    def Bdiag(s):
        z = np.exp((0.5 - s) * ell)
        th = (z - r) / (1 - r * z)
        return -1j * (1 + th) / (1 - th), z, th

    for s in [0.75 + 3.1j, 0.6 - 14.0j, 0.9 + 0.2j, 0.3 + 5.0j]:
        B, z, th = Bdiag(s)
        Bc = -1j * kap / np.tanh((s - 0.5) * ell / 2)
        check("B1.coth_closed_form", np.allclose(B, Bc, rtol=1e-11, atol=1e-11))
        d = s.real - 0.5
        pois = kap * np.sinh(d * ell) / (np.cosh(d * ell) - np.cos(s.imag * ell))
        check("B1.poisson_form", np.allclose(-B.imag, pois, rtol=1e-10))
        B2, _, _ = Bdiag(1 - np.conj(s))
        check("B1.reflection", np.allclose(B2, np.conj(B), rtol=1e-10))
    # residue of B_p at s = 1/2
    eps = 1e-7
    B, _, _ = Bdiag(0.5 + eps)
    check("B1.pole_residue_-2i_kappa/log_p", np.allclose(eps * B, -2j * kap / ell, rtol=1e-5))

    n = len(primes)
    Jm = rng.normal(size=(n, n + 3)) * (r / ell)[:, None] * 0.7
    Q = Jm @ Jm.T
    V = (Q - 1j * np.eye(n)) @ np.linalg.inv(Q + 1j * np.eye(n))
    R, D = np.diag(r), np.diag(np.sqrt(1 - r * r))
    Cm = np.eye(n) + V @ R
    W = R + D @ np.linalg.inv(Cm) @ V @ D
    check("B2.W_unitary", np.allclose(W.conj().T @ W, np.eye(n), atol=1e-12))
    for s in [0.75 + 3.1j, 0.6 - 14.0j, 0.55 + 40.0j]:
        B, z, th = Bdiag(s)
        Z, F, Th = np.diag(z), np.eye(n) - R @ np.diag(z), np.diag(th)
        lhs = (np.eye(n) - W @ Z) @ np.linalg.inv(F) @ D
        rhs = D @ np.linalg.inv(Cm) @ (np.eye(n) - V @ Th)
        check("B2.identity_8_3", np.allclose(lhs, rhs, atol=1e-11))
        M = np.diag(B) - Q
        ev = np.linalg.eigvals(M)
        check("B2.spectrum_lower_half_plane", ev.imag.max() < 0)
        check("B2.eq_8_14", np.allclose((np.eye(n) - V @ Th) @ (np.diag(B) - 1j * np.eye(n)),
                                        (np.eye(n) - V) @ M, atol=1e-10))
        f1 = 1 / np.linalg.inv(M)[0, 0]
        check("B2.f1_dissipative", f1.imag < 0)
        ev2 = np.linalg.eigvals(W @ Z)
        check("B2.closed_return_strict_contraction", abs(ev2).max() < 1)
    B, _, _ = Bdiag(0.3 + 2.0j)
    check("B2.left_spectrum_upper_half_plane", np.linalg.eigvals(np.diag(B) - Q).imag.min() > 0)

    # B3: Weyl count of line states of the finite sewn return U(t) = W Z(1/2 + i t)
    def count(Wm, T, steps):
        ts = np.linspace(0.0, T, steps + 1)
        tot = 0.0
        prev = None
        for t in ts:
            U = Wm @ np.diag(np.exp(-1j * t * ell))
            ph = np.angle(np.linalg.det(U))
            if prev is not None:
                dd = ph - prev
                dd = (dd + np.pi) % (2 * np.pi) - np.pi
                tot += dd
            prev = ph
        return -tot / (2 * np.pi)  # total clockwise winding of det = number of eigenphase crossings of 1 (+-n)

    T = 100.0
    thetaX = ell.sum()
    weyl = T * thetaX / (2 * np.pi)
    c1 = count(W, T, 400000)
    Hh = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    Wr, _ = np.linalg.qr(Hh)
    c2 = count(Wr, T, 400000)
    check("B3.weyl_exact_winding_DAZE_W", abs(c1 - weyl) < 1e-6)
    check("B3.weyl_exact_winding_random_W", abs(c2 - weyl) < 1e-6)
    # direct count of kernel events det(I - W Z(1/2+it)) = 0 on [0, T]: sign changes of the real
    # secular function g(t) = det(I - U) / sqrt(det(-U)) with a continuously unwound square root.
    ts = np.linspace(0.0, T, 400001)
    half = 0.0
    prevph = None
    gs = []
    for t in ts:
        U = W @ np.diag(np.exp(-1j * t * ell))
        ph = np.angle(np.linalg.det(-U))
        if prevph is not None:
            dd = (ph - prevph + np.pi) % (2 * np.pi) - np.pi
            half += dd / 2
        else:
            half = ph / 2
        prevph = ph
        gs.append((np.linalg.det(np.eye(n) - U) * np.exp(-1j * half)))
    gs = np.array(gs)
    check("B3.secular_function_real", np.abs(gs.imag).max() < 1e-6 * max(1.0, np.abs(gs.real).max()))
    sg = np.sign(gs.real)
    mins = int((sg[1:] * sg[:-1] < 0).sum())
    COUNTS["B3.line_states_found_T100_X29"] = mins
    COUNTS["B3.weyl_prediction_T100_X29"] = round(weyl, 3)
    COUNTS["B3.zeta_zero_count_N(100)"] = 29
    check("B3.line_states_match_weyl_within_n", abs(mins - weyl) <= n + 2)
    check("B3.line_states_far_exceed_zeta_count", mins > 5 * 29)


def main():
    part_A1()
    part_A2_A3()
    part_A4()
    part_A5()
    part_A6()
    part_A7()
    part_A8()
    exact_total = sum(v for k, v in COUNTS.items() if k[0] == "A" and isinstance(v, int)
                      and not k.endswith(("failures", "seen")))
    part_B()
    for k in sorted(COUNTS):
        print(f"{k:55s} {COUNTS[k]}")
    print(f"exact checks (part A): {exact_total}")
    if FAILS:
        print("FAIL", sorted(set(FAILS)))
        sys.exit(1)
    print("PASS")


if __name__ == "__main__":
    main()
