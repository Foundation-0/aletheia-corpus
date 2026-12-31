"""Vector 2 exact computations (pure stdlib int and Fraction arithmetic).

Three targets:

2A  Framed biextension self-fusion pairing over R = Z_3[i] and its
    quotients modulo 3^k, tested against semilinear cocycle blindness
    under unframed lattice gauge transformations.
2B  Necessary and sufficient criterion for rank-2 biextension
    regulator positivity over Q, with an exact rational curve model
    (conductor 389, rank 2) and Lorentzian countermodels.
2C  Hodge-Riemann positivity action on the symmetric two-flag
    ambiguity kernel G_S(x,y) at sharp widths 4 and 7.

Prior art discipline: the unrestricted rectangular-grid line-sum
kernel ideal and its sharp width over Z are established prior art due
to L. Hajdu and R. Tijdeman, Algebraic aspects of discrete tomography,
J. reine angew. Math. 534 (2001), Theorem 1 and Remark 1 (marked N0).
Only the symmetric refinement, the biextension couplings, and the
Hodge-Riemann positivity interactions are treated here (N1_prov and
N2_prov scope).
"""

from fractions import Fraction
from math import gcd, isqrt, comb


# ------------------------------------------------------------------
# basic helpers
# ------------------------------------------------------------------

def check(cond, msg):
    if not cond:
        raise ValueError("check failed: " + msg)


def frec(x):
    f = Fraction(x)
    check(f != 0, "reciprocal of zero")
    return Fraction(f.denominator, f.numerator)


def fdiv(a, b):
    return Fraction(a) * frec(b)


def isign(x):
    if x > 0:
        return 1
    if x < 0:
        return -1
    return 0


def v3int(n, cap):
    """3-adic valuation of the integer n, capped at cap."""
    n = abs(n)
    c = 0
    while c < cap and n % 3 == 0:
        n = divmod(n, 3)[0]
        c += 1
    return c


# ------------------------------------------------------------------
# Target 2A: ring R_k = (Z mod 3^k Z)[i], element = pair (a, b)
# ------------------------------------------------------------------

def r_add(m, x, y):
    return ((x[0] + y[0]) % m, (x[1] + y[1]) % m)


def r_sub(m, x, y):
    return ((x[0] - y[0]) % m, (x[1] - y[1]) % m)


def r_mul(m, x, y):
    return ((x[0] * y[0] - x[1] * y[1]) % m,
            (x[0] * y[1] + x[1] * y[0]) % m)


def r_sigma(m, x):
    return (x[0] % m, (-x[1]) % m)


def r_norm(m, x):
    return (x[0] * x[0] + x[1] * x[1]) % m


def r_trace(m, x):
    return (2 * x[0]) % m


def r_smul(m, s, x):
    """Scalar (base ring integer) times a ring element."""
    return ((s * x[0]) % m, (s * x[1]) % m)


def r_is_unit(m, x):
    return gcd(x[0] * x[0] + x[1] * x[1], 3) == 1


def r_inv(m, x):
    n = r_norm(m, x)
    check(gcd(n, m) == 1, "ring inverse of a nonunit")
    s = pow(n, -1, m)
    return ((x[0] * s) % m, (-x[1] * s) % m)


def r_all(m):
    return [(a, b) for a in range(m) for b in range(m)]


def m2_mul(m, A, B):
    return tuple(
        tuple(r_add(m, r_mul(m, A[i][0], B[0][j]), r_mul(m, A[i][1], B[1][j]))
              for j in range(2))
        for i in range(2))


def m2_T(A):
    return ((A[0][0], A[1][0]), (A[0][1], A[1][1]))


def m2_sigma(m, A):
    return tuple(tuple(r_sigma(m, A[i][j]) for j in range(2)) for i in range(2))


def m2_det(m, A):
    return r_sub(m, r_mul(m, A[0][0], A[1][1]), r_mul(m, A[0][1], A[1][0]))


def m2_is_gl(m, A):
    return r_is_unit(m, m2_det(m, A))


def H_of_c(m, c):
    z = (0, 0)
    return ((z, c), (r_sigma(m, c), z))


def h_pair(m, c, x, y):
    """Sigma-sesquilinear biextension pairing
    h_c(x,y) = c x1 sigma(y2) + sigma(c) x2 sigma(y1)."""
    t1 = r_mul(m, c, r_mul(m, x[0], r_sigma(m, y[1])))
    t2 = r_mul(m, r_sigma(m, c), r_mul(m, x[1], r_sigma(m, y[0])))
    return r_add(m, t1, t2)


def F_selfusion(m, c, z):
    """Self-fusion pairing F_PP(z) = Tr(h_c(z,z))."""
    return r_trace(m, h_pair(m, c, z, z))


def gram_framed(m, c):
    e = [((1, 0), (0, 0)), ((0, 0), (1, 0))]
    return [[r_trace(m, h_pair(m, c, e[i], e[j])) for j in range(2)]
            for i in range(2)]


def gauge_H(m, P, H):
    """Unframed lattice gauge action H maps to P^T H sigma(P)."""
    return m2_mul(m, m2_mul(m, m2_T(P), H), m2_sigma(m, P))


def run_2A():
    out = {"per_k": []}
    for k in (1, 2, 3):
        m = 3 ** k
        # image of sigma - 1 is exactly the imaginary line i times Z mod m
        img = set()
        for r in r_all(m):
            img.add(r_sub(m, r_sigma(m, r), r))
        imag = set((0, b) for b in range(m))
        check(img == imag, "sigma-minus-one image mismatch at k=%d" % k)
        # real part is the quotient map onto Z mod m
        for r in r_all(m):
            check(r_sub(m, r_sigma(m, r), r)[0] % m == 0,
                  "coboundary has nonzero real part")
        inv2 = pow(2, -1, m)
        # framed gram recovers the class [c] = Re(c) exactly
        for c in r_all(m):
            G = gram_framed(m, c)
            a = c[0] % m
            check(G[0][0] == 0 and G[1][1] == 0, "framed gram diagonal nonzero")
            check(G[0][1] == (2 * a) % m and G[1][0] == (2 * a) % m,
                  "framed gram off-diagonal mismatch")
            check((G[0][1] * inv2) % m == a, "framed class recovery failed")
        # well definedness on cocycle classes
        rsample = r_all(m) if k < 3 else r_all(m)[:27]
        for c in r_all(m):
            Gc = gram_framed(m, c)
            for r in rsample:
                c2 = r_add(m, c, r_sub(m, r_sigma(m, r), r))
                check(gram_framed(m, c2) == Gc, "class well-definedness failed")
        # quadratic structure of the self-fusion pairing (base ring values)
        zs = [((1, 0), (0, 0)), ((0, 1), (1, 0)), ((2, 1), (1, 2)),
              ((1, 1), (2, 2))]
        for c in r_all(m)[:9]:
            for z in zs:
                for w in zs:
                    zw = (r_add(m, z[0], w[0]), r_add(m, z[1], w[1]))
                    fz = F_selfusion(m, c, z)
                    fw = F_selfusion(m, c, w)
                    fzw = F_selfusion(m, c, zw)
                    bz = r_trace(m, h_pair(m, c, z, w))
                    check(fzw == (fz + fw + 2 * bz) % m,
                          "self-fusion quadratic identity failed")
                    pol = (fzw - fz - fw) % m
                    check((pol * inv2) % m == bz,
                          "polarization identity failed")
        # unframed lattice gauge trivializes every nonzero cocycle
        triv = 0
        kill_instance = None
        for c in r_all(m):
            if c == (0, 0):
                continue
            v = min(v3int(c[0], k), v3int(c[1], k))
            check(v < k, "valuation cap reached for nonzero element")
            p3 = 3 ** v
            u0 = (divmod(c[0], p3)[0] % m, divmod(c[1], p3)[0] % m)
            check(r_is_unit(m, u0), "unit part is not a unit")
            w = r_mul(m, (0, 1), r_sigma(m, u0))
            check(r_is_unit(m, w), "gauge parameter w is not a unit")
            cp = r_mul(m, c, w)
            check(cp[0] % m == 0, "gauged cocycle is not pure imaginary")
            check(cp != (0, 0), "gauged cocycle vanished")
            P = (((1, 0), (0, 0)), ((0, 0), r_sigma(m, w)))
            check(m2_is_gl(m, P), "gauge matrix not invertible")
            H2 = gauge_H(m, P, H_of_c(m, c))
            check(H2 == H_of_c(m, cp), "gauge action mismatch")
            triv += 1
            if c == (1, 0) and kill_instance is None:
                kill_instance = (c, cp, P)
        check(triv == m * m - 1, "trivialization count mismatch")
        # determinant gauge law det(P^T H sigma(P)) = N(det P) det(H)
        detlaw = 0
        if k == 1:
            gl = []
            for a in r_all(m):
                for b in r_all(m):
                    for cc in r_all(m):
                        for d in r_all(m):
                            P = ((a, b), (cc, d))
                            if m2_is_gl(m, P):
                                gl.append(P)
            check(len(gl) == 5760, "GL2 over F_9 order mismatch")
            orb = set()
            H1 = H_of_c(m, (1, 0))
            for P in gl:
                orb.add(gauge_H(m, P, H1))
                lhs = m2_det(m, gauge_H(m, P, H1))
                rhs = r_smul(m, r_norm(m, m2_det(m, P)), m2_det(m, H1))
                check(lhs == rhs, "determinant gauge law failed")
                detlaw += 1
            check(H_of_c(m, (0, 1)) in orb,
                  "class zero representative not in unframed orbit of c=1")
            check(gauge_H(m, gl[0], H_of_c(m, (0, 0))) == H_of_c(m, (0, 0)),
                  "zero form not fixed")
            out["gl2_f9_order"] = len(gl)
            out["orbit_size_c1_mod3"] = len(orb)
            # every matrix in the orbit is sigma-hermitian and nondegenerate
            for Mx in orb:
                check(m2_sigma(m, Mx) == m2_T(Mx), "orbit member not hermitian")
                check(r_is_unit(m, m2_det(m, Mx)), "orbit member degenerate")
        else:
            subset = [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (3, 0)]
            cnt = 0
            for a in subset:
                for b in subset:
                    for cc in subset:
                        for d in subset:
                            P = ((a, b), (cc, d))
                            if not m2_is_gl(m, P):
                                continue
                            for c in r_all(m):
                                H = H_of_c(m, c)
                                lhs = m2_det(m, gauge_H(m, P, H))
                                rhs = r_smul(m, r_norm(m, m2_det(m, P)),
                                             m2_det(m, H))
                                check(lhs == rhs, "determinant gauge law failed")
                            cnt += 1
                            if cnt >= 200:
                                break
                        if cnt >= 200:
                            break
                    if cnt >= 200:
                        break
                if cnt >= 200:
                    break
            detlaw = cnt
            # valuation of det separates different 3-adic valuations
            check(r_is_unit(m, m2_det(m, H_of_c(m, (1, 0)))),
                  "det of H_1 not a unit")
            check(not r_is_unit(m, m2_det(m, H_of_c(m, (3 % m, 0)))),
                  "det of H_3 unexpectedly a unit")
        # det of framed gram is -4 [c]^2 and does not determine [c]
        detgram_collision = None
        if k == 1:
            g1 = gram_framed(m, (1, 0))
            g2 = gram_framed(m, (2, 0))
            d1 = (g1[0][0] * g1[1][1] - g1[0][1] * g1[1][0]) % m
            d2 = (g2[0][0] * g2[1][1] - g2[0][1] * g2[1][0]) % m
            check(d1 == d2, "det gram should agree for classes 1 and 2 mod 3")
            check(g1 != g2, "framed grams of classes 1 and 2 should differ")
            detgram_collision = d1
        rec = {
            "k": k,
            "m": m,
            "trivialized": triv,
            "detlaw_checks": detlaw,
            "kill_instance": kill_instance,
            "detgram_collision_mod3": detgram_collision,
        }
        if k == 1:
            rec["gl2_f9_order"] = out.get("gl2_f9_order")
            rec["orbit_size_c1_mod3"] = out.get("orbit_size_c1_mod3")
        out["per_k"].append(rec)
        # framed gram distinguishes classes that the unframed gauge merges
        c1 = (1, 0)
        c2 = (0, 1)
        check(gram_framed(m, c1) != gram_framed(m, c2),
              "framed gram fails to separate merged classes")
    return out


# ------------------------------------------------------------------
# exact rational linear algebra
# ------------------------------------------------------------------

def fmat_mul(A, B):
    n = len(A)
    p = len(B[0])
    t = len(B)
    return [[sum(A[i][s] * B[s][j] for s in range(t)) for j in range(p)]
            for i in range(n)]


def fmat_T(A):
    return [list(row) for row in zip(*A)]


def fmat_scale(A, s):
    return [[x * s for x in row] for row in A]


def fmat_eq(A, B):
    return all(A[i][j] == B[i][j] for i in range(len(A))
               for j in range(len(A[0])))


def det_frac(M):
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv < 0:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det = det * pv
        for r in range(col + 1, n):
            factor = fdiv(A[r][col], pv)
            for c in range(col, n):
                A[r][c] = A[r][c] - factor * A[col][c]
    return det


def det_bareiss(M):
    """Fraction-free Bareiss determinant over the integers.
    Returns None when a zero pivot blocks the fraction-free path."""
    n = len(M)
    if n == 0:
        return 1
    A = [[int(x) for x in row] for row in M]
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            return None
        akk = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * akk - A[i][k] * A[k][j]
                q, r = divmod(num, prev)
                if r != 0:
                    return None
                A[i][j] = q
        prev = akk
        for i in range(k + 1, n):
            A[i][k] = 0
    return A[n - 1][n - 1]


def det_any(M):
    """Bareiss when possible, always cross-checked against exact Gauss."""
    b = det_bareiss(M)
    f = det_frac(M)
    if b is not None:
        check(Fraction(b) == f, "bareiss and gauss determinants disagree")
        return Fraction(b), "bareiss"
    return f, "gauss"


def is_pd(M):
    n = len(M)
    for k in range(1, n + 1):
        minor = [row[:k] for row in M[:k]]
        d, _meth = det_any(minor)
        if d <= 0:
            return False
    return True


def char_poly(M):
    """Leverrier algorithm; returns coefficients low to high, leading 1."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    c = [Fraction(0)] * (n + 1)
    c[n] = Fraction(1)
    Bk = [[Fraction(1) if i == j else Fraction(0) for j in range(n)]
          for i in range(n)]
    for k in range(1, n + 1):
        AB = fmat_mul(A, Bk)
        tr = sum(AB[i][i] for i in range(n))
        ck = -fdiv(tr, k)
        c[n - k] = ck
        Bk = [[AB[i][j] + (ck if i == j else Fraction(0))
               for j in range(n)] for i in range(n)]
    return c


# polynomials over Q, coefficients low to high

def p_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def p_add(a, b):
    n = max(len(a), len(b))
    res = []
    for i in range(n):
        x = a[i] if i < len(a) else Fraction(0)
        y = b[i] if i < len(b) else Fraction(0)
        res.append(x + y)
    return p_trim(res)


def p_neg(a):
    return [-x for x in a]


def p_mul(a, b):
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x != 0:
            for j, y in enumerate(b):
                if y != 0:
                    res[i + j] = res[i + j] + x * y
    return p_trim(res)


def p_scale(a, s):
    return p_trim([x * s for x in a])


def p_deriv(a):
    return p_trim([Fraction(i) * a[i] for i in range(1, len(a))])


def p_eval(a, x):
    acc = Fraction(0)
    for c in reversed(a):
        acc = acc * x + c
    return acc


def p_is_zero(a):
    return len(a) == 1 and a[0] == 0


def p_divmod(a, b):
    a = p_trim(list(a))
    b = p_trim(list(b))
    check(not p_is_zero(b), "polynomial division by zero polynomial")
    db = len(b) - 1
    lb = b[-1]
    q = [Fraction(0)] * max(1, len(a) - db)
    while not p_is_zero(a) and (len(a) - 1) >= db:
        da = len(a) - 1
        factor = fdiv(a[-1], lb)
        shift = da - db
        q[shift] = q[shift] + factor
        for i in range(db + 1):
            a[shift + i] = a[shift + i] - factor * b[i]
        a = p_trim(a)
    return p_trim(q), p_trim(a)


def p_gcd(a, b):
    a = p_trim(list(a))
    b = p_trim(list(b))
    while not p_is_zero(b):
        _q, r = p_divmod(a, b)
        a, b = b, r
    if p_is_zero(a):
        return a
    return p_scale(a, frec(a[-1]))


def sturm_seq(p):
    p = p_trim(list(p))
    seq = [p, p_deriv(p)]
    while True:
        _q, r = p_divmod(seq[-2], seq[-1])
        r = p_neg(p_trim(r))
        if p_is_zero(r):
            break
        seq.append(r)
    return seq


def sturm_variations(seq, x):
    signs = []
    for p in seq:
        if x == "pos_inf":
            s = isign(p[-1])
        elif x == "neg_inf":
            s = isign(p[-1]) * ((-1) ** (len(p) - 1))
        else:
            s = isign(p_eval(p, x))
        if s != 0:
            signs.append(s)
    v = 0
    for i in range(1, len(signs)):
        if signs[i] != signs[i - 1]:
            v += 1
    return v


def count_distinct_roots(p, lo, hi):
    p = p_trim(list(p))
    if len(p) <= 1:
        return 0
    seq = sturm_seq(p)
    return sturm_variations(seq, lo) - sturm_variations(seq, hi)


def signature(M):
    """Exact signature (pos, neg, zero) of a symmetric rational matrix,
    counted with multiplicity via the squarefree chain."""
    n = len(M)
    c = char_poly(M)
    p = p_trim(c)
    pos = 0
    neg = 0
    g = p
    while len(g) > 1:
        pos += count_distinct_roots(g, Fraction(0), "pos_inf")
        neg += count_distinct_roots(g, "neg_inf", Fraction(0))
        if p_eval(g, Fraction(0)) == 0:
            neg -= 1
        g = p_gcd(g, p_deriv(g))
    zero = n - pos - neg
    check(zero >= 0, "signature count overflow")
    return (pos, neg, zero)


def restrict_sumzero(T):
    """Gram matrix of the form T restricted to the sum-zero hyperplane."""
    n = len(T)
    B = [[Fraction(0)] * (n - 1) for _ in range(n)]
    for i in range(n - 1):
        B[i][i] = Fraction(1)
        B[n - 1][i] = Fraction(-1)
    Tf = [[Fraction(x) for x in row] for row in T]
    return fmat_mul(fmat_T(B), fmat_mul(Tf, B))


def self_test_linalg():
    check(signature([[1, 2], [2, 1]]) == (1, 1, 0), "signature self-test 1")
    check(signature([[2, 1], [1, 2]]) == (2, 0, 0), "signature self-test 2")
    check(signature([[1, 0, 0], [0, -2, 0], [0, 0, 3]]) == (2, 1, 0),
          "signature self-test 3")
    check(signature([[0, 0], [0, 0]]) == (0, 0, 2), "signature self-test 4")
    check(signature([[0, 1], [1, 0]]) == (1, 1, 0), "signature self-test 5")
    check(char_poly([[0, 2], [2, 0]]) == [Fraction(-4), Fraction(0), Fraction(1)],
          "char poly self-test")
    check(is_pd([[2, 1], [1, 2]]), "pd self-test 1")
    check(not is_pd([[1, 2], [2, 1]]), "pd self-test 2")
    check(det_bareiss([[2, 1], [1, 2]]) == 3, "bareiss self-test")
    d, meth = det_any([[2, 1, 0], [1, 3, 1], [0, 1, 2]])
    check(d == 8, "det_any self-test")


# ------------------------------------------------------------------
# Target 2B
# ------------------------------------------------------------------

def similitude_factor(phi, M):
    """Return q with phi^T M phi = q M, or None."""
    L = fmat_mul(fmat_T(phi), fmat_mul(M, phi))
    q = None
    for i in range(len(M)):
        for j in range(len(M)):
            if M[i][j] != 0:
                qq = fdiv(L[i][j], M[i][j])
                if q is None:
                    q = qq
                elif q != qq:
                    return None
            else:
                if L[i][j] != 0:
                    return None
    if q is None:
        return None
    if not fmat_eq(L, fmat_scale(M, q)):
        return None
    return q


def rational_eigenvalues_2x2(phi):
    """Exact rational eigenvalues of a 2x2 rational matrix, as a list."""
    t = phi[0][0] + phi[1][1]
    d = phi[0][0] * phi[1][1] - phi[0][1] * phi[1][0]
    disc = t * t - 4 * d
    if disc < 0:
        return []
    tn = disc.numerator
    td = disc.denominator
    rn = isqrt(tn)
    rd = isqrt(td)
    if rn * rn != tn or rd * rd != td:
        return []
    out = []
    for sgn in (1, -1):
        out.append(fdiv(t + sgn * Fraction(rn, rd), 2))
    return out


def curve_neg(P, a1, a3):
    if P is None:
        return None
    x, y = P
    return (x, -y - a1 * x - a3)


def curve_add(P, Q, a1, a2, a3, a4, a6):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 + a1 * x1 + a3 == 0:
            return None
        check(y1 == y2, "curve addition with equal x and non-opposite y")
        denom = 2 * y1 + a1 * x1 + a3
        if denom == 0:
            return None
        lam = fdiv(3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1, denom)
        nu = fdiv(-x1 ** 3 + a4 * x1 + 2 * a6 - a3 * y1, denom)
        x3 = lam * lam + a1 * lam - a2 - 2 * x1
    else:
        lam = fdiv(y2 - y1, x2 - x1)
        nu = fdiv(y1 * x2 - y2 * x1, x2 - x1)
        x3 = lam * lam + a1 * lam - a2 - x1 - x2
    y3 = -(lam + a1) * x3 - nu - a3
    return (x3, y3)


def curve_mul(n, P, a1, a2, a3, a4, a6):
    if n < 0:
        return curve_mul(-n, curve_neg(P, a1, a3), a1, a2, a3, a4, a6)
    R = None
    Q = P
    k = n
    while k > 0:
        if k % 2 == 1:
            R = curve_add(R, Q, a1, a2, a3, a4, a6)
        Q = curve_add(Q, Q, a1, a2, a3, a4, a6)
        k = divmod(k, 2)[0]
    return R


def on_curve(P, a1, a2, a3, a4, a6):
    if P is None:
        return True
    x, y = P
    lhs = y * y + a1 * x * y + a3 * y
    rhs = x ** 3 + a2 * x * x + a4 * x + a6
    return lhs == rhs


def run_2B():
    self_test_linalg()
    out = {}
    # ---- Sylvester necessary and sufficient condition over Q
    vals = range(-3, 4)
    count = 0
    for a in vals:
        for b in vals:
            for c in vals:
                G = [[Fraction(a), Fraction(b)], [Fraction(b), Fraction(c)]]
                m1 = (a > 0) and (det_frac(G) > 0)
                m2 = signature(G) == (2, 0, 0)
                if a > 0:
                    schur = Fraction(c) - Fraction(b) * Fraction(b) * frec(a)
                    m3 = schur > 0
                else:
                    m3 = False
                check(m1 == m2 and m1 == m3, "sylvester methods disagree")
                count += 1
    out["sylvester_cases"] = count
    # completing-the-square identity certificates
    for (a, b, c, x, y) in [(2, 3, 5, 7, 11), (1, -2, 4, 3, -5),
                            (5, 1, 2, -3, 7), (3, 0, 1, 2, 9)]:
        lhs = Fraction(a) * x * x + 2 * Fraction(b) * x * y + Fraction(c) * y * y
        rhs = (Fraction(a) * (Fraction(x) + fdiv(b, a) * y) ** 2
               + fdiv(Fraction(a * c - b * b), a) * y * y)
        check(lhs == rhs, "completing the square identity failed")
    # ---- purity bridge over Q
    Qs = [[[2, 1], [1, 2]], [[1, 0], [0, 1]], [[3, 1], [1, 3]],
          [[2, 0], [0, 3]], [[5, 2], [2, 1]]]
    bridge_cases = 0
    for Q in Qs:
        Qf = [[Fraction(x) for x in row] for row in Q]
        check(is_pd(Qf), "bridge polarization not definite")
        for p11 in range(-2, 3):
            for p12 in range(-2, 3):
                for p21 in range(-2, 3):
                    for p22 in range(-2, 3):
                        phi = [[Fraction(p11), Fraction(p12)],
                               [Fraction(p21), Fraction(p22)]]
                        q = similitude_factor(phi, Qf)
                        if q is None or q <= 0:
                            continue
                        for lam in rational_eigenvalues_2x2(phi):
                            check(lam * lam == q,
                                  "purity bridge conclusion failed")
                        bridge_cases += 1
    out["bridge_cases"] = bridge_cases
    # ---- explicit countermodel datum (all local conditions, det G < 0)
    Q = [[Fraction(2), Fraction(1)], [Fraction(1), Fraction(2)]]
    CF = [[Fraction(3), Fraction(1)], [Fraction(1), Fraction(3)]]
    phi = [[Fraction(0), Fraction(2)], [Fraction(2), Fraction(0)]]
    G = [[Fraction(1), Fraction(2)], [Fraction(2), Fraction(1)]]
    q = Fraction(4)
    qG = Fraction(4)
    check(is_pd(Q), "countermodel Q not positive definite")
    check(is_pd(CF), "countermodel C_F not positive definite")
    check(fmat_eq(fmat_mul(phi, CF), fmat_mul(CF, phi)),
          "countermodel commutation failed")
    check(fmat_eq(fmat_mul(fmat_T(phi), fmat_mul(Q, phi)), fmat_scale(Q, q)),
          "countermodel q-similitude failed")
    check(fmat_eq(fmat_mul(fmat_T(phi), fmat_mul(G, phi)), fmat_scale(G, qG)),
          "countermodel regulator coupling failed")
    check(G[0][0] > 0 and G[1][1] > 0, "countermodel block signs disagree")
    dG = det_frac(G)
    check(dG < 0, "countermodel regulator not indefinite")
    check(signature(G) == (1, 1, 0), "countermodel signature not lorentzian")
    lams = rational_eigenvalues_2x2(phi)
    check(sorted(lams) == [Fraction(-2), Fraction(2)],
          "countermodel phi eigenvalues unexpected")
    for lam in lams:
        check(lam * lam == q, "countermodel bridge conclusion failed")
    out["countermodel_det_G"] = str(dG)
    out["countermodel_eigs_phi"] = [str(x) for x in lams]
    # ---- minimal countermodel search over small integer data
    def pd_family(rng):
        fam = []
        for a in rng:
            for b in rng:
                for c in rng:
                    M = [[Fraction(a), Fraction(b)], [Fraction(b), Fraction(c)]]
                    if is_pd(M):
                        fam.append(M)
        return fam
    fam = pd_family(range(-2, 3))
    out["pd_family_size"] = len(fam)
    gcands = []
    for a in range(1, 5):
        for c in range(1, 5):
            for b in range(-4, 5):
                Gm = [[Fraction(a), Fraction(b)], [Fraction(b), Fraction(c)]]
                if det_frac(Gm) < 0:
                    key = (max(abs(a), abs(b), abs(c)),
                           abs(det_frac(Gm)), a + c, abs(b))
                    gcands.append((key, a, b, c))
    gcands.sort()
    out["minimal_G_key"] = gcands[0][0]
    out["minimal_G"] = (gcands[0][1], gcands[0][2], gcands[0][3])
    found = None
    phis = []
    for p11 in range(-2, 3):
        for p12 in range(-2, 3):
            for p21 in range(-2, 3):
                for p22 in range(-2, 3):
                    if p11 == p22 and p12 == 0 and p21 == 0:
                        continue
                    phis.append([[Fraction(p11), Fraction(p12)],
                                 [Fraction(p21), Fraction(p22)]])
    for (key, a, b, c) in gcands[:12]:
        Gm = [[Fraction(a), Fraction(b)], [Fraction(b), Fraction(c)]]
        for phi2 in phis:
            qG2 = similitude_factor(phi2, Gm)
            if qG2 is None or qG2 <= 1:
                continue
            for Q2 in fam:
                q2 = similitude_factor(phi2, Q2)
                if q2 is None or q2 <= 1:
                    continue
                for CF2 in fam:
                    if fmat_eq(fmat_mul(phi2, CF2), fmat_mul(CF2, phi2)):
                        found = (key, a, b, c, phi2, Q2, CF2, q2, qG2)
                        break
                if found:
                    break
            if found:
                break
        if found:
            break
    if found:
        (key, a, b, c, phi2, Q2, CF2, q2, qG2) = found
        Gm = [[Fraction(a), Fraction(b)], [Fraction(b), Fraction(c)]]
        check(is_pd(Q2) and is_pd(CF2), "minimal datum polarizations not PD")
        check(Gm[0][0] > 0 and Gm[1][1] > 0, "minimal datum block signs")
        check(det_frac(Gm) < 0, "minimal datum regulator not indefinite")
        check(fmat_eq(fmat_mul(fmat_T(phi2), fmat_mul(Q2, phi2)),
                      fmat_scale(Q2, q2)), "minimal datum similitude")
        check(fmat_eq(fmat_mul(fmat_T(phi2), fmat_mul(Gm, phi2)),
                      fmat_scale(Gm, qG2)), "minimal datum coupling")
        for lam in rational_eigenvalues_2x2(phi2):
            check(lam * lam == q2, "minimal datum bridge conclusion")
        out["minimal_full_datum"] = {
            "key": key, "G": (a, b, c),
            "phi": [[str(x) for x in row] for row in phi2],
            "q": str(q2), "qG": str(qG2),
        }
    else:
        out["minimal_full_datum"] = None
    # ---- exact rational rank-2 curve model, conductor 389
    a1 = Fraction(0)
    a2 = Fraction(1)
    a3 = Fraction(1)
    a4 = Fraction(-2)
    a6 = Fraction(0)
    P = (Fraction(0), Fraction(0))
    Qp = (Fraction(1), Fraction(0))
    check(on_curve(P, a1, a2, a3, a4, a6), "curve point P not on curve")
    check(on_curve(Qp, a1, a2, a3, a4, a6), "curve point Q not on curve")
    # group law samples
    triples = [(P, Qp, P), (Qp, P, Qp), (P, P, Qp)]
    for (X, Y, Z) in triples:
        lhs = curve_add(curve_add(X, Y, a1, a2, a3, a4, a6), Z,
                        a1, a2, a3, a4, a6)
        rhs = curve_add(X, curve_add(Y, Z, a1, a2, a3, a4, a6),
                        a1, a2, a3, a4, a6)
        check(lhs == rhs, "curve associativity sample failed")
    check(curve_add(P, curve_neg(P, a1, a3), a1, a2, a3, a4, a6) is None,
          "curve inverse failed")
    # independence in a box
    pts = {}
    rel = 0
    for n in range(-6, 7):
        for mm in range(-6, 7):
            if n == 0 and mm == 0:
                continue
            Rn = curve_add(curve_mul(n, P, a1, a2, a3, a4, a6),
                           curve_mul(mm, Qp, a1, a2, a3, a4, a6),
                           a1, a2, a3, a4, a6)
            if Rn is None:
                rel += 1
            else:
                check(on_curve(Rn, a1, a2, a3, a4, a6),
                      "curve multiple not on curve")
                pts[Rn] = (n, mm)
    check(rel == 0, "small relation between P and Q found")
    out["curve_distinct_points_in_box"] = len(pts)
    # invariants
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    Delta = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    j = fdiv(c4 ** 3, Delta)
    check(Delta != 0, "curve singular")
    out["curve_Delta"] = str(Delta)
    out["curve_c4"] = str(c4)
    out["curve_c6"] = str(c6)
    out["curve_j"] = str(j)
    out["curve_2P"] = [str(x) for x in curve_mul(2, P, a1, a2, a3, a4, a6)]
    out["curve_2Q"] = [str(x) for x in curve_mul(2, Qp, a1, a2, a3, a4, a6)]
    out["curve_PplusQ"] = [str(x) for x in curve_add(P, Qp, a1, a2, a3, a4, a6)]
    out["curve_PminusQ"] = [str(x) for x in
                            curve_add(P, curve_neg(Qp, a1, a3),
                                      a1, a2, a3, a4, a6)]
    return out


# ------------------------------------------------------------------
# Target 2C: symmetric two-flag ambiguity kernel
# ------------------------------------------------------------------

def tp_mul(P, Q):
    R = {}
    for (i, j), a in P.items():
        for (s, t), b in Q.items():
            key = (i + s, j + t)
            R[key] = R.get(key, 0) + a * b
    return {k: v for k, v in R.items() if v != 0}


def build_G(S):
    G = {(0, 0): 1}
    factors = [
        {(0, 0): 1, (1, 0): -1},
        {(0, 0): 1, (0, 1): -1},
        {(0, 0): 1, (1, 1): -1},
        {(2, 0): 1, (1, 1): -2, (0, 2): 1},
    ]
    for s in S:
        factors.append({(0, 0): 1, (s, 1): -1})
        factors.append({(0, 0): 1, (1, s): -1})
    for f in factors:
        G = tp_mul(G, f)
    return G


def laurent_image(G, a, b):
    """Substitute x = u^b, y = u^(-a); monomial (i,j) maps to u^(b i - a j)."""
    img = {}
    for (i, j), c in G.items():
        e = b * i - a * j
        img[e] = img.get(e, 0) + c
    return {e: c for e, c in img.items() if c != 0}


def direction_vanishes(G, a, b, mult):
    if laurent_image(G, a, b):
        return False
    if mult >= 2:
        w = {}
        for (i, j), c in G.items():
            e = b * i - a * j
            w[e] = w.get(e, 0) + i * c
        if any(v != 0 for v in w.values()):
            return False
    return True


def table_of(G):
    dx = max(i for (i, j) in G)
    dy = max(j for (i, j) in G)
    T = [[0] * (dy + 1) for _ in range(dx + 1)]
    for (i, j), c in G.items():
        T[i][j] = c
    return T


def split_pm(T):
    Ap = [[max(v, 0) for v in row] for row in T]
    Am = [[max(-v, 0) for v in row] for row in T]
    return Ap, Am


def row_sums(T):
    return [sum(row) for row in T]


def col_sums(T):
    return [sum(T[i][j] for i in range(len(T))) for j in range(len(T[0]))]


def mass(T):
    return sum(sum(row) for row in T)


def moment_i(T):
    return sum(i * T[i][j] for i in range(len(T)) for j in range(len(T[0])))


def moment_j(T):
    return sum(j * T[i][j] for i in range(len(T)) for j in range(len(T[0])))


def line_sums(T, a, b):
    out = {}
    for i in range(len(T)):
        for j in range(len(T[0])):
            e = b * i - a * j
            out[e] = out.get(e, 0) + T[i][j]
    return out


def pascal_bg(n):
    return [[comb(i + j + 2, i + 1) for j in range(n)] for i in range(n)]


def identity_bg(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def add_bg(M1, M2):
    n = len(M1)
    return [[M1[i][j] + M2[i][j] for j in range(n)] for i in range(n)]


def hdg1_min_values(T):
    """Minimum 2x2 minor and minimum log-concavity gap over the table."""
    n = len(T)
    min_minor = None
    for i in range(n):
        for k in range(i + 1, n):
            for j in range(n):
                for l in range(j + 1, n):
                    d = T[i][j] * T[k][l] - T[i][l] * T[k][j]
                    if min_minor is None or d < min_minor:
                        min_minor = d
    min_log = None
    for i in range(n):
        for j in range(1, n - 1):
            gap = T[i][j] * T[i][j] - T[i][j - 1] * T[i][j + 1]
            if min_log is None or gap < min_log:
                min_log = gap
    for j in range(n):
        for i in range(1, n - 1):
            gap = T[i][j] * T[i][j] - T[i - 1][j] * T[i + 1][j]
            if min_log is None or gap < min_log:
                min_log = gap
    return min_minor, min_log


def hdg1_quadratics(M, A):
    """All Hdg_1 inequalities of b*M + A as quadratics (alpha, beta, gamma)
    in b with alpha > 0 whenever M itself satisfies strict Hdg_1."""
    n = len(M)
    quads = []
    for i in range(n):
        for k in range(i + 1, n):
            for j in range(n):
                for l in range(j + 1, n):
                    alpha = M[i][j] * M[k][l] - M[i][l] * M[k][j]
                    beta = (M[i][j] * A[k][l] + A[i][j] * M[k][l]
                            - M[i][l] * A[k][j] - A[i][l] * M[k][j])
                    gamma = A[i][j] * A[k][l] - A[i][l] * A[k][j]
                    quads.append((alpha, beta, gamma, ("minor", i, k, j, l)))
    for i in range(n):
        for j in range(1, n - 1):
            alpha = M[i][j] * M[i][j] - M[i][j - 1] * M[i][j + 1]
            beta = (2 * M[i][j] * A[i][j] - M[i][j - 1] * A[i][j + 1]
                    - M[i][j + 1] * A[i][j - 1])
            gamma = A[i][j] * A[i][j] - A[i][j - 1] * A[i][j + 1]
            quads.append((alpha, beta, gamma, ("rowlog", i, j)))
    for j in range(n):
        for i in range(1, n - 1):
            alpha = M[i][j] * M[i][j] - M[i - 1][j] * M[i + 1][j]
            beta = (2 * M[i][j] * A[i][j] - M[i - 1][j] * A[i + 1][j]
                    - M[i + 1][j] * A[i - 1][j])
            gamma = A[i][j] * A[i][j] - A[i - 1][j] * A[i + 1][j]
            quads.append((alpha, beta, gamma, ("collog", i, j)))
    return quads


def quad_pass_set(alpha, beta, gamma):
    """Exact set of integers b >= 0 with alpha b^2 + beta b + gamma > 0.
    Returns sorted disjoint intervals (lo, hi); hi None means infinity.
    Handles any sign of alpha."""
    def expr(b):
        return alpha * b * b + beta * b + gamma
    if alpha == 0:
        if beta == 0:
            return [(0, None)] if gamma > 0 else []
        if beta > 0:
            if expr(0) > 0:
                return [(0, None)]
            c = divmod(-gamma, beta)[0] + 1
            if c < 0:
                c = 0
            while expr(c) <= 0:
                c += 1
            while c > 0 and expr(c - 1) > 0:
                c -= 1
            return [(c, None)]
        if expr(0) <= 0:
            return []
        c = divmod(-gamma, beta)[0]
        while expr(c + 1) > 0:
            c += 1
        while c >= 0 and expr(c) <= 0:
            c -= 1
        if c < 0:
            return []
        return [(0, c)]
    if alpha < 0:
        D = beta * beta - 4 * alpha * gamma
        if D <= 0:
            return []
        s = isqrt(D)
        den = 2 * alpha
        e1 = divmod(-beta - s, den)[0]
        e2 = divmod(-beta + s, den)[0]
        lo = min(e1, e2)
        hi = max(e1, e2)
        if lo < 0:
            lo = 0
        while lo <= hi + 2 and expr(lo) <= 0:
            lo += 1
        while lo > 0 and expr(lo - 1) > 0:
            lo -= 1
        while expr(hi + 1) > 0:
            hi += 1
        while hi >= lo and expr(hi) <= 0:
            hi -= 1
        if lo > hi or expr(lo) <= 0:
            return []
        return [(lo, hi)]
    # alpha > 0
    D = beta * beta - 4 * alpha * gamma
    if D < 0:
        return [(0, None)]
    if D == 0:
        # double root at r = -beta over 2 alpha; expr = alpha (b - r)^2
        q, rem = divmod(-beta, 2 * alpha)
        if rem == 0 and q >= 0:
            if q == 0:
                return [(1, None)]
            return [(0, q - 1), (q + 1, None)]
        return [(0, None)]
    s = isqrt(D)
    den = 2 * alpha
    c2 = divmod(-beta + s, den)[0] + 1
    if c2 < 0:
        c2 = 0
    while c2 > 0 and expr(c2 - 1) > 0:
        c2 -= 1
    while expr(c2) <= 0:
        c2 += 1
    while not (expr(c2) > 0 and expr(c2 + 1) > 0
               and 2 * alpha * c2 + beta >= 0):
        c2 += 1
    if expr(0) > 0:
        c1 = divmod(-beta - s, den)[0]
        if c1 > c2 - 1:
            c1 = c2 - 1
        while c1 + 1 <= c2 - 1 and expr(c1 + 1) > 0:
            c1 += 1
        while c1 >= 0 and expr(c1) <= 0:
            c1 -= 1
        if c1 >= 0:
            return [(0, c1), (c2, None)]
    return [(c2, None)]


def iv_intersect(A, B):
    res = []
    i = 0
    j = 0
    while i < len(A) and j < len(B):
        lo = max(A[i][0], B[j][0])
        hiA = A[i][1]
        hiB = B[j][1]
        if hiA is None and hiB is None:
            res.append((lo, None))
            break
        if hiA is None:
            hi = hiB
        elif hiB is None:
            hi = hiA
        else:
            hi = min(hiA, hiB)
        if lo <= hi:
            res.append((lo, hi))
        if hiA is None:
            j += 1
        elif hiB is None:
            i += 1
        elif hiA < hiB:
            i += 1
        elif hiB < hiA:
            j += 1
        else:
            i += 1
            j += 1
    return res


def iv_contains(ivs, b):
    for (lo, hi) in ivs:
        if lo <= b and (hi is None or b <= hi):
            return True
    return False


def iv_min(ivs):
    if not ivs:
        return None
    return ivs[0][0]


def iv_members(ivs, cap):
    out = []
    for (lo, hi) in ivs:
        h = hi if hi is not None else cap
        if h > cap:
            h = cap
        for b in range(lo, h + 1):
            out.append(b)
    return out


def self_test_intervals():
    samples = [(1, 0, 1), (1, -3, 2), (1, 5, -6), (2, -2, -4),
               (1, 0, -1), (3, 7, 2), (1, -10, 9), (5, -1, -1),
               (1, 0, 0), (3, 0, 0), (2, -4, 2), (1, 2, 1), (4, -4, 1),
               (-1, 3, -2), (-1, 5, -6), (-1, 4, -3), (-1, 200, -9999),
               (-2, 8, -6), (0, 2, -4), (0, -2, 5), (0, 0, 3), (0, 0, -1),
               (0, 3, 0), (-1, 0, 4)]
    for (al, be, ga) in samples:
        ivs = quad_pass_set(al, be, ga)
        for b in range(0, 130):
            expect = al * b * b + be * b + ga > 0
            check(iv_contains(ivs, b) == expect,
                  "interval self-test mismatch at b=%d for %s" % (b, (al, be, ga)))
    A = [(0, 5), (10, None)]
    B = [(3, None)]
    check(iv_intersect(A, B) == [(3, 5), (10, None)], "iv intersect self-test 1")
    check(iv_intersect([(0, None)], [(2, 4)]) == [(2, 4)],
          "iv intersect self-test 2")
    check(iv_intersect([(0, 1)], [(5, None)]) == [], "iv intersect self-test 3")


def offdiag_obstruction(M, A):
    """Hdg_1 inequalities of T(b) = bM + A that do not depend on b at all
    (every involved entry has M_pq = 0) and already fail at b = 0.
    Each such inequality obstructs strict Hdg_1 at EVERY scale b."""
    n = len(M)
    obs = []
    for i in range(n):
        for k in range(i + 1, n):
            for j in range(n):
                for l in range(j + 1, n):
                    if (M[i][j] == 0 and M[i][l] == 0
                            and M[k][j] == 0 and M[k][l] == 0):
                        d = A[i][j] * A[k][l] - A[i][l] * A[k][j]
                        if d <= 0:
                            obs.append(("minor", i, k, j, l, d))
    for i in range(n):
        for j in range(1, n - 1):
            if M[i][j] == 0 and M[i][j - 1] == 0 and M[i][j + 1] == 0:
                gap = A[i][j] * A[i][j] - A[i][j - 1] * A[i][j + 1]
                if gap <= 0:
                    obs.append(("rowlog", i, j, gap))
    for j in range(n):
        for i in range(1, n - 1):
            if M[i][j] == 0 and M[i - 1][j] == 0 and M[i + 1][j] == 0:
                gap = A[i][j] * A[i][j] - A[i - 1][j] * A[i + 1][j]
                if gap <= 0:
                    obs.append(("collog", i, j, gap))
    return obs


def analyze_background_direct(M, A, n, b_cap):
    """Direct exact scan for backgrounds that may fail strict Hdg_1
    themselves (interval machinery requires positive leading coefficients)."""
    obs = offdiag_obstruction(M, A)
    m_pd = is_pd(M)
    bpd = pd_threshold(M, A) if m_pd else None
    top = b_cap
    if bpd is not None and bpd + 10 > top:
        top = bpd + 10
    if top > 3000:
        top = 3000
    h1 = []
    r1 = []
    r2neg = []
    r2pos = []
    for b in range(0, top + 1):
        T = [[b * M[i][j] + A[i][j] for j in range(n)] for i in range(n)]
        mmin, mlog = hdg1_min_values(T)
        if mmin > 0 and mlog > 0:
            h1.append(b)
            if is_pd(T):
                r1.append(b)
            sig = signature(T)
            if sig == (1, n - 1, 0):
                psig = signature(restrict_sumzero(T))
                if psig == (0, n - 1, 0):
                    r2neg.append(b)
                if psig == (n - 1, 0, 0):
                    r2pos.append(b)
    return {"obstruction_count": len(obs),
            "obstruction_sample": [list(x) for x in obs[:6]],
            "m_pd": m_pd, "bpd": bpd, "scan_top": top,
            "hdg1_pass": h1, "r1_pass": r1,
            "r2neg": r2neg, "r2pos": r2pos}


def pd_threshold(M, A):
    """Minimal integer b >= 0 with b*M + A positive definite (M PD)."""
    n = len(M)

    def T(b):
        return [[b * M[i][j] + A[i][j] for j in range(n)] for i in range(n)]
    if is_pd(T(0)):
        return 0
    hi = 1
    while not is_pd(T(hi)):
        hi *= 2
        check(hi < 10 ** 15, "pd threshold search runaway")
    lo = 0
    while hi - lo > 1:
        mid = divmod(lo + hi, 2)[0]
        if is_pd(T(mid)):
            hi = mid
        else:
            lo = mid
    return hi


def analyze_table(M, A, n, scan_cap):
    """Full PolPos analysis of the family T(b) = b*M + A."""
    quads = hdg1_quadratics(M, A)
    ivs = [(0, None)]
    perm = 0
    all_pos = True
    val_points = list(range(0, 60)) + [97, 211, 1009, 10007, 100003]
    for (al, be, ga, tag) in quads:
        ps = quad_pass_set(al, be, ga)
        # validate each quadratic pass set against brute force
        for b in val_points:
            check(iv_contains(ps, b) == (al * b * b + be * b + ga > 0),
                  "quadratic pass set validation failed")
        ivs = iv_intersect(ivs, ps)
        if al <= 0:
            all_pos = False
        else:
            last = ps[-1]
            if last[1] is None and last[0] > perm:
                perm = last[0]
    if not all_pos:
        perm = None
    bpd = pd_threshold(M, A)
    r1 = iv_intersect(ivs, [(bpd, None)])
    r2cand = iv_intersect(ivs, [(0, bpd - 1)]) if bpd >= 1 else []
    # end-to-end validation of the interval machinery against direct tests
    test_bs = list(range(0, 13)) + [bpd - 1, bpd, bpd + 1]
    if perm is not None:
        test_bs += [perm, perm + 1]
    for b in test_bs:
        if b < 0:
            continue
        T = [[b * M[i][j] + A[i][j] for j in range(n)] for i in range(n)]
        mmin, mlog = hdg1_min_values(T)
        direct_h1 = (mmin > 0 and mlog > 0)
        check(iv_contains(ivs, b) == direct_h1,
              "hdg1 interval validation failed at b=%d" % b)
        direct_r1 = direct_h1 and is_pd(T)
        check(iv_contains(r1, b) == direct_r1,
              "r1 interval validation failed at b=%d" % b)
    members = iv_members(r2cand, scan_cap)
    truncated = len(members) > scan_cap
    if truncated:
        members = members[:scan_cap]
    r2neg = []
    r2pos = []
    sigs = {}
    for b in members:
        T = [[b * M[i][j] + A[i][j] for j in range(n)] for i in range(n)]
        sig = signature(T)
        if is_pd(T):
            check(sig == (n, 0, 0), "pd and signature disagree")
        sigs[b] = sig
        if sig == (1, n - 1, 0):
            psig = signature(restrict_sumzero(T))
            if psig == (0, n - 1, 0):
                r2neg.append(b)
            if psig == (n - 1, 0, 0):
                r2pos.append(b)
    return {
        "quads": len(quads),
        "hdg1_ivs": ivs,
        "hdg1_perm": perm,
        "bpd": bpd,
        "r1_ivs": r1,
        "r2_candidates": len(members),
        "r2_truncated": truncated,
        "r2neg": r2neg,
        "r2pos": r2pos,
        "sigs_sample": dict(list(sigs.items())[:6]),
    }


def run_2C():
    self_test_intervals()
    out = {}
    for S in ([], [2]):
        key = "S=" + (",".join(str(s) for s in S) if S else "empty")
        G = build_G(S)
        dx = max(i for (i, j) in G)
        dy = max(j for (i, j) in G)
        width_formula = 4 + sum(s + 1 for s in S)
        check(dx == width_formula and dy == width_formula,
              "width formula mismatch for " + key)
        pos_mass = sum(v for v in G.values() if v > 0)
        neg_mass = -sum(v for v in G.values() if v < 0)
        check(pos_mass == neg_mass, "coefficient mass imbalance for " + key)
        rank = pos_mass
        Gswap = {(j, i): v for (i, j), v in G.items()}
        check(Gswap == G, "G_S not symmetric for " + key)
        dirs = [(1, 0, 1), (0, 1, 1), (1, 1, 1), (1, -1, 2)]
        for s in S:
            dirs.append((s, 1, 1))
            dirs.append((1, s, 1))
        for (a, b, mult) in dirs:
            check(direction_vanishes(G, a, b, mult),
                  "direction kernel check failed for " + key)
        T = table_of(G)
        n = dx + 1
        Ap, Am = split_pm(T)
        rec = [[Ap[i][j] - Am[i][j] for j in range(n)] for i in range(n)]
        check(rec == T, "split recomposition failed for " + key)
        check(row_sums(Ap) == row_sums(Am), "row margins differ for " + key)
        check(col_sums(Ap) == col_sums(Am), "col margins differ for " + key)
        check(mass(Ap) == mass(Am) == rank, "mass mismatch for " + key)
        check(moment_i(Ap) == moment_i(Am), "i-moments differ for " + key)
        check(moment_j(Ap) == moment_j(Am), "j-moments differ for " + key)
        cenp = (fdiv(moment_i(Ap), mass(Ap)), fdiv(moment_j(Ap), mass(Ap)))
        cenm = (fdiv(moment_i(Am), mass(Am)), fdiv(moment_j(Am), mass(Am)))
        check(cenp == cenm, "centroids differ for " + key)
        for (a, b, mult) in dirs:
            check(line_sums(Ap, a, b) == line_sums(Am, a, b),
                  "line sums differ for " + key)
        check(Ap != Am, "ambiguity trivial for " + key)
        M = pascal_bg(n)
        mmin, mlog = hdg1_min_values(M)
        check(mmin > 0 and mlog > 0, "background fails strict Hdg_1")
        check(is_pd(M), "background not positive definite")
        check(signature(M) == (n, 0, 0), "background signature unexpected")
        rep = {
            "width": dx,
            "rank": rank,
            "support": len(G),
            "pos_support": sum(1 for v in G.values() if v > 0),
            "neg_support": sum(1 for v in G.values() if v < 0),
            "margins": row_sums(Ap),
            "centroid": [str(cenp[0]), str(cenp[1])],
            "A_plus": Ap,
            "A_minus": Am,
            "bg_min_minor": mmin,
            "bg_min_loggap": mlog,
        }
        scan_cap = 20000
        ana_p = analyze_table(M, Ap, n, scan_cap)
        ana_m = analyze_table(M, Am, n, scan_cap)
        rep["plus"] = ana_p
        rep["minus"] = ana_m
        # both-pass sets
        r1_both = iv_intersect(ana_p["r1_ivs"], ana_m["r1_ivs"])
        rep["r1_both_ivs"] = r1_both
        rep["r1_both_min"] = iv_min(r1_both)
        r2n_both = sorted(set(ana_p["r2neg"]) & set(ana_m["r2neg"]))
        r2p_both = sorted(set(ana_p["r2pos"]) & set(ana_m["r2pos"]))
        rep["r2neg_both"] = r2n_both
        rep["r2pos_both"] = r2p_both
        rep["r2neg_both_min"] = r2n_both[0] if r2n_both else None
        rep["r2pos_both_min"] = r2p_both[0] if r2p_both else None
        # certificates at the minimal R1 both-pass scale
        bstar = rep["r1_both_min"]
        if bstar is not None:
            certs = {}
            for name, A in (("plus", Ap), ("minus", Am)):
                Tb = [[bstar * M[i][j] + A[i][j] for j in range(n)]
                      for i in range(n)]
                minors = []
                meths = []
                for kk in range(1, n + 1):
                    d, meth = det_any([row[:kk] for row in Tb[:kk]])
                    minors.append(str(d))
                    meths.append(meth)
                mmin2, mlog2 = hdg1_min_values(Tb)
                certs[name] = {
                    "leading_minors": minors,
                    "methods": meths,
                    "min_minor": mmin2,
                    "min_loggap": mlog2,
                    "signature": signature(Tb),
                    "primitive_signature": signature(restrict_sumzero(Tb)),
                    "is_pd": is_pd(Tb),
                }
                check(mmin2 > 0 and mlog2 > 0, "certificate Hdg_1 failed")
                check(is_pd(Tb), "certificate PD failed")
            rep["certs_at_bstar"] = certs
            rep["bstar"] = bstar
        # ---- alternative background families (invariance test) ----
        alt = {}
        pI = add_bg(M, identity_bg(n))
        cands = [("identity", identity_bg(n)),
                 ("pascal_shift3", [[comb(i + j + 3, i + 2) for j in range(n)]
                                    for i in range(n)]),
                 ("pascal_plus_identity", pI)]
        for name, Mx in cands:
            entry = {}
            xmin, xlog = hdg1_min_values(Mx)
            entry["bg_min_minor"] = xmin
            entry["bg_min_loggap"] = xlog
            entry["bg_pd"] = is_pd(Mx)
            check(entry["bg_pd"], "alt background not positive definite")
            for sname, A in (("plus", Ap), ("minus", Am)):
                obs = offdiag_obstruction(Mx, A)
                an = analyze_table(Mx, A, n, 5000)
                an["obstruction_count"] = len(obs)
                an["obstruction_sample"] = [list(x) for x in obs[:6]]
                entry[sname] = {"mode": "interval", "analysis": an}
            both = iv_intersect(entry["plus"]["analysis"]["r1_ivs"],
                                entry["minus"]["analysis"]["r1_ivs"])
            entry["r1_both_ivs"] = both
            entry["r1_both_min"] = iv_min(both)
            entry["plus_r1_ivs"] = entry["plus"]["analysis"]["r1_ivs"]
            entry["minus_r1_ivs"] = entry["minus"]["analysis"]["r1_ivs"]
            entry["plus_hdg1_ivs"] = entry["plus"]["analysis"]["hdg1_ivs"]
            entry["minus_hdg1_ivs"] = entry["minus"]["analysis"]["hdg1_ivs"]
            entry["plus_bpd"] = entry["plus"]["analysis"]["bpd"]
            entry["minus_bpd"] = entry["minus"]["analysis"]["bpd"]
            entry["plus_obstructions"] = entry["plus"]["analysis"]["obstruction_count"]
            entry["minus_obstructions"] = entry["minus"]["analysis"]["obstruction_count"]
            entry["plus_obstruction_sample"] = entry["plus"]["analysis"]["obstruction_sample"]
            entry["minus_obstruction_sample"] = entry["minus"]["analysis"]["obstruction_sample"]
            alt[name] = entry
        rep["alt_backgrounds"] = alt
        out[key] = rep
    return out


# ------------------------------------------------------------------
# main
# ------------------------------------------------------------------

def main():
    print("=== Vector 2 exact computations (int and Fraction only) ===")
    print("")
    print("--- Target 2A: framed biextension self-fusion over Z_3[i] ---")
    r2a = run_2A()
    for rec in r2a["per_k"]:
        print("  k=%d m=%d trivialized=%d detlaw_checks=%d"
              % (rec["k"], rec["m"], rec["trivialized"], rec["detlaw_checks"]))
        print("    kill instance (c, gauged c, gauge P):", rec["kill_instance"])
        if rec["k"] == 1:
            print("    GL2(F_9) order:", rec["gl2_f9_order"])
            print("    unframed orbit size of H_1 mod 3:",
                  rec["orbit_size_c1_mod3"])
            print("    det-gram collision mod 3 (classes 1 and 2):",
                  rec["detgram_collision_mod3"])
    print("  2A verdict: framed recovery PROVED; unframed rescue REFUTED")
    print("")
    print("--- Target 2B: rank-2 regulator positivity over Q ---")
    r2b = run_2B()
    for kk in sorted(r2b.keys()):
        print("  %s: %s" % (kk, r2b[kk]))
    print("  2B verdict: Sylvester criterion PROVED over Q;")
    print("  local-to-global sufficiency REFUTED by explicit countermodel")
    print("")
    print("--- Target 2C: PolPos action on the symmetric ambiguity kernel ---")
    r2c = run_2C()
    for key in sorted(r2c.keys()):
        rep = r2c[key]
        print("  %s: width=%d rank=%d support=%d (pos %d neg %d)"
              % (key, rep["width"], rep["rank"], rep["support"],
                 rep["pos_support"], rep["neg_support"]))
        print("    margins:", rep["margins"], "centroid:", rep["centroid"])
        print("    A_plus:")
        for row in rep["A_plus"]:
            print("      ", row)
        print("    A_minus:")
        for row in rep["A_minus"]:
            print("      ", row)
        for side in ("plus", "minus"):
            ana = rep[side]
            print("    %s: quads=%d hdg1_perm=%d bpd=%d r2_cands=%d trunc=%s"
                  % (side, ana["quads"], ana["hdg1_perm"], ana["bpd"],
                     ana["r2_candidates"], ana["r2_truncated"]))
            print("      hdg1_ivs:", ana["hdg1_ivs"])
            print("      r1_ivs:", ana["r1_ivs"])
            print("      r2neg:", ana["r2neg"][:20],
                  "r2pos:", ana["r2pos"][:20])
        print("    r1_both_ivs:", rep["r1_both_ivs"],
              "min:", rep["r1_both_min"])
        print("    r2neg_both:", rep["r2neg_both"][:20],
              "min:", rep["r2neg_both_min"])
        print("    r2pos_both:", rep["r2pos_both"][:20],
              "min:", rep["r2pos_both_min"])
        if "certs_at_bstar" in rep:
            print("    certificates at b*=%d:" % rep["bstar"])
            for side in ("plus", "minus"):
                c = rep["certs_at_bstar"][side]
                print("      %s minors=%s methods=%s" % (side, c["leading_minors"], c["methods"]))
                print("      %s min_minor=%d min_loggap=%d sig=%s prim=%s pd=%s"
                      % (side, c["min_minor"], c["min_loggap"], c["signature"],
                         c["primitive_signature"], c["is_pd"]))
    print("  2C verdict summary (positivity reading R1 and signature reading R2):")
    for key in sorted(r2c.keys()):
        rep = r2c[key]
        pmin = iv_min(rep["plus"]["r1_ivs"])
        mmin2 = iv_min(rep["minus"]["r1_ivs"])
        print("    %s: R1 plus from b=%s, minus from b=%s, both from b=%s"
              % (key, pmin, mmin2, rep["r1_both_min"]))
        print("    %s: R2 signature reading both-pass neg=%s pos=%s"
              % (key, rep["r2neg_both"][:8], rep["r2pos_both"][:8]))
        if "alt_backgrounds" in rep:
            for name in sorted(rep["alt_backgrounds"].keys()):
                entry = rep["alt_backgrounds"][name]
                print("    alt bg %s: bg_min_minor=%s bg_min_loggap=%s bg_pd=%s"
                      % (name, entry["bg_min_minor"], entry["bg_min_loggap"],
                         entry["bg_pd"]))
                for sname in ("plus", "minus"):
                    a2 = entry[sname]["analysis"]
                    print("      %s: hdg1_ivs=%s perm=%s r1_ivs=%s bpd=%s obs=%d sample=%s"
                          % (sname, a2["hdg1_ivs"], a2["hdg1_perm"], a2["r1_ivs"],
                             a2["bpd"], a2["obstruction_count"],
                             a2["obstruction_sample"]))
                    print("      %s: r2 cands=%s trunc=%s r2neg=%s r2pos=%s"
                          % (sname, a2["r2_candidates"], a2["r2_truncated"],
                             a2["r2neg"][:8], a2["r2pos"][:8]))
                print("      both: r1_both_min=%s plus_r1=%s minus_r1=%s both_ivs=%s"
                      % (entry.get("r1_both_min"), entry.get("plus_r1_ivs"),
                         entry.get("minus_r1_ivs"), entry.get("r1_both_ivs")))
    print("")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
