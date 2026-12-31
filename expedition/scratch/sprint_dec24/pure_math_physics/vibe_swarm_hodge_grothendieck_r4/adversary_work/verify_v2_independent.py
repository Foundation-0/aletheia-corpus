# verify_v2_independent.py
# adversary-oracle: ZERO-SHARED-CODE independent verification of the
# vector2-biext-flags Round 4 drop (vector2_biext_flags.py + VECTOR2_FINDINGS.md).
# Recomputes every headline claim from raw mathematical definitions. No vector2
# code imported or copied. Algorithms deliberately different: CRT-reconstructed
# exact integer determinants over finite primes (they used Bareiss/cofactor),
# Leverrier characteristic polynomials, Sturm root counting for rigorous
# "for all scales b >= B" claims (they used quadratic pass sets + binary search),
# own Z/3^kZ[i] ring, own elliptic curve group law, own LCG.
# Pure stdlib int/Fraction. Zero floats, zero assert, zero true division.
# Run from study root: PYTHONDONTWRITEBYTECODE=1 python3 -I -B adversary_work/verify_v2_independent.py
from fractions import Fraction
import ast
import hashlib
import math

PASS = [0]
FAIL = [0]
LINES = []


def say(s):
    LINES.append(s)
    print(s, flush=True)


def check(name, ok):
    if ok:
        PASS[0] += 1
    else:
        FAIL[0] += 1
        say("FAIL: " + name)


def Q(n, d=1):
    return Fraction(n, d)


def fdiv(a, b):
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


class Lcg:
    def __init__(self, seed):
        self.s = seed & ((1 << 64) - 1)

    def next(self):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return self.s

    def bit(self):
        return (self.next() >> 33) & 1


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        h.update(fh.read())
    return h.hexdigest()


# ---------------------------------------------------------------
# exact linear algebra (independent algorithms)
# ---------------------------------------------------------------
def matmul_int(A, B):
    n = len(A)
    k = len(B)
    m = len(B[0])
    C = [[0] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for t in range(k):
            a = Ai[t]
            if a != 0:
                Bt = B[t]
                for j in range(m):
                    Ci[j] += a * Bt[j]
    return C


def matmul_frac(A, B):
    n = len(A)
    k = len(B)
    m = len(B[0])
    C = [[Fraction(0, 1)] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for t in range(k):
            a = Ai[t]
            if a != 0:
                Bt = B[t]
                for j in range(m):
                    Ci[j] = Ci[j] + a * Bt[j]
    return C


def mat_T(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def det_cof(M):
    # cofactor expansion (cross-check tool for det_int_exact)
    n = len(M)
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    total = Fraction(0, 1)
    for j in range(n):
        minor = [[M[i][k] for k in range(n) if k != j] for i in range(1, n)]
        term = M[0][j] * det_cof(minor)
        if j % 2 == 1:
            term = -term
        total = total + term
    return total


def det_mod(M, p):
    n = len(M)
    A = [[x % p for x in row] for row in M]
    det = 1
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col] % p != 0:
                piv = r
                break
        if piv < 0:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        det = (det * A[col][col]) % p
        inv = pow(A[col][col], p - 2, p)
        for r in range(col + 1, n):
            if A[r][col] % p != 0:
                factor = (A[r][col] * inv) % p
                for c in range(col, n):
                    A[r][c] = (A[r][c] - factor * A[col][c]) % p
    return det % p


_PRIMES = None
_BIGPRIMES = None


def primes_upto(limit):
    global _PRIMES
    if _PRIMES is not None:
        return _PRIMES
    sieve = [True] * (limit + 1)
    sieve[0] = False
    sieve[1] = False
    for i in range(2, int(math.isqrt(limit)) + 1):
        if sieve[i]:
            for j in range(i * i, limit + 1, i):
                sieve[j] = False
    _PRIMES = [i for i in range(limit + 1) if sieve[i]]
    return _PRIMES


def big_primes():
    global _BIGPRIMES
    if _BIGPRIMES is None:
        _BIGPRIMES = [p for p in primes_upto(2000000) if p > 500000]
    return _BIGPRIMES


def det_int_exact(M):
    # exact integer determinant via modular determinants + CRT reconstruction
    n = len(M)
    maxabs = 0
    for row in M:
        for x in row:
            if abs(x) > maxabs:
                maxabs = abs(x)
    if maxabs == 0:
        return 0
    bound = (n ** n) * (maxabs ** n)
    primes = big_primes()
    mods = []
    prod = 1
    for p in primes:
        mods.append((det_mod(M, p), p))
        prod *= p
        if prod > 2 * bound:
            break
    x = 0
    m = 1
    for a, p in mods:
        t = ((a - x) % p) * pow(m % p, p - 2, p) % p
        x += m * t
        m *= p
    half = divmod(m, 2)[0]
    if x > half:
        x -= m
    return x


def charpoly_leverrier_frac(A):
    # char poly det(xI - A) via Leverrier; A entries Fraction.
    # returns coeffs low-degree-first: c[i] = coeff of x^i.
    n = len(A)
    tr = [Fraction(0, 1)] * (n + 1)
    P = [[Fraction(1) if i == j else Fraction(0) for j in range(n)]
         for i in range(n)]
    for k in range(1, n + 1):
        P = matmul_frac(P, A)
        t = Fraction(0, 1)
        for i in range(n):
            t = t + P[i][i]
        tr[k] = t
    c = [Fraction(1, 1)]  # c[k] = coeff of x^(n-k), high-first for now
    for k in range(1, n + 1):
        total = tr[k]
        for i in range(1, k):
            total = total + c[i] * tr[k - i]
        ck = Fraction(-total.numerator, total.denominator * k)
        c.append(ck)
    # convert high-first to low-first
    low = [c[n - i] for i in range(n + 1)]
    return low


# ---------------------------------------------------------------
# polynomials over Fraction, low-degree-first coefficient lists
# ---------------------------------------------------------------
def p_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def p_add(a, b):
    n = max(len(a), len(b))
    out = [Fraction(0, 1)] * n
    for i in range(len(a)):
        out[i] = out[i] + a[i]
    for i in range(len(b)):
        out[i] = out[i] + b[i]
    return p_trim(out)


def p_mul(a, b):
    out = [Fraction(0, 1)] * (len(a) + len(b) - 1)
    for i in range(len(a)):
        if a[i] != 0:
            for j in range(len(b)):
                out[i + j] = out[i + j] + a[i] * b[j]
    return p_trim(out)


def p_scale(a, s):
    return p_trim([x * s for x in a])


def p_deriv(a):
    if len(a) <= 1:
        return [Fraction(0, 1)]
    return p_trim([a[i] * i for i in range(1, len(a))])


def p_eval(a, x):
    acc = Fraction(0, 1)
    for i in range(len(a) - 1, -1, -1):
        acc = acc * x + a[i]
    return acc


def p_divmod(a, b):
    a = p_trim(list(a))
    b = p_trim(list(b))
    if len(b) == 1 and b[0] == 0:
        raise ZeroDivisionError
    q = [Fraction(0, 1)] * max(1, len(a) - len(b) + 1)
    r = list(a)
    while len(r) >= len(b) and not (len(r) == 1 and r[0] == 0):
        d = len(r) - len(b)
        coef = fdiv(r[-1], b[-1])
        q[d] = q[d] + coef
        for i in range(len(b)):
            r[d + i] = r[d + i] - coef * b[i]
        r = p_trim(r)
    return p_trim(q), p_trim(r)


def p_gcd(a, b):
    a = p_trim(list(a))
    b = p_trim(list(b))
    while not (len(b) == 1 and b[0] == 0):
        _, r = p_divmod(a, b)
        a = b
        b = r
    # normalize leading coeff to 1
    if len(a) > 0 and a[-1] != 0:
        a = p_scale(a, fdiv(Fraction(1, 1), a[-1]))
    return a


def sturm_chain(p):
    p = p_trim(list(p))
    if len(p) == 1:
        return [p]
    seq = [p, p_deriv(p)]
    while True:
        _, r = p_divmod(seq[-2], seq[-1])
        r = p_trim([-x for x in r])
        if len(r) == 1 and r[0] == 0:
            break
        seq.append(r)
    return seq


def sign_variations(vals):
    signs = []
    for v in vals:
        if v > 0:
            signs.append(1)
        elif v < 0:
            signs.append(-1)
    cnt = 0
    for i in range(len(signs) - 1):
        if signs[i] != signs[i + 1]:
            cnt += 1
    return cnt


def sturm_V(seq, x):
    return sign_variations([p_eval(g, x) for g in seq])


def sturm_V_posinf(seq):
    return sign_variations([g[-1] for g in seq])


def sturm_V_neginf(seq):
    vals = []
    for g in seq:
        deg = len(g) - 1
        lc = g[-1]
        if deg % 2 == 0:
            vals.append(lc)
        else:
            vals.append(-lc)
    return sign_variations(vals)


def count_roots_open(seq, lo, hi):
    # distinct roots in (lo, hi); requires p(lo) != 0; hi may be None (= inf)
    if hi is None:
        return sturm_V(seq, lo) - sturm_V_posinf(seq)
    return sturm_V(seq, lo) - sturm_V(seq, hi)


def no_roots_from(p, B):
    # True iff p has no real roots in [B, infinity)
    p = p_trim(list(p))
    if len(p) == 1:
        return p[0] != 0
    if p_eval(p, Fraction(B)) == 0:
        return False
    seq = sturm_chain(p)
    return count_roots_open(seq, Fraction(B), None) == 0


def positive_from(p, B):
    # True iff p(b) > 0 for all real b >= B
    p = p_trim(list(p))
    if len(p) == 1:
        return p[0] > 0
    if p[-1] <= 0:
        return False
    if p_eval(p, Fraction(B)) <= 0:
        return False
    return no_roots_from(p, B)


def signature_frac(M):
    # exact signature (pos, neg, zero) of symmetric Fraction matrix,
    # via Leverrier char poly + Sturm with multiplicity (squarefree loop)
    n = len(M)
    p = charpoly_leverrier_frac(M)
    p = p_trim(p)
    # factor out root 0
    z = 0
    while len(p) > 1 and p[0] == 0:
        p = p[1:]
        z += 1
    pos = 0
    neg = 0
    g = p
    while len(g) > 1:
        seq = sturm_chain(g)
        pos += count_roots_open(seq, Fraction(0), None)
        neg += sturm_V_neginf(seq) - sturm_V(seq, Fraction(0))
        g = p_gcd(g, p_deriv(g))
    zero = n - pos - neg
    return (pos, neg, zero)


def poly_from_values(vals):
    # exact polynomial (low-first, Fraction coeffs) through points
    # (0, vals[0]), (1, vals[1]), ... via Newton forward differences
    k = len(vals) - 1
    # finite difference table
    table = [list(vals)]
    for j in range(1, k + 1):
        prev = table[-1]
        table.append([prev[i + 1] - prev[i] for i in range(len(prev) - 1)])
    deltas = [table[j][0] for j in range(k + 1)]
    # p(x) = sum_j deltas[j] * C(x, j), C(x,j) = prod_{i<j}(x-i)/j!
    result = [Fraction(0, 1)]
    for j in range(k + 1):
        if deltas[j] == 0:
            continue
        binom = [Fraction(1, 1)]
        for i in range(j):
            binom = p_mul(binom, [Fraction(-i), Fraction(1)])
        binom = p_scale(binom, Fraction(1, math.factorial(j)))
        term = p_scale(binom, Fraction(deltas[j]))
        result = p_add(result, term)
    return p_trim(result)


def leading_minor_polys(M, A):
    # polys in b of the leading principal minors of b*M + A (integer entries)
    n = len(M)
    polys = []
    for k in range(1, n + 1):
        vals = []
        for b in range(k + 1):
            Mk = [[b * M[i][j] + A[i][j] for j in range(k)] for i in range(k)]
            vals.append(det_int_exact(Mk))
        polys.append(poly_from_values(vals))
    return polys


def primitive_basis(n):
    # own basis of the sum-zero hyperplane: columns e_i - e_{i+1}
    B = [[0] * (n - 1) for _ in range(n)]
    for i in range(n - 1):
        B[i][i] = 1
        B[i + 1][i] = -1
    return B


def primitive_minor_polys(M, A):
    n = len(M)
    B = primitive_basis(n)
    Bt = mat_T(B)
    # S(b) = B^T (bM + A) B ; entries linear in b with integer coeffs
    BtM = matmul_int(Bt, M)
    BtA = matmul_int(Bt, A)
    S_M = matmul_int(BtM, B)
    S_A = matmul_int(BtA, B)
    m = n - 1
    polys = []
    for k in range(1, m + 1):
        vals = []
        for b in range(k + 1):
            Sk = [[b * S_M[i][j] + S_A[i][j] for j in range(k)]
                  for i in range(k)]
            vals.append(det_int_exact(Sk))
        polys.append(poly_from_values(vals))
    return polys, S_M, S_A


# ---------------------------------------------------------------
# Section 0: integrity
# ---------------------------------------------------------------
def section_integrity():
    say("== Section 0: artifact integrity ==")
    posted = {
        # lead-designated FROZEN canonical digests (board seq 37/40/41)
        "vector2_biext_flags.py":
            "5f79fb3da98ef92ad58f44d2a0f233e8661a4a7bb5f359c48e3bfe95b954fb43",
        "VECTOR2_FINDINGS.md":
            "0ce08b10d5279a2551266950d51b8ca28fab30fccc91f9745f176232d65f8bea",
    }
    for path, dig in posted.items():
        actual = sha256_file(path)
        check("sha256 " + path, actual == dig)
        say("  " + path + " match=" + str(actual == dig))


# ---------------------------------------------------------------
# Section 1: Target 2A - Z/3^kZ[i] framed vs unframed
# ---------------------------------------------------------------
def r_add(m, x, y):
    return ((x[0] + y[0]) % m, (x[1] + y[1]) % m)


def r_sub(m, x, y):
    return ((x[0] - y[0]) % m, (x[1] - y[1]) % m)


def r_mul(m, x, y):
    return ((x[0] * y[0] - x[1] * y[1]) % m, (x[0] * y[1] + x[1] * y[0]) % m)


def r_sigma(m, x):
    return (x[0] % m, (-x[1]) % m)


def r_norm(m, x):
    return (x[0] * x[0] + x[1] * x[1]) % m


def r_trace(m, x):
    return (2 * x[0]) % m


def r_smul(m, s, x):
    # real scalar s (int mod m) times ring element x
    return ((s * x[0]) % m, (s * x[1]) % m)


def r_all(m):
    return [(a, b) for a in range(m) for b in range(m)]


def r_is_unit(m, x):
    return math.gcd(x[0] * x[0] + x[1] * x[1], m) == 1


def r_inv(m, x):
    nrm = r_norm(m, x)
    ni = pow(nrm, -1, m)
    s = r_sigma(m, x)
    return (s[0] * ni % m, s[1] * ni % m)


def v3int(n, cap):
    if n == 0:
        return cap
    v = 0
    while n % 3 == 0:
        n = divmod(n, 3)[0]
        v += 1
    return v


def m2_mul(m, A, B):
    return [[r_add(m, r_mul(m, A[i][0], B[0][j]),
                  r_mul(m, A[i][1], B[1][j])) for j in range(2)]
            for i in range(2)]


def m2_T(A):
    return [[A[0][0], A[1][0]], [A[0][1], A[1][1]]]


def m2_sigma(m, A):
    return [[r_sigma(m, A[i][j]) for j in range(2)] for i in range(2)]


def m2_det(m, A):
    return r_sub(m, r_mul(m, A[0][0], A[1][1]), r_mul(m, A[0][1], A[1][0]))


def m2_is_gl(m, A):
    return r_is_unit(m, m2_det(m, A))


def H_of_c(m, c):
    return [[(0, 0), c], [r_sigma(m, c), (0, 0)]]


def h_pair(m, c, x, y):
    # raw definition: h_c(x,y) = c*x1*sigma(y2) + sigma(c)*x2*sigma(y1)
    t1 = r_mul(m, c, r_mul(m, x[0], r_sigma(m, y[1])))
    t2 = r_mul(m, r_sigma(m, c), r_mul(m, x[1], r_sigma(m, y[0])))
    return r_add(m, t1, t2)


def F_selfusion(m, c, z):
    return r_trace(m, h_pair(m, c, z, z))


def gram_framed(m, c):
    # framed Gram G_ij = Tr(h_c(e_i, e_j)); traces are real, kept as ints mod m
    e1 = ((1, 0), (0, 0))
    e2 = ((0, 0), (1, 0))
    es = [e1, e2]
    G = [[r_trace(m, h_pair(m, c, es[i], es[j])) for j in range(2)]
         for i in range(2)]
    return G


def gauge_H(m, P, H):
    return m2_mul(m, m2_mul(m, m2_T(P), H), m2_sigma(m, P))


def section_2A():
    say("== Section 1: Target 2A (Z/3^kZ[i], k=1..4; k=4 is adversary extension) ==")
    rng = Lcg(31337)
    for k in (1, 2, 3, 4):
        m = 3 ** k
        tag = "k=" + str(k)
        rel = r_all(m)
        # (sigma - 1) image is exactly the imaginary line
        img = set()
        for r in rel:
            img.add(r_sub(m, r_sigma(m, r), r))
        imag = set((0, b) for b in range(m))
        check(tag + ": (sigma-1)R = imaginary line", img == imag)
        # quotient via real part
        ok = True
        for r in rel:
            if r_sub(m, r_sigma(m, r), r)[0] % m != 0:
                ok = False
        check(tag + ": coboundaries have zero real part", ok)
        inv2 = pow(2, -1, m)
        # framed gram from raw h definition; recovery of [c] = Re(c)
        ok = True
        for c in rel:
            G = gram_framed(m, c)
            a = c[0] % m
            if not (G[0][0] == 0 and G[1][1] == 0
                    and G[0][1] == (2 * a) % m
                    and G[1][0] == (2 * a) % m):
                ok = False
            if (G[0][1] * inv2) % m != a:
                ok = False
        check(tag + ": framed Gram = [[0,2Re(c)],[2Re(c),0]] and [c]=G01/2", ok)
        # well-definedness on cocycle classes
        if m <= 81:
            csample = rel
            rsample = rel
        else:
            csample = rel[:400]
            rsample = rel[:60]
        ok = True
        for c in csample:
            Gc = gram_framed(m, c)
            for r in rsample:
                c2 = r_add(m, c, r_sub(m, r_sigma(m, r), r))
                if gram_framed(m, c2) != Gc:
                    ok = False
        check(tag + ": framed Gram well-defined on classes", ok)
        # polarization identity on samples
        zs = [((1, 0), (0, 0)), ((0, 1), (1, 0)), ((2, 1), (1, 2)),
              ((1, 1), (2, 2)), ((0, 2), (2, 0))]
        csample2 = rel[:9]
        ok = True
        for c in csample2:
            for z in zs:
                for w in zs:
                    zw = (r_add(m, z[0], w[0]), r_add(m, z[1], w[1]))
                    fz = F_selfusion(m, c, z)
                    fw = F_selfusion(m, c, w)
                    fzw = F_selfusion(m, c, zw)
                    bz = r_trace(m, h_pair(m, c, z, w))
                    if fzw != (fz + fw + 2 * bz) % m:
                        ok = False
                    pol = (fzw - fz - fw) % m
                    if (pol * inv2) % m != bz:
                        ok = False
        check(tag + ": self-fusion quadratic + polarization identities", ok)
        # kill gate: diagonal gauge trivializes every nonzero cocycle
        triv = 0
        ok = True
        kill = None
        for c in rel:
            if c == (0, 0):
                continue
            v = min(v3int(c[0], k), v3int(c[1], k))
            if v >= k:
                ok = False
                continue
            p3 = 3 ** v
            u0 = (divmod(c[0], p3)[0] % m, divmod(c[1], p3)[0] % m)
            if not r_is_unit(m, u0):
                ok = False
            w = r_mul(m, (0, 1), r_sigma(m, u0))
            if not r_is_unit(m, w):
                ok = False
            cp = r_mul(m, c, w)
            if cp[0] % m != 0 or cp == (0, 0):
                ok = False
            P = (((1, 0), (0, 0)), ((0, 0), r_sigma(m, w)))
            if not m2_is_gl(m, P):
                ok = False
            if gauge_H(m, P, H_of_c(m, c)) != H_of_c(m, cp):
                ok = False
            # gauged class is 0: cp in (sigma-1)R
            if cp not in img:
                ok = False
            # valuation of det preserved
            if v3int(r_norm(m, cp), 2 * k) != v3int(r_norm(m, c), 2 * k):
                ok = False
            triv += 1
            if c == (1, 0):
                kill = (c, cp, P)
        check(tag + ": diagonal gauge trivializes all " + str(triv) +
              " nonzero cocycles (class 0, det valuation preserved)", ok)
        check(tag + ": trivialized count = m^2-1 = " + str(m * m - 1),
              triv == m * m - 1)
        if kill is not None:
            c, cp, P = kill
            check(tag + ": kill instance c=1 -> c'=i via P=diag(1,-i)",
                  cp == (0, 1) and P[1][1] == r_sigma(m, (0, 1)))
        # determinant gauge law
        if k == 1:
            gl = []
            for a in r_all(m):
                for b in r_all(m):
                    for cc in r_all(m):
                        for d in r_all(m):
                            P = ((a, b), (cc, d))
                            if m2_is_gl(m, P):
                                gl.append(P)
            check("k=1: |GL_2(F_9)| = 5760", len(gl) == 5760)
            ok = True
            orb = set()
            H1 = H_of_c(m, (1, 0))
            for P in gl:
                Hg = gauge_H(m, P, H1)
                orb.add(tuple(tuple(row) for row in Hg))
                lhs = m2_det(m, Hg)
                rhs = r_smul(m, r_norm(m, m2_det(m, P)), m2_det(m, H1))
                if lhs != rhs:
                    ok = False
            check("k=1: det gauge law on all 5760 gauges", ok)
            check("k=1: orbit of H_1 has 60 elements", len(orb) == 60)
            Hi = tuple(tuple(row) for row in H_of_c(m, (0, 1)))
            check("k=1: orbit contains H_i", Hi in orb)
            ok = True
            for Mx in orb:
                if m2_sigma(m, Mx) != m2_T(Mx):
                    ok = False
                if not r_is_unit(m, m2_det(m, Mx)):
                    ok = False
            check("k=1: orbit members sigma-hermitian and nondegenerate", ok)
            say("  k=1 orbit size = " + str(len(orb)))
        else:
            ok = True
            cnt = 0
            for _ in range(300):
                P = tuple(tuple(rel[rng.next() % (m * m)]
                                for _ in range(2)) for _ in range(2))
                if not m2_is_gl(m, P):
                    continue
                for _ in range(20):
                    c = rel[rng.next() % (m * m)]
                    H = H_of_c(m, c)
                    lhs = m2_det(m, gauge_H(m, P, H))
                    rhs = r_smul(m, r_norm(m, m2_det(m, P)), m2_det(m, H))
                    if lhs != rhs:
                        ok = False
                cnt += 1
            check(tag + ": det gauge law on " + str(cnt) + " sampled gauges",
                  ok and cnt > 100)
        # det of framed gram = -4[c]^2; collision of classes 1,2 mod 3
        if k == 1:
            g1 = gram_framed(m, (1, 0))
            g2 = gram_framed(m, (2, 0))
            d1 = (g1[0][0] * g1[1][1] - g1[0][1] * g1[1][0]) % m
            d2 = (g2[0][0] * g2[1][1] - g2[0][1] * g2[1][0]) % m
            check("k=1: det Gram classes 1,2 collide mod 3", d1 == d2)
            check("k=1: framed Grams of classes 1,2 differ", g1 != g2)
            check("k=1: det Gram = -4[c]^2", d1 == (-4) % m)
        # tau = Tr(h(e1,e2)) = 2[c] determines the class
        ok = True
        seen = {}
        for c in rel:
            e1 = ((1, 0), (0, 0))
            e2 = ((0, 0), (1, 0))
            tau = r_trace(m, h_pair(m, c, e1, e2))
            if tau != (2 * c[0]) % m:
                ok = False
            key = tau
            if key in seen and seen[key] != c[0] % m:
                ok = False
            seen[key] = c[0] % m
        check(tag + ": tau = 2[c] determines [c] exactly", ok)
        # framed gram separates classes merged by unframed gauge
        check(tag + ": framed Gram separates c=1 from c=i",
              gram_framed(m, (1, 0)) != gram_framed(m, (0, 1)))


# ---------------------------------------------------------------
# Section 2: Target 2B - rank two regulator positivity over Q
# ---------------------------------------------------------------
def fmat_mul(A, B):
    return matmul_frac(A, B)


def fmat_T(A):
    return mat_T(A)


def fmat_scale(A, s):
    return [[x * s for x in row] for row in A]


def fmat_eq(A, B):
    return all(A[i][j] == B[i][j] for i in range(len(A))
               for j in range(len(A[0])))


def det2(M):
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


def is_pd2(M):
    return M[0][0] > 0 and det2(M) > 0


def rational_eigs_2x2(phi):
    # exact rational eigenvalues of integer 2x2 via char poly discriminant
    t = phi[0][0] + phi[1][1]
    d = phi[0][0] * phi[1][1] - phi[0][1] * phi[1][0]
    disc = t * t - 4 * d
    if disc < 0:
        return []
    s = math.isqrt(disc)
    if s * s != disc:
        return []
    out = []
    for sgn in (1, -1):
        num = t + sgn * s
        if num % 2 == 0:
            out.append(Fraction(divmod(num, 2)[0]))
        else:
            out.append(Fraction(num, 2))
    return out


def similitude_q(phi, Qm):
    # returns q with phi^T Q phi = q Q, or None
    M = fmat_mul(fmat_T(phi), fmat_mul(Qm, phi))
    q = None
    for i in range(2):
        for j in range(2):
            if Qm[i][j] != 0:
                q = fdiv(M[i][j], Qm[i][j])
                break
        if q is not None:
            break
    if q is None:
        return None
    if fmat_eq(M, fmat_scale(Qm, q)):
        return q
    return None


def curve_on(P, a1, a2, a3, a4, a6):
    if P is None:
        return True
    x, y = P
    lhs = y * y + a1 * x * y + a3 * y
    rhs = x * x * x + a2 * x * x + a4 * x + a6
    return lhs == rhs


def curve_neg(P, a1, a3):
    if P is None:
        return None
    x, y = P
    return (x, -y - a1 * x - a3)


def curve_add(P, Qp, a1, a2, a3, a4, a6):
    if P is None:
        return Qp
    if Qp is None:
        return P
    x1, y1 = P
    x2, y2 = Qp
    if x1 == x2 and (y1 + y2 + a1 * x1 + a3) == 0:
        return None
    if x1 != x2:
        lam = fdiv(y2 - y1, x2 - x1)
        nu = fdiv(y1 * x2 - y2 * x1, x2 - x1)
        x3 = lam * lam + a1 * lam - a2 - x1 - x2
    else:
        lam = fdiv(3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1,
                   2 * y1 + a1 * x1 + a3)
        nu = fdiv(-x1 * x1 * x1 + a4 * x1 + 2 * a6 - a3 * y1,
                  2 * y1 + a1 * x1 + a3)
        x3 = lam * lam + a1 * lam - a2 - 2 * x1
    y3 = -(lam + a1) * x3 - nu - a3
    return (x3, y3)


def curve_mul(n, P, a1, a2, a3, a4, a6):
    if n < 0:
        return curve_mul(-n, curve_neg(P, a1, a3), a1, a2, a3, a4, a6)
    R = None
    Qp = P
    while n > 0:
        if n % 2 == 1:
            R = curve_add(R, Qp, a1, a2, a3, a4, a6)
        Qp = curve_add(Qp, Qp, a1, a2, a3, a4, a6)
        n = divmod(n, 2)[0]
    return R


def section_2B():
    say("== Section 2: Target 2B (rank two regulator positivity over Q) ==")
    # Sylvester N&S on all 343 symmetric integer matrices, entries in [-3,3]
    cnt = 0
    ok = True
    for a in range(-3, 4):
        for b in range(-3, 4):
            for c in range(-3, 4):
                G = [[Q(a), Q(b)], [Q(b), Q(c)]]
                m1 = (a > 0) and (det2(G) > 0)
                m2 = signature_frac(G) == (2, 0, 0)
                if a > 0:
                    m3 = (Q(c) - fdiv(Q(b * b), Q(a))) > 0
                else:
                    m3 = False
                if not (m1 == m2 and m1 == m3):
                    ok = False
                cnt += 1
    check("Sylvester 3 methods agree on all " + str(cnt) + " cases",
          ok and cnt == 343)
    # completing the square identity on own rational samples
    ok = True
    rng = Lcg(555)
    for _ in range(50):
        a = rng.next() % 7 - 3
        b = rng.next() % 7 - 3
        c = rng.next() % 7 - 3
        x = Q(rng.next() % 11 - 5, 1 + rng.next() % 3)
        y = Q(rng.next() % 11 - 5, 1 + rng.next() % 3)
        if a == 0:
            continue
        lhs = Q(a) * x * x + 2 * Q(b) * x * y + Q(c) * y * y
        rhs = (Q(a) * (x + fdiv(Q(b), Q(a)) * y) ** 2
               + fdiv(Q(a * c - b * b), Q(a)) * y * y)
        if lhs != rhs:
            ok = False
    check("completing-the-square identity on 50 rational samples", ok)
    # purity bridge on OWN search box
    rng = Lcg(9091)
    bridge = 0
    ok = True
    Qs = []
    for a in range(-2, 3):
        for b in range(-2, 3):
            for c in range(-2, 3):
                M = [[Q(a), Q(b)], [Q(b), Q(c)]]
                if is_pd2(M):
                    Qs.append(M)
    for Qm in Qs:
        for _ in range(400):
            phi = [[Q(rng.next() % 7 - 3), Q(rng.next() % 7 - 3)],
                   [Q(rng.next() % 7 - 3), Q(rng.next() % 7 - 3)]]
            q = similitude_q(phi, Qm)
            if q is None or q <= 0:
                continue
            for lam in rational_eigs_2x2([[int(phi[0][0]), int(phi[0][1])],
                                          [int(phi[1][0]), int(phi[1][1])]]):
                if lam * lam != q:
                    ok = False
            bridge += 1
    check("purity bridge on own box: " + str(bridge) +
          " similitude pairs, all rational eigenvalues satisfy lam^2=q",
          ok and bridge > 50)
    say("  own-box bridge cases = " + str(bridge) + " (theirs: 108)")
    # main countermodel (all local conditions, det G < 0)
    Qm = [[Q(2), Q(1)], [Q(1), Q(2)]]
    CF = [[Q(3), Q(1)], [Q(1), Q(3)]]
    phi = [[Q(0), Q(2)], [Q(2), Q(0)]]
    G = [[Q(1), Q(2)], [Q(2), Q(1)]]
    q = Q(4)
    qG = Q(4)
    check("countermodel: Q, C_F positive definite",
          is_pd2(Qm) and is_pd2(CF))
    check("countermodel: phi commutes with C_F",
          fmat_eq(fmat_mul(phi, CF), fmat_mul(CF, phi)))
    check("countermodel: phi^T Q phi = 4Q",
          fmat_eq(fmat_mul(fmat_T(phi), fmat_mul(Qm, phi)),
                  fmat_scale(Qm, q)))
    check("countermodel: phi^T G phi = 4G",
          fmat_eq(fmat_mul(fmat_T(phi), fmat_mul(G, phi)),
                  fmat_scale(G, qG)))
    check("countermodel: block signs positive", G[0][0] > 0 and G[1][1] > 0)
    check("countermodel: det G = -3 < 0", det2(G) == Q(-3))
    check("countermodel: signature (1,1,0)", signature_frac(G) == (1, 1, 0))
    lams = rational_eigs_2x2([[0, 2], [2, 0]])
    check("countermodel: eigenvalues +/-2, squares = q",
          sorted(lams) == [Q(-2), Q(2)] and all(l * l == q for l in lams))
    # minimal countermodel: OWN exhaustive search over integer boxes
    # stage 1: map each phi (entries in [-2,2]) to PD polarizations Q
    # (entries in [-2,2]) with positive similitude factor
    pdS = []
    for a in range(-2, 3):
        for b in range(-2, 3):
            for c in range(-2, 3):
                M = [[Q(a), Q(b)], [Q(b), Q(c)]]
                if is_pd2(M):
                    pdS.append(((a, b, c), M))
    phiQ = {}
    for p11 in range(-2, 3):
        for p12 in range(-2, 3):
            for p21 in range(-2, 3):
                for p22 in range(-2, 3):
                    phiI = ((p11, p12), (p21, p22))
                    phi = [[Q(p11), Q(p12)], [Q(p21), Q(p22)]]
                    lst = []
                    for (abc, Qm2) in pdS:
                        q = similitude_q(phi, Qm2)
                        if q is not None and q > 0:
                            lst.append((abc, q))
                    if lst:
                        phiQ[phiI] = (phi, lst)
    # stage 2: for each candidate regulator Gram G (det < 0, positive
    # diagonal, entries in [-3,3]) and each phi, check regulator coupling
    best = None
    bestdata = None
    for g11 in range(1, 4):
        for g12 in range(-3, 4):
            for g22 in range(1, 4):
                G = [[Q(g11), Q(g12)], [Q(g12), Q(g22)]]
                dG = det2(G)
                if dG >= 0:
                    continue
                if best is not None and dG <= best:
                    continue
                for phiI, (phi, lst) in phiQ.items():
                    qG = similitude_q(phi, G)
                    if qG is None or qG <= 1:
                        continue
                    best = dG
                    bestdata = ((g11, g12, g22), phiI, lst[0], qG)
    say("  own minimal search over boxes (q>1 required): max det G < 0 = " +
        str(best) + " (i.e. minimal |det G|)")
    if bestdata:
        say("  realized by G=" + str(bestdata[0]) + " phi=" +
            str(bestdata[1]) + " Q=" + str(bestdata[2][0]) +
            " q=" + str(bestdata[2][1]) + " q_G=" + str(bestdata[3]))
    check("own search: minimal |det G| = 2 (det=-1 not achievable in box, q>1)",
          best == Q(-2))
    check("their minimal G=[[1,-2],[-2,2]] has det -2 and positive diagonal",
          det2([[Q(1), Q(-2)], [Q(-2), Q(2)]]) == Q(-2))
    # verify their claimed minimal datum phi=[[0,-2],[-1,0]], q=q_G=2
    phiM = [[Q(0), Q(-2)], [Q(-1), Q(0)]]
    Gm = [[Q(1), Q(-2)], [Q(-2), Q(2)]]
    qG2 = similitude_q(phiM, Gm)
    check("minimal datum: phi^T G phi = 2G", qG2 == Q(2))
    # find Q PD with phi^T Q phi = 2Q ourselves: Q=[[a,b],[b,2a]] family
    foundQ = None
    for a in range(1, 5):
        for b in range(-3, 4):
            Qm2 = [[Q(a), Q(b)], [Q(b), Q(2 * a)]]
            if is_pd2(Qm2) and similitude_q(phiM, Qm2) == Q(2):
                foundQ = (a, b)
                break
        if foundQ:
            break
    check("own search finds PD polarization for minimal datum (Q=[[a,b],[b,2a]])",
          foundQ is not None)
    if foundQ:
        say("  minimal datum polarization Q = [[" + str(foundQ[0]) + "," +
            str(foundQ[1]) + "],[" + str(foundQ[1]) + "," +
            str(2 * foundQ[0]) + "]]")
    # commuting PD C_F for minimal datum: C_F = pI works
    CFm = [[Q(3), Q(0)], [Q(0), Q(3)]]
    check("minimal datum: C_F = 3I commutes and is PD",
          fmat_eq(fmat_mul(phiM, CFm), fmat_mul(CFm, phiM)) and is_pd2(CFm))
    # curve 389 from raw coefficients
    a1, a2, a3, a4, a6 = Q(0), Q(1), Q(1), Q(-2), Q(0)
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = (a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3
          - a4 * a4)
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 * b2 * b2 + 36 * b2 * b4 - 216 * b6
    Delta = (-b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6
             + 9 * b2 * b4 * b6)
    check("curve 389: c4 = 112", c4 == Q(112))
    check("curve 389: c6 = -856", c6 == Q(-856))
    check("curve 389: Delta = 389", Delta == Q(389))
    check("curve 389: j = 1404928/389", fdiv(c4 ** 3, Delta) == Q(1404928, 389))
    P = (Q(0), Q(0))
    Qp = (Q(1), Q(0))
    check("curve 389: P=(0,0), Q=(1,0) on curve",
          curve_on(P, a1, a2, a3, a4, a6) and curve_on(Qp, a1, a2, a3, a4, a6))
    check("curve 389: 2P = (3,5)",
          curve_mul(2, P, a1, a2, a3, a4, a6) == (Q(3), Q(5)))
    check("curve 389: 2Q = (6,-16)",
          curve_mul(2, Qp, a1, a2, a3, a4, a6) == (Q(6), Q(-16)))
    check("curve 389: P+Q = (-2,-1)",
          curve_add(P, Qp, a1, a2, a3, a4, a6) == (Q(-2), Q(-1)))
    check("curve 389: P-Q = (-1,-2)",
          curve_add(P, curve_neg(Qp, a1, a3), a1, a2, a3, a4, a6)
          == (Q(-1), Q(-2)))
    # group law sanity: associativity samples + on-curve closure
    rng = Lcg(389)
    ok = True
    pts = [P, Qp, curve_mul(2, P, a1, a2, a3, a4, a6),
           curve_mul(3, Qp, a1, a2, a3, a4, a6)]
    for _ in range(30):
        A = pts[rng.next() % len(pts)]
        B = pts[rng.next() % len(pts)]
        C = pts[rng.next() % len(pts)]
        lhs = curve_add(curve_add(A, B, a1, a2, a3, a4, a6), C,
                        a1, a2, a3, a4, a6)
        rhs = curve_add(A, curve_add(B, C, a1, a2, a3, a4, a6),
                        a1, a2, a3, a4, a6)
        if lhs != rhs:
            ok = False
        for R in (curve_add(A, B, a1, a2, a3, a4, a6), lhs):
            if not curve_on(R, a1, a2, a3, a4, a6):
                ok = False
    check("curve 389: associativity + closure on 30 samples", ok)
    # distinct points nP + mQ, |n|,|m| <= 6
    seen = {}
    collisions = 0
    for n in range(-6, 7):
        for m in range(-6, 7):
            R = curve_add(curve_mul(n, P, a1, a2, a3, a4, a6),
                          curve_mul(m, Qp, a1, a2, a3, a4, a6),
                          a1, a2, a3, a4, a6)
            key = R
            if key in seen and seen[key] != (n, m):
                collisions += 1
            seen[key] = (n, m)
    say("  distinct points in box |n|,|m|<=6: " + str(len(seen)) +
        " (incl. O), collisions: " + str(collisions))
    check("curve 389: 169 box points give 169 distinct (168 affine + O)",
          len(seen) == 169 and collisions == 0)


# ---------------------------------------------------------------
# Section 3: Target 2C - PolPos on the symmetric two-flag kernel
# ---------------------------------------------------------------
def tp_mul(P, Qp):
    out = {}
    for (i, j), a in P.items():
        if a == 0:
            continue
        for (k, l), b in Qp.items():
            if b == 0:
                continue
            key = (i + k, j + l)
            out[key] = out.get(key, 0) + a * b
    return {k: v for k, v in out.items() if v != 0}


def tp_one():
    return {(0, 0): 1}


def tp_sub_x(a, b):
    # (1 - x^a y^b)
    return {(0, 0): 1, (a, b): -1}


def build_G(S):
    G = tp_one()
    for f in [tp_sub_x(1, 0), tp_sub_x(0, 1), tp_sub_x(1, 1)]:
        G = tp_mul(G, f)
    # (y - x)^2 = (x - y)^2
    ym_x = {(0, 1): 1, (1, 0): -1}
    G = tp_mul(G, tp_mul(ym_x, ym_x))
    for s in S:
        G = tp_mul(G, tp_sub_x(s, 1))
        G = tp_mul(G, tp_sub_x(1, s))
    return G


def table_of(G):
    if not G:
        return []
    w = max(max(i, j) for (i, j) in G)
    T = [[0] * (w + 1) for _ in range(w + 1)]
    for (i, j), v in G.items():
        T[i][j] = v
    return T


def split_pm(T):
    n = len(T)
    Ap = [[max(T[i][j], 0) for j in range(n)] for i in range(n)]
    Am = [[max(-T[i][j], 0) for j in range(n)] for i in range(n)]
    return Ap, Am


def row_sums(T):
    return [sum(row) for row in T]


def col_sums(T):
    n = len(T)
    return [sum(T[i][j] for i in range(n)) for j in range(n)]


def mass(T):
    return sum(sum(row) for row in T)


def centroid(T):
    n = len(T)
    mt = mass(T)
    mi = sum(i * T[i][j] for i in range(n) for j in range(n))
    mj = sum(j * T[i][j] for i in range(n) for j in range(n))
    return (Fraction(mi, mt), Fraction(mj, mt))


def line_sums(T, a, b):
    out = {}
    n = len(T)
    for i in range(n):
        for j in range(n):
            e = b * i - a * j
            out[e] = out.get(e, 0) + T[i][j]
    return out


def pascal_bg(n):
    return [[math.comb(i + j + 2, i + 1) for j in range(n)] for i in range(n)]


def hdg1_quad_polys(M, A):
    # all Hdg_1 inequalities of bM + A as polys in b (low-first)
    n = len(M)
    polys = []
    for i in range(n):
        for k in range(i + 1, n):
            for j in range(n):
                for l in range(j + 1, n):
                    al = M[i][j] * M[k][l] - M[i][l] * M[k][j]
                    be = (M[i][j] * A[k][l] + A[i][j] * M[k][l]
                          - M[i][l] * A[k][j] - A[i][l] * M[k][j])
                    ga = A[i][j] * A[k][l] - A[i][l] * A[k][j]
                    polys.append([Q(ga), Q(be), Q(al)])
    for i in range(n):
        for j in range(1, n - 1):
            al = M[i][j] * M[i][j] - M[i][j - 1] * M[i][j + 1]
            be = (2 * M[i][j] * A[i][j] - M[i][j - 1] * A[i][j + 1]
                  - M[i][j + 1] * A[i][j - 1])
            ga = A[i][j] * A[i][j] - A[i][j - 1] * A[i][j + 1]
            polys.append([Q(ga), Q(be), Q(al)])
    for j in range(n):
        for i in range(1, n - 1):
            al = M[i][j] * M[i][j] - M[i - 1][j] * M[i + 1][j]
            be = (2 * M[i][j] * A[i][j] - M[i - 1][j] * A[i + 1][j]
                  - M[i + 1][j] * A[i - 1][j])
            ga = A[i][j] * A[i][j] - A[i - 1][j] * A[i + 1][j]
            polys.append([Q(ga), Q(be), Q(al)])
    return polys


def hdg1_min_values(T):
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


def table_at(M, A, b):
    n = len(M)
    return [[b * M[i][j] + A[i][j] for j in range(n)] for i in range(n)]


def r1_passes(polys, b):
    for p in polys:
        if p_eval(p, Fraction(b)) <= 0:
            return False
    return True


def section_2C():
    say("== Section 3: Target 2C (PolPos on symmetric two-flag kernel) ==")
    # posted tables from VECTOR2_FINDINGS.md (data for comparison)
    posted = {
        ("empty", "p"): [[0, 0, 1, 0, 0], [0, 0, 1, 0, 1], [1, 1, 0, 0, 0],
                         [0, 0, 0, 2, 0], [0, 1, 0, 0, 0]],
        ("empty", "m"): [[0, 0, 0, 1, 0], [0, 2, 0, 0, 0], [0, 0, 0, 1, 1],
                         [1, 0, 1, 0, 0], [0, 0, 1, 0, 0]],
        ("s2", "p"): [[0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 1, 0, 0],
                      [1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0],
                      [0, 0, 0, 0, 0, 0, 0, 1], [0, 1, 0, 1, 0, 0, 0, 0],
                      [0, 0, 0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 1, 0, 0, 0]],
        ("s2", "m"): [[0, 0, 0, 1, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 0, 0],
                      [0, 0, 0, 0, 1, 0, 1, 0], [1, 0, 0, 0, 0, 0, 0, 0],
                      [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1],
                      [0, 0, 1, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]],
    }
    cases = [("empty", [], 4, 8, 14, (1, 2, 2, 2, 1), (Q(2), Q(2)), 7, 4,
              70, 10, 70, 100),
             ("s2", [2], 7, 12, 22, (1, 2, 2, 1, 1, 2, 2, 1),
              (Q(7, 2), Q(7, 2)), 7, 8, 524, 101, 524, 600)]
    for (name, S, width, rank, support, margins, cent, h1p, h1m,
         r1p, r1m, bstar, bscan) in cases:
        tag = name
        G = build_G(S)
        T = table_of(G)
        n = len(T)
        check(tag + ": width = " + str(width), n == width + 1)
        Ap, Am = split_pm(T)
        check(tag + ": A+ matches posted table", Ap == posted[(name, "p")])
        check(tag + ": A- matches posted table", Am == posted[(name, "m")])
        check(tag + ": A+ != A-", Ap != Am)
        check(tag + ": positive mass (rank) = " + str(rank), mass(Ap) == rank)
        check(tag + ": total mass A- = rank", mass(Am) == rank)
        supp = sum(1 for i in range(n) for j in range(n) if T[i][j] != 0)
        check(tag + ": support = " + str(support), supp == support)
        suppP = sum(1 for i in range(n) for j in range(n) if Ap[i][j] != 0)
        suppM = sum(1 for i in range(n) for j in range(n) if Am[i][j] != 0)
        check(tag + ": support split " + str(suppP) + "+" + str(suppM),
              suppP + suppM == support)
        # symmetry under x<->y swap
        ok = all(T[i][j] == T[j][i] for i in range(n) for j in range(n))
        check(tag + ": kernel symmetric under swap", ok)
        # margins, centroids, line sums
        check(tag + ": common row margins " + str(margins),
              tuple(row_sums(Ap)) == margins and tuple(row_sums(Am)) == margins)
        check(tag + ": common col margins",
              tuple(col_sums(Ap)) == margins and tuple(col_sums(Am)) == margins)
        check(tag + ": centroid " + str(cent),
              centroid(Ap) == cent and centroid(Am) == cent)
        dirs = [(1, 0), (0, 1), (1, 1), (1, -1)] + \
               ([(S[0], 1), (1, S[0])] if S else [])
        ok = True
        for (a, b) in dirs:
            if line_sums(Ap, a, b) != line_sums(Am, a, b):
                ok = False
            # kernel line sums vanish
            if any(v != 0 for v in line_sums(T, a, b).values()):
                ok = False
        check(tag + ": identical line sums in kernel directions "
              + str(dirs) + " and kernel vanishing", ok)
        # background M
        M = pascal_bg(n)
        mm, ml = hdg1_min_values(M)
        check(tag + ": background M strictly Hdg_1", mm > 0 and ml > 0)
        Mf = [[Q(x) for x in row] for row in M]
        check(tag + ": background M PD with signature (n,0,0)",
              signature_frac(Mf) == (n, 0, 0))
        # Hdg_1 thresholds via quadratic polys + Sturm + direct scan
        for (A, thr, lbl) in ((Ap, h1p, "A+"), (Am, h1m, "A-")):
            quads = hdg1_quad_polys(M, A)
            check(tag + " " + lbl + ": quad count", len(quads) ==
                  (130 if n == 5 else 880))
            ok = all(positive_from(p, thr) for p in quads)
            check(tag + " " + lbl + ": Hdg_1 strict for all b >= " + str(thr),
                  ok)
            ok = any(p_eval(p, Fraction(thr - 1)) <= 0 for p in quads)
            check(tag + " " + lbl + ": Hdg_1 fails at b = " + str(thr - 1), ok)
            # direct exhaustive scan confirmation
            ok = True
            for b in range(0, bscan):
                T_b = table_at(M, A, b)
                mnr, mlg = hdg1_min_values(T_b)
                passes = (mnr > 0 and mlg > 0)
                if passes != (b >= thr):
                    ok = False
            check(tag + " " + lbl + ": direct Hdg_1 scan [0," + str(bscan) +
                  ") matches threshold " + str(thr), ok)
        # R1 (PD) thresholds via leading minor polys + Sturm + scans
        for (A, thr, lbl) in ((Ap, r1p, "A+"), (Am, r1m, "A-")):
            polys = leading_minor_polys(M, A)
            ppolys, _, _ = primitive_minor_polys(M, A)
            ok = all(positive_from(p, thr) for p in polys)
            check(tag + " " + lbl + ": R1 PD for all real b >= " + str(thr),
                  ok)
            ok = all(positive_from(p, thr) for p in ppolys)
            check(tag + " " + lbl + ": primitive PD for all b >= " + str(thr),
                  ok)
            ok = any(p_eval(p, Fraction(thr - 1)) <= 0 for p in polys)
            check(tag + " " + lbl + ": R1 fails at b = " + str(thr - 1), ok)
            ok = True
            for b in range(0, bscan):
                # combined PolPos-R1 = T PD (primitive PD is automatic then)
                combined = r1_passes(polys, b) and r1_passes(ppolys, b)
                if combined != (b >= thr):
                    ok = False
            check(tag + " " + lbl + ": direct combined R1 scan [0," +
                  str(bscan) + ") matches threshold " + str(thr), ok)
        # both-pass scale and separation window
        polysP = leading_minor_polys(M, Ap)
        polysM = leading_minor_polys(M, Am)
        check(tag + ": both pass from b* = " + str(bstar),
              r1_passes(polysP, bstar) and r1_passes(polysM, bstar))
        lo = min(r1p, r1m)
        hi = max(r1p, r1m)
        ok = True
        for b in range(lo, hi):
            pP = r1_passes(polysP, b)
            pM = r1_passes(polysM, b)
            if not (pM and not pP):
                ok = False
        check(tag + ": separation window [" + str(lo) + "," + str(hi - 1) +
              "]: exactly A- passes", ok)
        ok = True
        for b in range(0, lo):
            if r1_passes(polysP, b) or r1_passes(polysM, b):
                ok = False
        check(tag + ": below window [" + str(0) + "," + str(lo - 1) +
              "]: neither passes", ok)
        ok = True
        for b in range(hi, bscan):
            if not (r1_passes(polysP, b) and r1_passes(polysM, b)):
                ok = False
        check(tag + ": above window both pass up to " + str(bscan), ok)
        # R2: signature reading never satisfiable (integer scales; scan up to the
        # both-pass threshold, beyond which PD is proven by Sturm above)
        ok = True
        B = primitive_basis(n)
        Bf = [[Q(x) for x in row] for row in B]
        Bt = mat_T(Bf)
        hi = max(r1p, r1m)
        for b in range(0, hi + 1):
            for A in (Ap, Am):
                T_b = table_at(M, A, b)
                Tf = [[Q(x) for x in row] for row in T_b]
                sig = signature_frac(Tf)
                if sig == (1, n - 1, 0):
                    S = matmul_frac(Bt, matmul_frac(Tf, Bf))
                    ssig = signature_frac(S)
                    if ssig == (0, n - 1, 0):
                        ok = False
        check(tag + ": R2 never satisfiable on integer scan [0," + str(hi) +
              "]", ok)
        # rigorous close beyond scan: T(b) PD for all b > hi (Sturm)
        ok = True
        for A in (Ap, Am):
            polys = leading_minor_polys(M, A)
            for p in polys:
                if not positive_from(p, hi + 1):
                    ok = False
        check(tag + ": T(b) PD for all b > " + str(hi) +
              " (Sturm close; signature (n,0,0) there, R2 impossible)", ok)
        # certificates at b*
        certs = {
            ("empty", "p"): ([140, 14700, 1352260, 95118520, 106320622],
                             14700, 4480, (5, 0, 0), (4, 0, 0)),
            ("empty", "m"): ([140, 14980, 1607200, 191710540, 18409913622],
                             14980, 4690, (5, 0, 0), (4, 0, 0)),
            ("s2", "p"): ([1048, 823728, 574411944, 365438689920,
                           195813977640576, 63607634012129136,
                           13307255722541163744, 166293276341695107744],
                          823728, 271432, (8, 0, 0), (7, 0, 0)),
            ("s2", "m"): ([1048, 825824, 588690944, 411528996320,
                           303603149035066, 281226615632588192,
                           412779786854339069606, 661637301572573731098320],
                          825824, 270908, (8, 0, 0), (7, 0, 0)),
        }
        for (A, lbl) in ((Ap, "p"), (Am, "m")):
            minors_posted, mminor_posted, mlog_posted, sig_posted, psig_posted = \
                certs[(name, lbl)]
            polys = leading_minor_polys(M, A)
            minors = [p_eval(p, Fraction(bstar)) for p in polys]
            ok = all(minors[i] == Q(minors_posted[i])
                     for i in range(len(minors_posted)))
            check(tag + " " + lbl + ": certificate leading minors at b*=" +
                  str(bstar) + " match posted", ok)
            # cross-check two minors by direct exact determinant
            T_b = table_at(M, A, bstar)
            d1 = det_int_exact([row[:1] for row in T_b[:1]])
            d2 = det_int_exact([row[:2] for row in T_b[:2]])
            check(tag + " " + lbl + ": CRT det cross-check of minors 1,2",
                  d1 == minors_posted[0] and d2 == minors_posted[1])
            mnr, mlg = hdg1_min_values(T_b)
            check(tag + " " + lbl + ": min 2x2 minor = " + str(mminor_posted),
                  mnr == mminor_posted)
            check(tag + " " + lbl + ": min log gap = " + str(mlog_posted),
                  mlg == mlog_posted)
            Tf = [[Q(x) for x in row] for row in T_b]
            check(tag + " " + lbl + ": signature " + str(sig_posted),
                  signature_frac(Tf) == sig_posted)
            B = primitive_basis(n)
            Bf = [[Q(x) for x in row] for row in B]
            S = matmul_frac(mat_T(Bf), matmul_frac(Tf, Bf))
            check(tag + " " + lbl + ": primitive signature " + str(psig_posted),
                  signature_frac(S) == psig_posted)


# ---------------------------------------------------------------
# Section 3b: 2C background-family invariance test (frozen findings)
# ---------------------------------------------------------------
def quad_integer_passset(q):
    # q = [gamma, beta, alpha] (low-first). Exact set of integers b >= 0
    # with alpha*b^2 + beta*b + gamma > 0, as intervals (lo, hi), hi=None=inf.
    # Rigorous: Cauchy root bound + direct evaluation.
    gamma, beta, alpha = q[0], q[1], q[2]
    ga = gamma.numerator if gamma.denominator == 1 else None
    if ga is None or beta.denominator != 1 or alpha.denominator != 1:
        # fall back to Fraction evaluation (still exact)
        def ev(b):
            return alpha * b * b + beta * b + gamma
        ints = True
    else:
        ga = int(gamma)
        be = int(beta)
        al = int(alpha)
        def ev(b):
            return al * b * b + be * b + ga
        ints = True
    if alpha == 0 and beta == 0:
        return [(0, None)] if ev(0) > 0 else []
    if alpha != 0:
        m = max(abs(int(beta)), abs(int(gamma)))
        B = 1 + divmod(m, abs(int(alpha)))[0] + 1
    else:
        B = 1 + divmod(abs(int(gamma)), abs(int(beta)))[0] + 1
    passes = [b for b in range(0, B + 1) if ev(b) > 0]
    beyond = ev(B + 1) > 0
    # build intervals
    ivs = []
    i = 0
    while i < len(passes):
        j = i
        while j + 1 < len(passes) and passes[j + 1] == passes[j] + 1:
            j += 1
        hi = None if (j == len(passes) - 1 and beyond) else passes[j]
        ivs.append((passes[i], hi))
        i = j + 1
    if beyond and not ivs:
        ivs.append((B + 1, None))
    elif beyond and ivs and ivs[-1][1] is not None:
        ivs.append((B + 1, None))
    return ivs


def iv_intersect(A, B):
    res = []
    i = 0
    j = 0
    while i < len(A) and j < len(B):
        lo = max(A[i][0], B[j][0])
        hiA = A[i][1]
        hiB = B[j][1]
        if hiA is None and hiB is None:
            hi = None
        elif hiA is None:
            hi = hiB
        elif hiB is None:
            hi = hiA
        else:
            hi = min(hiA, hiB)
        if hi is None or lo <= hi:
            res.append((lo, hi))
        if hiA is None:
            i += 1
        elif hiB is None:
            j += 1
        elif hiA < hiB:
            i += 1
        else:
            j += 1
    return res


def passset_empty(quads):
    cur = [(0, None)]
    for q in quads:
        cur = iv_intersect(cur, quad_integer_passset(q))
        if not cur:
            return True
    return False


def r2_scan(M, A, n, hi, tag, lbl):
    # R2 (signature (1, n-1, 0) with ND primitive) never holds on integer
    # scales [0, hi]; beyond hi PD is proven separately by caller.
    polys = leading_minor_polys(M, A)
    detpoly = polys[-1]
    B = primitive_basis(n)
    Bf = [[Q(x) for x in row] for row in B]
    Bt = mat_T(Bf)
    ok = True
    survivors = 0
    for b in range(0, hi + 1):
        d = p_eval(detpoly, Fraction(b))
        # (1, n-1, 0) requires det sign = (-1)^(n-1) and det != 0
        need = -1 if (n - 1) % 2 == 1 else 1
        if d == 0 or (d > 0) != (need > 0):
            continue
        survivors += 1
        T_b = table_at(M, A, b)
        Tf = [[Q(x) for x in row] for row in T_b]
        sig = signature_frac(Tf)
        if sig == (1, n - 1, 0):
            S = matmul_frac(Bt, matmul_frac(Tf, Bf))
            ssig = signature_frac(S)
            if ssig == (0, n - 1, 0):
                ok = False
    check(tag + " " + lbl + ": R2 never holds on [0," + str(hi) +
          "] (" + str(survivors) + " det-sign survivors scanned)", ok)
    return ok


def section_2C_bg():
    say("== Section 3b: 2C background-family invariance (frozen findings) ==")
    for (name, S, width) in (("empty", [], 4), ("s2", [2], 7)):
        G = build_G(S)
        T = table_of(G)
        n = len(T)
        Ap, Am = split_pm(T)
        tag = name
        # ---- identity background B0 = b I ----
        MI = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for (A, lbl) in ((Ap, "A+"), (Am, "A-")):
            quads = hdg1_quad_polys(MI, A)
            obst = [q for q in quads
                    if q[2] == 0 and q[1] == 0 and q[0] <= 0]
            want = 36 if n == 5 else 446
            check(tag + " " + lbl + " bI: b-independent obstructing count = " +
                  str(want), len(obst) == want)
            # example: rows (0,1) cols (2,3) block is b-independent and = 0
            blk = A[0][2] * A[1][3] - A[0][3] * A[1][2]
            check(tag + " " + lbl + " bI: rows(0,1)cols(2,3) block = 0, "
                  "b-independent", blk == 0)
            check(tag + " " + lbl + " bI: Hdg_1 pass set EMPTY (rigorous)",
                  passset_empty(quads))
            ok = True
            for b in range(0, 60):
                mnr, mlg = hdg1_min_values(table_at(MI, A, b))
                if mnr > 0 and mlg > 0:
                    ok = False
            check(tag + " " + lbl + " bI: direct Hdg_1 scan [0,60) all fail",
                  ok)
            # bI + A PD threshold: compute exactly and compare to claimed b=2
            polys = leading_minor_polys(MI, A)
            thr = None
            for b in range(0, 30):
                if all(p_eval(p, Fraction(b)) > 0 for p in polys):
                    thr = b
                    break
            say("  " + tag + " " + lbl + " bI: computed PD threshold = " +
                str(thr) + " (claimed 2)")
            ok = all(positive_from(p, 30) for p in polys)
            check(tag + " " + lbl + " bI: PD for all b >= 30 (Sturm)", ok)
            check(tag + " " + lbl + " bI: PD from b=2 as claimed", thr == 2)
        # ---- Pascal + identity background ----
        MP = pascal_bg(n)
        MPI = [[MP[i][j] + (1 if i == j else 0) for j in range(n)]
               for i in range(n)]
        mnr, mlg = hdg1_min_values(MPI)
        check(tag + ": Pascal+I background min log gap = -5", mlg == -5)
        for (A, lbl) in ((Ap, "A+"), (Am, "A-")):
            quads = hdg1_quad_polys(MPI, A)
            check(tag + " " + lbl + " Pascal+I: Hdg_1 pass set EMPTY",
                  passset_empty(quads))
            ok = True
            for b in range(0, 60):
                mnr2, mlg2 = hdg1_min_values(table_at(MPI, A, b))
                if mnr2 > 0 and mlg2 > 0:
                    ok = False
            check(tag + " " + lbl + " Pascal+I: direct scan [0,60) all fail",
                  ok)
        # ---- Pascal shift 3 background ----
        M3 = [[math.comb(i + j + 3, i + 2) for j in range(n)] for i in range(n)]
        mnr, mlg = hdg1_min_values(M3)
        check(tag + " shift3: background strictly Hdg_1", mnr > 0 and mlg > 0)
        M3f = [[Q(x) for x in row] for row in M3]
        check(tag + " shift3: background PD signature (n,0,0)",
              signature_frac(M3f) == (n, 0, 0))
        # claimed thresholds (frozen findings): width4 A+ 78, A- 7, both 78,
        # window [7,77]; width7 A+ 704, A- 84, both 704, window [84,703]
        if n == 5:
            claims = {"A+": (78, 78), "A-": (7, 78)}
            bscan = 120
        else:
            claims = {"A+": (704, 704), "A-": (84, 704)}
            bscan = 800
        for (A, lbl) in ((Ap, "A+"), (Am, "A-")):
            r1thr, boththr = claims[lbl]
            quads = hdg1_quad_polys(M3, A)
            # exact Hdg_1 pass set for this background
            h1set = None
            cur = [(0, None)]
            for q in quads:
                cur = iv_intersect(cur, quad_integer_passset(q))
            h1set = cur
            say("  " + tag + " " + lbl + " shift3 Hdg_1 pass set: " +
                str(h1set[:6]) + ("..." if len(h1set) > 6 else ""))
            polys = leading_minor_polys(M3, A)
            ppolys, _, _ = primitive_minor_polys(M3, A)
            ok = all(positive_from(p, r1thr) for p in polys)
            check(tag + " " + lbl + " shift3: R1 PD for all b >= " +
                  str(r1thr), ok)
            ok = any(p_eval(p, Fraction(r1thr - 1)) <= 0 for p in polys)
            check(tag + " " + lbl + " shift3: R1 fails at b=" +
                  str(r1thr - 1), ok)
            # combined PolPos-R1 direct scan vs claimed window
            lo = min(claims["A+"][0], claims["A-"][0])
            hi = max(claims["A+"][0], claims["A-"][0])
            ok = True
            for b in range(0, bscan):
                mnr2, mlg2 = hdg1_min_values(table_at(M3, A, b))
                h1ok = (mnr2 > 0 and mlg2 > 0)
                r1ok = r1_passes(polys, b) and r1_passes(ppolys, b)
                full = h1ok and r1ok
                # claimed: A- passes on [lo, hi), A+ only from hi
                if lbl == "A-":
                    expect_pass = (lo <= b < hi) or (b >= hi)
                else:
                    expect_pass = (b >= hi)
                if full != expect_pass:
                    ok = False
            check(tag + " " + lbl + " shift3: combined PolPos-R1 scan [0," +
                  str(bscan) + ") matches claimed window", ok)
            # rigorous close beyond scan
            ok = all(positive_from(p, bscan) for p in polys)
            check(tag + " " + lbl + " shift3: R1 PD for all b >= " +
                  str(bscan) + " (Sturm close)", ok)
        # both-pass scale and R2 emptiness
        hi = max(claims["A+"][0], claims["A-"][0])
        polysP = leading_minor_polys(M3, Ap)
        polysM = leading_minor_polys(M3, Am)
        ok = True
        for b in range(hi, bscan):
            for (A, polys) in ((Ap, polysP), (Am, polysM)):
                mnr2, mlg2 = hdg1_min_values(table_at(M3, A, b))
                if not (mnr2 > 0 and mlg2 > 0 and r1_passes(polys, b)):
                    ok = False
        check(tag + " shift3: both tables full PolPos-R1 on [" + str(hi) +
              "," + str(bscan) + ")", ok)
        r2_scan(M3, Ap, n, hi, tag + " shift3", "A+")
        r2_scan(M3, Am, n, hi, tag + " shift3", "A-")
        ok = True
        for A in (Ap, Am):
            polys = leading_minor_polys(M3, A)
            for p in polys:
                if not positive_from(p, hi + 1):
                    ok = False
        check(tag + " shift3: PD for all b > " + str(hi) +
              " (R2 impossible beyond, signature (n,0,0))", ok)
# ---------------------------------------------------------------
# Section 4: static analysis + hygiene of vector2 artifacts
# ---------------------------------------------------------------
def section_static():
    say("== Section 4: static analysis and hygiene of vector2 artifacts ==")
    with open("vector2_biext_flags.py", "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    counts = {"assert": 0, "div": 0, "floordiv": 0, "float_lit": 0,
              "float_call": 0, "eval": 0, "exec": 0}
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            counts["assert"] += 1
        elif isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Div):
                counts["div"] += 1
            elif isinstance(node.op, ast.FloorDiv):
                counts["floordiv"] += 1
        elif isinstance(node, ast.Call):
            f = node.func
            nm = ""
            if isinstance(f, ast.Name):
                nm = f.id
            elif isinstance(f, ast.Attribute):
                nm = f.attr
            if nm == "float":
                counts["float_call"] += 1
            elif nm == "eval":
                counts["eval"] += 1
            elif nm == "exec":
                counts["exec"] += 1
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                counts["float_lit"] += 1
    say("  vector2_biext_flags.py AST: " + str(counts))
    check("vector2 script: 0 assert/div/float/eval/exec",
          counts["assert"] == 0 and counts["div"] == 0
          and counts["float_lit"] == 0 and counts["float_call"] == 0
          and counts["eval"] == 0 and counts["exec"] == 0)
    say("  (floordiv count " + str(counts["floordiv"]) +
        " - exact integer ops, acceptable)")
    # function-level computation census
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name in (
                "run_2A", "run_2B", "run_2C"):
            calls = 0
            for nd in ast.walk(node):
                if isinstance(nd, ast.Call):
                    calls += 1
            say("  " + node.name + ": total calls = " + str(calls))


# ---------------------------------------------------------------
def main():
    import sys
    want = sys.argv[1].split(",") if len(sys.argv) > 1 else ["all"]
    if "all" in want or "integrity" in want:
        section_integrity()
    if "all" in want or "2A" in want:
        section_2A()
    if "all" in want or "2B" in want:
        section_2B()
    if "all" in want or "2C" in want:
        section_2C()
    if "all" in want or "2Cbg" in want:
        section_2C_bg()
    if "all" in want or "static" in want:
        section_static()
    say("")
    say("== SUMMARY ==")
    say("checks passed: " + str(PASS[0]) + ", failed: " + str(FAIL[0]))
    return "\n".join(LINES)


if __name__ == "__main__":
    main()
