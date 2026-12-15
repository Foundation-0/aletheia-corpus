"""Blinded independent exact-arithmetic check: higher differences of signed sums at -4.

Written from scratch from the mathematical statements only (no code shared with the
audited generator/verifier).  Exact integer / rational arithmetic throughout; modular
evaluation is exact residue arithmetic mod p^M, and every valuation claim is only
accepted when the claimed exponent is strictly below the working precision M.
Zero bare asserts: every check goes through `check`, failures set a nonzero exit code.
Deterministic stdout (timing goes to stderr) so that repeated runs can be hashed.
"""
import sys
import time
from fractions import Fraction
from math import comb

T0 = time.perf_counter()
RESULTS = []  # (group, name, ok, detail)


def check(group, name, ok, detail=""):
    RESULTS.append((group, name, bool(ok), str(detail)))


def vp_int(x, p):
    if x == 0:
        return None
    x = abs(x)
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def vp_q(x, p):
    x = Fraction(x)
    if x == 0:
        return None
    return vp_int(x.numerator, p) - vp_int(x.denominator, p)


def vp_res(x, p, M):
    """Valuation of a residue mod p^M; returns M (meaning '>= M') for zero."""
    x %= p ** M
    if x == 0:
        return M
    return vp_int(x, p)


# ---------------------------------------------------------------- exact definitions
def falling_binom(top, k):
    """Falling-factorial binomial top(top-1)...(top-k+1)/k! for any integer top."""
    if k < 0:
        return 0
    num = 1
    for i in range(k):
        num *= top - i
    den = 1
    for i in range(2, k + 1):
        den *= i
    return Fraction(num, den)


def V_falling(N, s, m):
    tot = Fraction(0)
    for k in range(N + 1):
        tot += falling_binom(N, k) * (-4) ** (N - k) * falling_binom(2 * k, k) * falling_binom(m * N + s * k, s * k)
    return tot


def sbinom_exact(top, j):
    # binom(top, j) = (-1)^j binom(j - top - 1, j) for negative top
    if j < 0:
        return 0
    if top >= 0:
        return comb(top, j)
    return (-1) ** j * comb(j - top - 1, j)


def V_exact(N, s, m):
    return sum(comb(N, k) * (-4) ** (N - k) * comb(2 * k, k) * sbinom_exact(m * N + s * k, s * k)
               for k in range(N + 1))


# ---------------------------------------------------------------- exact residues mod p^M
class FactTable:
    """n! = p^E[n] * W[n] with W[n] a unit mod p^M, built by a prefix product of
    p-stripped integers; inverses by one modular inversion and a backward sweep."""

    def __init__(self, p, M, top):
        self.p, self.M, self.q = p, M, p ** M
        q = self.q
        strip = [1] * (top + 1)
        E = [0] * (top + 1)
        W = [1] * (top + 1)
        acc, ev = 1, 0
        for i in range(1, top + 1):
            j, c = i, 0
            while j % p == 0:
                j //= p
                c += 1
            strip[i] = j % q
            acc = acc * strip[i] % q
            ev += c
            W[i] = acc
            E[i] = ev
        Winv = [1] * (top + 1)
        Winv[top] = pow(W[top], -1, q)
        for i in range(top, 0, -1):
            Winv[i - 1] = Winv[i] * strip[i] % q
        self.E, self.W, self.Winv, self.top = E, W, Winv, top

    def binom(self, n, k):
        if k < 0 or k > n:
            return 0
        e = self.E[n] - self.E[k] - self.E[n - k]
        if e >= self.M:
            return 0
        return pow(self.p, e) * self.W[n] % self.q * self.Winv[k] % self.q * self.Winv[n - k] % self.q


def need_top(Nmax, s, m):
    return max(2 * Nmax, (m + s) * Nmax if m >= 0 else -m * Nmax)


def V_res(N, s, m, T):
    q = T.q
    tot = 0
    pw = 1  # (-4)^(N-k), k descending
    for k in range(N, -1, -1):
        if m >= 0:
            b3 = T.binom(m * N + s * k, s * k)
        else:
            j = s * k
            b3 = T.binom(-m * N - 1, j)
            if j % 2:
                b3 = -b3
        if b3:
            tot += T.binom(N, k) * pw % q * T.binom(2 * k, k) % q * b3
        pw = pw * -4 % q
    return tot % q


def deltas_res(p, s, m, n, R, M):
    T = FactTable(p, M, need_top(n * p ** R, s, m))
    vals = [V_res(n * p ** r, s, m, T) for r in range(R + 1)]
    return [0] + [(vals[r] - vals[r - 1]) % T.q for r in range(1, R + 1)]


def deltas_exact(p, s, m, n, R):
    vals = [V_exact(n * p ** r, s, m) for r in range(R + 1)]
    return [0] + [vals[r] - vals[r - 1] for r in range(1, R + 1)]


def polymul(f, g):
    out = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            out[i + j] += x * y
    return out


def Dop(p, j):
    return [1, -p ** j]


def Qop(p, a, j):
    return [1, -a * p ** j, p ** (2 * j + 1)]


def prod(*ops):
    out = [1]
    for o in ops:
        out = polymul(out, o)
    return out


def apply(op, d, r):
    """(op d)_r with backward shift L; d_i for i<0 never needed when r >= deg(op)."""
    return sum(c * d[r - i] for i, c in enumerate(op))


def trace(p, step):
    if step in (3, 6):
        rhs = lambda x: x ** 3 + 1
    else:
        rhs = lambda x: x ** 3 - x
    squares = [0] * p
    for y in range(p):
        squares[y * y % p] += 1
    return p - sum(squares[rhs(x) % p] for x in range(p))


# =========================================================== A. identities (exact Q)
def reflected_terms(x, s, m):
    M = m * x
    out = []
    for k in range(x + 1):
        j = x - k
        if s == 1:
            tail = Fraction((-1) ** j * comb(2 * j, j))
        else:
            tail = 4 ** j * falling_binom_q(Fraction(M - k) - Fraction(1, 2), j)
        out.append(falling_binom(M, s * k) * comb(2 * k, k) * tail)
    return out


def falling_binom_q(top, k):
    num = Fraction(1)
    for i in range(k):
        num *= top - i
    for i in range(2, k + 1):
        num /= i
    return num


for s in (1, 2):
    for m in (-7, -3, -1, 0, 1, 2, 5):
        for N in range(0, 11):
            lhs = V_falling(N, s, m)
            rhs = sum(reflected_terms(N, s, m))
            check("A1 reflected identity", f"s={s} m={m} N={N}", lhs == rhs and lhs == V_exact(N, s, m))

for N in range(0, 16):
    for s in (1, 2, 3, 4, 5, 6):
        check("A1 m=0 central", f"s={s} N={N}", V_exact(N, s, 0) == (-1) ** N * comb(2 * N, N))


def shifts(x, s, m):
    l = -m * x
    if s == 1:
        return Fraction(l), Fraction(0), Fraction(-x)
    return Fraction(l, 2), Fraction(l, 2), Fraction(l)


def moment(A, f):
    return sum(a * f(k) for k, a in enumerate(A))


def solve_q(b):
    """Polynomial q (coeff list in k, Fractions) with (k-1/2)q(k)-(k+1/2)q(k+1)=k^(b-2)."""
    d = b - 2
    # unknown coefficients c_0..c_d ; linear system by sampling k=0..d
    n = d + 1
    rows = []
    for kk in range(n):
        k = Fraction(kk)
        row = [(k - Fraction(1, 2)) * k ** i - (k + Fraction(1, 2)) * (k + 1) ** i for i in range(n)]
        rows.append(row + [k ** d])
    for col in range(n):
        piv = next(r for r in range(col, n) if rows[r][col] != 0)
        rows[col], rows[piv] = rows[piv], rows[col]
        pv = rows[col][col]
        rows[col] = [v / pv for v in rows[col]]
        for r in range(n):
            if r != col and rows[r][col] != 0:
                fac = rows[r][col]
                rows[r] = [a - fac * c for a, c in zip(rows[r], rows[col])]
    return [rows[i][n] for i in range(n)]


def peval(c, k):
    return sum(ci * Fraction(k) ** i for i, ci in enumerate(c))


QCACHE = {b: solve_q(b) for b in (2, 3, 4, 5, 6)}
for b, qc in QCACHE.items():
    ok = all((Fraction(k) - Fraction(1, 2)) * peval(qc, k) - (Fraction(k) + Fraction(1, 2)) * peval(qc, k + 1)
             == Fraction(k) ** (b - 2) for k in range(-3, 12))
    check("A3 primitive q", f"b={b}", ok)
    if b % 2 == 0:
        check("A3 q(1)=-h(0) for even rhs", f"b={b}", peval(qc, 1) == -(1 if b == 2 else 0))

for s in (1, 2):
    for m in (-1, -2, -3):
        for x in (3, 4, 6, 9):
            A = reflected_terms(x, s, m)
            B, C, D = shifts(x, s, m)
            ok = True
            for k in range(x):
                lhs = (k + 1) ** 2 * A[k + 1]
                rhs = (k + B) * (k - x) * (k + Fraction(1, 2) + C) / (k + Fraction(1, 2) + D) * A[k]
                ok = ok and lhs == rhs
            check("A2 ratio (2)", f"s={s} m={m} x={x}", ok)
            for b, qc in QCACHE.items():
                lhs = moment(A, lambda k: Fraction(k) ** b)
                rhs = moment(A, lambda k: ((k + B) * (k - x) * (k + Fraction(1, 2) + C) - k * k * (k + Fraction(1, 2)))
                             * peval(qc, k + 1) - D * k * k * peval(qc, k))
                check("A3 telescoping (6)", f"s={s} m={m} x={x} b={b}", lhs == rhs)

for p in (5, 7):
    for x in (p, 2 * p, p * p):
        for s in (1, 2):
            for m in (-1, -2, -3, -6):
                A = reflected_terms(x, s, m)
                vx = vp_int(x, p)
                u1 = vp_q(moment(A, lambda k: 1), p)
                u2 = vp_q(moment(A, lambda k: Fraction(k)) / x, p)
                check("A4 U integral", f"p={p} x={x} s={s} m={m}",
                      (u1 is None or u1 >= 0) and (u2 is None or u2 >= 0), (u1, u2))
                for b in (2, 3, 4):
                    v = vp_q(moment(A, lambda k: Fraction(k) ** b), p)
                    check("A4 moment bound (1)", f"p={p} x={x} s={s} m={m} b={b}",
                          v is None or v >= 2 * vx, v)

# ---- (5)/(cubic) ledger: Jacobsthal-type congruence and T(x)-1 = 6 p^3 f x^3 mod p^4 x^3
for p in (5, 7, 11):
    H2 = sum(Fraction(1, t * t) for t in range(1, p))
    f = -H2 / (6 * p)
    check("A5 f unit-ish", f"p={p} v(f)={vp_q(f, p)}", vp_q(f, p) >= 0)
    for a in range(1, 13):
        for b in range(1, 13):
            Jv = Fraction(comb(p * (a + b), p * a), comb(a + b, a)) - 1
            need = 3 + vp_int(a * b * (a + b), p)
            v = vp_q(Jv, p)
            check("A5 J(a,b)=1 mod p^(3+v(ab(a+b)))", f"p={p} a={a} b={b}", v is None or v >= need, (v, need))
    for x in range(1, 31):
        Tm = Fraction(comb(2 * p * x, p * x), comb(2 * x, x)) - 1 - 6 * p ** 3 * f * x ** 3
        v = vp_q(Tm, p)
        need = 4 + 3 * vp_int(x, p)
        check("A5 T(x)-1 = 6p^3 f x^3 mod p^4 x^3", f"p={p} x={x}", v is None or v >= need, (v, need))

# ---- residue-field identities of the cubic calculation
for p in (5, 7, 11, 13, 17, 19, 23, 29, 31):
    def md(x):
        x = Fraction(x)
        return x.numerator * pow(x.denominator, -1, p) % p
    w = (p - 1) // 2
    H2 = sum(Fraction(1, t * t) for t in range(1, p))
    S2 = sum(Fraction(1, d * d) for d in range(1, w + 1))
    S3 = sum(Fraction(1, d ** 3) for d in range(1, w + 1))
    h0 = 2 * S2 / p
    f = -H2 / (6 * p)
    Tst = sum(Fraction(1, i * j * j) for j in range(1, p) for i in range(1, j))
    Bst = sum(Fraction(1, i * d * d) for d in range(1, w + 1) for i in range(1, d))
    Ost = 2 * sum(Fraction(1, d * d) * sum(1 / (Fraction(i) - Fraction(1, 2)) for i in range(1, d + 1))
                  for d in range(1, w + 1))
    Ast = 2 * Bst - S3
    # Bernoulli B_{p-3} by the standard recursion
    Bn = [Fraction(1)]
    for nn in range(1, p - 2):
        Bn.append(-sum(comb(nn + 1, kk) * Bn[kk] for kk in range(nn)) / (nn + 1))
    pairs = [
        ("T*=3H2/(2p)", Tst, 3 * H2 / (2 * p)),
        ("S3=-2T*", S3, -2 * Tst),
        ("h0=H2/p-2S3", h0, H2 / p - 2 * S3),
        ("T*=2B*+S3", Tst, 2 * Bst + S3),
        ("A*=h0-3f", Ast, h0 - 3 * f),
        ("O*=2(B*-S3)", Ost, 2 * (Bst - S3)),
        ("O*=A*-18f", Ost, Ast - 18 * f),
        ("T*=B_{p-3}", Tst, Bn[p - 3]),
    ]
    check("A6 S2=0 mod p", f"p={p}", md(S2) == 0)
    for name, x, y in pairs:
        check("A6 residue identities", f"p={p} {name}", md(x) == md(y))
    # cubic coefficient cancellation, both steps, symbolic in l,x via two sample points each
    for s in (1, 2):
        for (l, xx) in ((1, 0), (0, 1), (3, 5)):
            if s == 1:
                Bv, Cv, Dv = l, 0, -xx
                lead = f * (3 * l + 18 * xx)
            else:
                Bv, Cv, Dv = Fraction(l, 2), Fraction(l, 2), l
                lead = f * (-9 * l - 3 * xx)
            val = lead + (Bv - xx) * Ast + (Cv - Dv) * Ost - h0 * (Bv - xx + Cv - Dv)
            check("A6 cubic k^2 cancellation", f"p={p} s={s} l={l} x={xx}", md(val) == 0)

# =========================================================== B. steps 1,2 uniform bounds
# B0: residue evaluator vs exact integers
for (p, s, m, N) in ((5, 1, -26, 25), (5, 2, -26, 25), (7, 2, 3, 49), (5, 1, 2, 50), (11, 2, -12, 22), (5, 3, -1, 25), (7, 6, -1, 14)):
    T = FactTable(p, 30, need_top(N, s, m))
    check("B0 residue evaluator == exact", f"p={p} s={s} m={m} N={N}", V_res(N, s, m, T) == V_exact(N, s, m) % p ** 30)

# B1: exact sharp witness p=5 m=-26 n=1 r=3 (exact big integers)
for s in (1, 2):
    d = deltas_exact(5, s, -26, 1, 3)
    v0 = vp_int(d[3], 5)
    v1 = vp_int(apply(Dop(5, 3), d, 3), 5)
    v2 = vp_int(apply(prod(Dop(5, 3), Dop(5, 4)), d, 3), 5)
    check("B1 exact witness p=5 m=-26 n=1 r=3", f"s={s} v(Delta)={v0}>=9", v0 >= 9, v0)
    check("B1 exact witness p=5 m=-26 n=1 r=3", f"s={s} v(D3)={v1}>=11", v1 >= 11, v1)
    check("B1 exact witness p=5 m=-26 n=1 r=3", f"s={s} v(D4D3)={v2}==11 (=5h-4, < naive 12)", v2 == 11, v2)

# B2: grid of the three proved bounds, incl. negative m, p | n
B_GRID = []
for p, Rcap in ((5, 4), (7, 3), (11, 3)):
    for s in (1, 2):
        for m in sorted({-p * p - 1, -p, -3, -1, 0, 1, 2, p}):
            for n in (1, 2, p):
                R = Rcap if n == 1 else Rcap - 1
                if n * p ** R * max(2, abs(m) + s) > 260000:
                    R -= 1
                B_GRID.append((p, s, m, n, R))
B_GRID.append((5, 1, -26, 1, 4))
B_GRID.append((5, 2, -26, 1, 4))
B_GRID.append((5, 1, -26, 5, 3))
sharp_hits = {"base": 0, "D3": 0, "D4D3": 0}
K4_naive_fail_p5 = 0
K4_naive_fail_p7plus = 0
for (p, s, m, n, R) in B_GRID:
    u = vp_int(n, p)
    M = 5 * (R + u) + 4
    d = deltas_res(p, s, m, n, R, M)
    for r in range(1, R + 1):
        h = r + u
        tests = [("base", [1], 3 * h, 1), ("D3", Dop(p, 3), 4 * h - 1, 2), ("D4D3", prod(Dop(p, 3), Dop(p, 4)), 5 * h - 4, 3)]
        for name, op, bound, start in tests:
            if r < start:
                continue
            v = vp_res(apply(op, d, r), p, M)
            check("B2 steps 1,2 proved bounds", f"{name} p={p} s={s} m={m} n={n} r={r} v={v}>={bound}",
                  bound < M and v >= bound, (v, bound, M))
            if v == bound:
                sharp_hits[name] += 1
            if name == "D4D3" and n == 1 and 5 * r - 3 < M and v < 5 * r - 3:
                if p == 5:
                    K4_naive_fail_p5 += 1
                else:
                    K4_naive_fail_p7plus += 1
check("B2 sharpness attained", f"equality hits {sharp_hits}", all(v > 0 for v in sharp_hits.values()))
check("B2 naive K=4 fails at p=5", f"count={K4_naive_fail_p5}", K4_naive_fail_p5 > 0)

# B3: p=7, K=6 naive triangular bound 7r-10 fails at r=5 (exact, m=0: V=(-1)^N C_N)
d7 = [0] + [((-1) ** (7 ** r) * comb(2 * 7 ** r, 7 ** r)) - ((-1) ** (7 ** (r - 1)) * comb(2 * 7 ** (r - 1), 7 ** (r - 1)))
            for r in range(1, 6)]
op6 = prod(Dop(7, 3), Dop(7, 4), Dop(7, 5), Dop(7, 6))
v6 = vp_int(apply(op6, d7, 5), 7)
check("B3 p=7 K=6 naive obstruction (exact, m=0, n=1, r=5)", f"v={v6} < 25", v6 is not None and v6 < 25, v6)
check("B3 p=7 K=6 still >= K+1 slope sanity (5h-4 for K=4 there)", "v(D4D3 Delta_5)>=21",
      vp_int(apply(prod(Dop(7, 3), Dop(7, 4)), d7, 5), 7) >= 21)
for (s, m) in ((1, -1), (2, 1)):
    d = deltas_res(7, s, m, 1, 5, 30)
    v = vp_res(apply(op6, d, 5), 7, 30)
    check("B3 p=7 K=6 naive obstruction (residues)", f"s={s} m={m} v={v} < 25", v < 25, v)

# =========================================================== C. m=0, p=5 central ratio
R0 = 8
C5 = [comb(2 * 5 ** r, 5 ** r) for r in range(0, 8)]
T5 = FactTable(5, 40, 2 * 5 ** 8)
C5res = [T5.binom(2 * 5 ** r, 5 ** r) for r in range(0, 9)]
check("C0 residue central binomials == exact (r<=7)", "", all(C5res[r] == C5[r] % 5 ** 40 for r in range(8)))
V0 = [(-1) ** (5 ** r) * C5res[r] for r in range(R0 + 1)]
d0 = [0] + [(V0[r] - V0[r - 1]) % 5 ** 40 for r in range(1, R0 + 1)]
Mc = 40
digits = set()
for r in range(1, R0 + 1):
    v = vp_res(d0[r], 5, Mc)
    check("C1 v5(Delta_r)=3r exactly (m=0,n=1)", f"r={r} v={v}", v == 3 * r, v)
    digits.add((d0[r] // 5 ** (3 * r)) % 5)
check("C1 Delta_r/5^(3r) constant nonzero mod 5", f"digits={sorted(digits)}", len(digits) == 1 and 0 not in digits)
a3, a4 = trace(5, 3), trace(5, 4)
check("C2 traces at p=5", f"a(step3)={a3} a(step4)={a4}", a3 == 0 and a4 == -2)
for step, a in ((3, a3), (4, a4)):
    q1, q2, q3 = Qop(5, a, 1), Qop(5, a, 2), Qop(5, a, 3)
    for r in range(3, R0 + 1):
        v = vp_res(apply(q1, d0, r), 5, Mc)
        check("C3 Q1 exact 3r-3 (r>=3)", f"step={step} r={r} v={v}", v == 3 * r - 3, v)
    v4 = vp_res(apply(prod(q1, q2), d0, 4), 5, Mc)
    check("C3 Q2Q1 at r=4 is not 8 for m=0 (needs m=n=1 row)", f"step={step} v={v4}", v4 != 8, v4)
    for r in range(5, R0 + 1):
        v = vp_res(apply(prod(q1, q2), d0, r), 5, Mc)
        check("C3 Q2Q1 exact 3r-4 (r>=5): optimality", f"step={step} r={r} v={v}", v == 3 * r - 4, v)
    for r in range(7, R0 + 1):
        v = vp_res(apply(prod(q1, q2, q3), d0, r), 5, Mc)
        check("C4 Q3Q2Q1 stays 3r-4 (r>=7): no slope 4", f"step={step} r={r} v={v}", v == 3 * r - 4 and v < 4 * r - 10, v)
        v = vp_res(apply(prod(q1, q2, q3, Dop(5, 3)), d0, r), 5, Mc)
        check("C5 D3Q3Q2Q1 >= 4r-10 (m=0)", f"step={step} r={r} v={v}", v >= 4 * r - 10, v)
    v = vp_res(apply(prod(q1, q2, q3, Dop(5, 2)), d0, 8), 5, Mc)
    check("C4 D2Q3Q2Q1 drops to 3r-5 at r=8", f"step={step} v={v}", v == 3 * 8 - 5, v)

# m=n=1, p=5, step 3: Q2Q1 attains exactly 8 at r=4 (exact big integers)
d = deltas_exact(5, 3, 1, 1, 4)
v = vp_int(apply(prod(Qop(5, 0, 1), Qop(5, 0, 2)), d, 4), 5)
check("C6 m=n=1 step 3 Q2Q1 r=4 exactly 8 (exact)", f"v={v}", v == 8, v)

# =========================================================== D. inert staircase / ordinary / p|n
for (p, step, m, n, R) in ((5, 3, 1, 1, 6), (5, 3, -1, 1, 6), (5, 3, -6, 1, 5), (5, 3, 2, 1, 6),
                           (11, 3, -1, 1, 4), (11, 3, 1, 1, 4), (7, 4, -1, 1, 5), (7, 4, 2, 1, 5)):
    a = trace(p, step)
    check("D0 inert trace", f"p={p} step={step} a={a}", a == 0)
    M = 3 * R + 3
    d = deltas_res(p, step, m, n, R, M)
    F = [None, None] + [apply(Qop(p, 0, 1), d, r) for r in range(2, R + 1)]
    for r in range(2, R + 1):
        v = vp_res(F[r], p, M)
        b = 5 * r // 2 - 2
        check("D1 inert staircase floor(5r/2)-2", f"p={p} s={step} m={m} r={r} v={v}>={b}", b < M and v >= b, v)
        if r >= 4:
            v2 = vp_res(apply(prod(Qop(p, 0, 1), Qop(p, 0, 2)), d, r), p, M)
            check("D1 inert Q2Q1 >= 3r-4", f"p={p} s={step} m={m} r={r} v={v2}", 3 * r - 4 < M and v2 >= 3 * r - 4, v2)
    # hypotheses of the Lean `inert` theorem hold numerically on this row
    hyp = vp_res(F[2], p, M) >= 3 and vp_res(F[3], p, M) >= 5 and all(
        vp_res(F[r] + p ** 5 * F[r - 2], p, M) >= 3 * r - 4 for r in range(4, R + 1))
    check("D2 Lean inert hypotheses instantiated", f"p={p} s={step} m={m}", hyp)

for (p, step, m, n, R) in ((5, 4, 1, 1, 6), (5, 4, -1, 1, 6), (7, 3, -1, 1, 5), (7, 3, 1, 1, 5), (13, 4, 1, 1, 3), (13, 3, -1, 1, 3)):
    a = trace(p, step)
    check("D3 ordinary trace", f"p={p} step={step} a={a}", a != 0)
    M = 3 * R + 3
    d = deltas_res(p, step, m, n, R, M)
    for r in range(2, R + 1):
        v = vp_res(apply(Qop(p, a, 1), d, r), p, M)
        check("D3 ordinary Q1 >= 2r-1", f"p={p} s={step} m={m} r={r} v={v}", 2 * r - 1 < M and v >= 2 * r - 1, v)
        if r >= 4:
            v2 = vp_res(apply(prod(Qop(p, a, 1), Qop(p, a, 2)), d, r), p, M)
            check("D3 ordinary Q2Q1 >= 3r-4", f"p={p} s={step} m={m} r={r} v={v2}", 3 * r - 4 < M and v2 >= 3 * r - 4, v2)

# p | n : shifted estimate from depth 5 (beyond the polynomial degree); r=4 recorded only
for (p, step, m, n, R) in ((5, 3, 1, 5, 5), (5, 4, -1, 5, 5)):
    a = trace(p, step)
    u = vp_int(n, p)
    M = 3 * (R + u) + 3
    d = deltas_res(p, step, m, n, R, M)
    op = prod(Qop(p, a, 1), Qop(p, a, 2))
    for r in range(5, R + 1):
        v = vp_res(apply(op, d, r), p, M)
        check("D4 p|n shifted Q2Q1 >= 3(r+u)-4 (r>=5)", f"p={p} s={step} m={m} n={n} r={r} v={v}", v >= 3 * (r + u) - 4, v)
    v4 = vp_res(apply(op, d, 4), p, M)
    check("D4 p|n r=4 unshifted bound 3r-4 (info: shifted value recorded)", f"s={step} v={v4} shifted target={3 * (4 + u) - 4}", v4 >= 8, v4)
    # exactness of the shift: Delta_r(n) == Delta_{r+u}(n/p^u) for r >= 1
    d_prim = deltas_res(p, step, m, n // p ** u, R + u, M)
    check("D4 shift identity Delta_r(n)=Delta_{r+u}(n')", f"s={step}", all((d[r] - d_prim[r + u]) % p ** M == 0 for r in range(1, R + 1)))

# D3Q3Q2Q1 at degree 7, p=5 step 4, m=1 (residues)
d = deltas_res(5, 4, 1, 1, 7, 22)
op = prod(Qop(5, -2, 1), Qop(5, -2, 2), Qop(5, -2, 3), Dop(5, 3))
v = vp_res(apply(op, d, 7), 5, 22)
check("D5 D3Q3Q2Q1 >= 4r-10 at r=7 (p=5 step 4 m=1)", f"v={v}", v >= 18, v)

# =========================================================== E. step 6 split traces, step 5 control
a6 = trace(7, 6)
d = deltas_res(7, 6, -1, 1, 5, 18)
v = vp_res(apply(prod(Qop(7, a6, 1), Qop(7, a6, 2)), d, 4), 7, 18)
check("E1 step 6 single-trace Q2Q1 fails at (7,-1,1,4)", f"a={a6} v={v} (<8)", v == 5, v)
for r in (4, 5):
    v = vp_res(apply(prod(Qop(7, a6, 1), Qop(7, -a6, 1)), d, r), 7, 18)
    check("E1 step 6 split pair Q1(a)Q1(-a) >= 2r-2", f"r={r} v={v}", v >= 2 * r - 2, v)
d = deltas_res(7, 5, -1, 1, 5, 14)
for r in (4, 5):
    v = vp_res(apply([1, 0, 0, 0, 7 ** 6], d, r), 7, 14)
    check("E2 step 5 control 1+p^6L^4 >= 2r-2 (p=7)", f"r={r} v={v}", v >= 2 * r - 2, v)

# =========================================================== report
groups = {}
for g, name, ok, det in RESULTS:
    t = groups.setdefault(g, [0, 0])
    t[0] += 1
    t[1] += 0 if ok else 1
for g, name, ok, det in RESULTS:
    if not ok:
        print("FAIL", g, "|", name, "|", det)
for g in groups:
    print(f"{g}: {groups[g][0]} tests, {groups[g][1]} failures")
total = len(RESULTS)
fails = sum(1 for r in RESULTS if not r[2])
print(f"TOTAL {total} FAILURES {fails}")
print(f"runtime {time.perf_counter() - T0:.2f}s", file=sys.stderr)
sys.exit(1 if fails else 0)
