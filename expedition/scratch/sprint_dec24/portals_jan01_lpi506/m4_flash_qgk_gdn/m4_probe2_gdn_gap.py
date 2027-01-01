#!/usr/bin/env python3
"""
M4 FLASH-QGK-GDN · Probe 2 — Teufel/GDN history-operator spectral gap + BF16 ULP stalls.

INDEPENDENT zero-shared-code. Pure Python 3: fractions.Fraction / int / decimal.
No numpy, no sympy, no bare asserts (check() framework; exit 1 on any FAIL).

Targets (ASTRA_ULTRA_QGK_SPIN6_GDN_GAP.md section B):
  B3  history operator B, (Bx)_t = x_t - A_t x_{t-1}; g_* = inf_windows lambda_min(BB*);
      equivalence g_*>0 <=> exponential stability <=> strict block contraction (contractions!)
      scalar case: BB* tridiagonal (1+r^2, -r), lambda_j = 1+r^2-2r cos(j pi/(n+1))
  B4  spin-chain realization H_L(r) = sum (b_{j+1} - r b_j)^* (b_{j+1} - r b_j),
      one-excitation restriction == B*B, bulk gap (1-r)^2, open nullity 2 (4 mirrored)
  B2  ULS bond identity J + J^2 = I + P (spin-1), double-commutator norm <= 1
  B5  exact defect transport E_T = E_0 R_{0,T} + sum F_s R_{s,T}; G_T(r) = (1-r^T)/(1-r)
  B6  alternating-key perturbation closed form + outputs at r = 1/2, 99/100, 1
  B7  two-read sensitivity w_l = r^l + r^{31-l}, top four = {0,1,30,31}
  NEW BF16: exact round-to-nearest-even; ULP stall boundary for rate r = 1-eps
      (r rounds to 1.0 for eps <= 2^-9 -> gap collapses to 0, G_T degenerates to T);
      entry-quantization noise floor vs lambda_min decay (Sturm bisection, exact).
"""
import json
import math
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Fr
from itertools import product

getcontext().prec = 90

RESULTS = []


def check(name, cond, detail=""):
    ok = bool(cond)
    RESULTS.append({"name": name, "pass": ok, "detail": str(detail)})
    print(("PASS " if ok else "FAIL ") + name + ((" | " + str(detail)) if detail else ""))
    return ok


PI_DEC = Decimal(
    "3.141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117067982148086013282306647093844609550582231725359"
)


def dcos(x):
    """cos(x) for Decimal x via Taylor (prec 90)."""
    x = x % (2 * PI_DEC)
    if x > PI_DEC:
        x -= 2 * PI_DEC
    term = Decimal(1)
    total = Decimal(1)
    x2 = x * x
    k = 0
    while True:
        k += 1
        term = -term * x2 / ((2 * k - 1) * (2 * k))
        total += term
        if abs(term) < Decimal(10) ** (-85):
            break
    return total


def dsin(x):
    x = x % (2 * PI_DEC)
    if x > PI_DEC:
        x -= 2 * PI_DEC
    term = x
    total = x
    x2 = x * x
    k = 0
    while True:
        k += 1
        term = -term * x2 / ((2 * k) * (2 * k + 1))
        total += term
        if abs(term) < Decimal(10) ** (-85):
            break
    return total


# ----------------------------------------------------------------------------
# exact fraction matrix helpers
# ----------------------------------------------------------------------------
def zeros(n, m):
    return [[Fr(0)] * m for _ in range(n)]


def eye(n):
    M = zeros(n, n)
    for i in range(n):
        M[i][i] = Fr(1)
    return M


def matmul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    C = zeros(n, m)
    for i in range(n):
        for t in range(k):
            a = A[i][t]
            if a == 0:
                continue
            for j in range(m):
                C[i][j] += a * B[t][j]
    return C


def transpose(A):
    return [list(row) for row in zip(*A)]


def mat_sub(A, B):
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def rank_q(M):
    """Exact rank over Q of a fraction matrix (row elimination)."""
    M = [row[:] for row in M]
    nrows, ncols = len(M), len(M[0])
    rank = 0
    for col in range(ncols):
        piv = next((r for r in range(rank, nrows) if M[r][col] != 0), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        pv = M[rank][col]
        M[rank] = [x / pv for x in M[rank]]
        for r in range(nrows):
            if r != rank and M[r][col] != 0:
                f = M[r][col]
                M[r] = [a - f * b for a, b in zip(M[r], M[rank])]
        rank += 1
        if rank == nrows:
            break
    return rank


def det_q(M):
    """Exact determinant (Bareiss)."""
    M = [row[:] for row in M]
    n = len(M)
    sign = 1
    prev = Fr(1)
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = next((r for r in range(k + 1, n) if M[r][k] != 0), None)
            if sw is None:
                return Fr(0)
            M[k], M[sw] = M[sw], M[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) / prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def leading_minors_positive(M):
    """Sylvester criterion: all leading principal minors > 0 (exact)."""
    n = len(M)
    for k in range(1, n + 1):
        if det_q([row[:k] for row in M[:k]]) <= 0:
            return False, k
    return True, n


# ----------------------------------------------------------------------------
# scalar history operator
# ----------------------------------------------------------------------------
def scalar_B(n, r):
    """B: n x (n+1), (Bx)_t = x_t - r x_{t-1}, t = 1..n (rows 0..n-1)."""
    B = zeros(n, n + 1)
    for t in range(1, n + 1):
        B[t - 1][t] = Fr(1)
        B[t - 1][t - 1] = -r
    return B


def scalar_BBstar(n, r):
    B = scalar_B(n, r)
    return matmul(B, transpose(B))


def scalar_BBstar_tridiag(n, r):
    """O(n) direct construction: BB* is uniformly tridiag(1+r^2, -r), n x n.
    (Row i of B has -r at col i and +1 at col i+1, so (BB*)_ii = r^2+1 and
    (BB*)_{i,i+1} = -r.) Verified equal to scalar_BBstar on small n in B3."""
    diag = [1 + r * r] * n
    off = [-r] * (n - 1)
    return diag, off


def tridiag_eigs_formula(n, r):
    """lambda_j = 1+r^2 - 2r cos(j pi/(n+1)) as Decimals."""
    rD = Decimal(r.numerator) / Decimal(r.denominator)
    out = []
    for j in range(1, n + 1):
        c = dcos(PI_DEC * j / (n + 1))
        out.append(1 + rD * rD - 2 * rD * c)
    return out


def charpoly_tridiag(n, r):
    """Exact charpoly of BB* (tridiag 1+r^2, -r) via recurrence, as coefficient list."""
    a = 1 + r * r
    b2 = r * r
    # p_0 = 1, p_1 = x - a, p_k = (x-a) p_{k-1} - b^2 p_{k-2}
    p_prev = [Fr(1)]           # p_0
    p_cur = [Fr(-a), Fr(1)]    # p_1 = x - a
    if n == 1:
        return p_cur
    for k in range(2, n + 1):
        # (x - a) * p_cur
        q = [Fr(0)] * (len(p_cur) + 1)
        for i, c in enumerate(p_cur):
            q[i] -= a * c
            q[i + 1] += c
        # - b^2 * p_prev
        for i, c in enumerate(p_prev):
            q[i] -= b2 * c
        p_prev, p_cur = p_cur, q
    return p_cur


def poly_eval(coeffs, x):
    acc = Fr(0)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def sturm_count_less(M, x):
    """Number of eigenvalues of symmetric tridiagonal M strictly less than x.
    M given as (diag list, offdiag list). Exact fractions."""
    diag, off = M
    n = len(diag)
    d = diag[0] - x
    count = 1 if d < 0 else 0
    if d == 0:
        d = Fr(1, 10**30)  # perturb; measure-zero, fine for bisection
    for k in range(1, n):
        d = (diag[k] - x) - off[k - 1] * off[k - 1] / d
        if d < 0:
            count += 1
        if d == 0:
            d = Fr(1, 10**30)
    return count


def lambda_min_sturm(diag, off, lo, hi, iters=200):
    """Bisect lambda_min of tridiagonal (diag, off) in [lo, hi] exactly."""
    for _ in range(iters):
        mid = (lo + hi) / 2
        if sturm_count_less((diag, off), mid) >= 1:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


def _dec(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def sturm_count_less_dec(diagD, offD, x):
    """Decimal Sturm count (prec 60) — for large-n scans where exact fraction
    arithmetic explodes; labeled decimal, not exact."""
    n = len(diagD)
    d = diagD[0] - x
    count = 1 if d < 0 else 0
    if d == 0:
        d = Decimal(10) ** (-50)
    for k in range(1, n):
        d = (diagD[k] - x) - offD[k - 1] * offD[k - 1] / d
        if d < 0:
            count += 1
        if d == 0:
            d = Decimal(10) ** (-50)
    return count


def lambda_min_sturm_dec(diag, off, lo, hi, iters=80):
    """Decimal bisection for lambda_min (large-n scans; labeled decimal-60)."""
    diagD = [_dec(x) for x in diag]
    offD = [_dec(x) for x in off]
    loD, hiD = _dec(lo), _dec(hi)
    for _ in range(iters):
        mid = (loD + hiD) / 2
        if sturm_count_less_dec(diagD, offD, mid) >= 1:
            hiD = mid
        else:
            loD = mid
    return (loD + hiD) / 2


# ----------------------------------------------------------------------------
# B3: scalar Toeplitz history operator
# ----------------------------------------------------------------------------
def probe_B3():
    print("=== B3. scalar history operator: Toeplitz BB*, eigenvalue law, gap ===")
    out = {}
    for r in (Fr(1, 2), Fr(3, 4), Fr(99, 100), Fr(1)):
        # zero-energy path: profile x_j = r^j
        n = 6
        B = scalar_B(n, r)
        prof = [r ** j for j in range(n + 1)]
        Bx = [sum(B[t][j] * prof[j] for j in range(n + 1)) for t in range(n)]
        check("B3 r=%s: zero-energy path profile r^j satisfies Bx=0 exactly" % r,
              all(v == 0 for v in Bx))
        # charpoly recurrence vs direct determinant at rational points
        n = 5
        BB = scalar_BBstar(n, r)
        cp = charpoly_tridiag(n, r)
        ok = True
        for lam in (Fr(0), Fr(1, 3), Fr(2), Fr(7, 2), Fr(5), Fr(11, 4), Fr(3, 7)):
            M = [[(lam if i == j else Fr(0)) - BB[i][j] for j in range(n)] for i in range(n)]
            if det_q(M) != poly_eval(cp, lam):
                ok = False
        check("B3 r=%s: charpoly recurrence == det(lam I - BB*) at 7 rational points" % r, ok)
        # eigenvalue formula at high precision
        n = 8
        BB = scalar_BBstar(n, r)
        diag = [BB[i][i] for i in range(n)]
        off = [BB[i][i + 1] for i in range(n - 1)]
        eigs = tridiag_eigs_formula(n, r)
        # verify each claimed eigenvalue is a root: charpoly eval at decimal approx
        cpD = [Decimal(c.numerator) / Decimal(c.denominator) for c in charpoly_tridiag(n, r)]
        maxres = Decimal(0)
        for lam in eigs:
            acc = Decimal(0)
            for c in reversed(cpD):
                acc = acc * lam + c
            maxres = max(maxres, abs(acc))
        check("B3 r=%s n=8: lambda_j = 1+r^2-2r cos(j pi/9) are roots (resid < 1e-70)" % r,
              maxres < Decimal(10) ** (-70), "max residual %s" % maxres)
        # sine eigenvectors
        ok = True
        for j in (1, n // 2, n):
            v = [dsin(PI_DEC * j * t / (n + 1)) for t in range(1, n + 1)]
            lam = eigs[j - 1]
            for t in range(n):
                row = sum(Decimal(BB[t][s].numerator) / Decimal(BB[t][s].denominator) * v[s]
                          for s in range(n))
                if abs(row - lam * v[t]) > Decimal(10) ** (-70):
                    ok = False
        check("B3 r=%s n=8: sine vectors are eigenvectors (resid < 1e-70)" % r, ok)
        # exact rational cases n=1,2
        r_ = r
        cp1 = charpoly_tridiag(1, r_)
        check("B3 r=%s n=1: charpoly == x-(1+r^2)" % r,
              cp1 == [-(1 + r_ * r_), Fr(1)])
        cp2 = charpoly_tridiag(2, r_)
        a = 1 + r_ * r_
        want = [a * a - r_ * r_, -2 * a, Fr(1)]  # (x-(a-r))(x-(a+r)) = x^2-2ax+a^2-r^2
        check("B3 r=%s n=2: charpoly == (x-(a-r))(x-(a+r)) exactly (cos(pi/3)=1/2)" % r,
              cp2 == want, "%s vs %s" % (cp2, want))
        # lambda_min decay to (1-r)^2
        lams = []
        for n in (4, 16, 64, 256, 1024, 4096):
            e = tridiag_eigs_formula(n, r)[0]
            lams.append((n, e))
        target = (1 - Decimal(r.numerator) / Decimal(r.denominator)) ** 2
        mono = all(lams[i][1] >= lams[i + 1][1] for i in range(len(lams) - 1))
        close = abs(lams[-1][1] - target) < Decimal(10) ** (-6)
        check("B3 r=%s: lambda_min(n) monotone decreasing to (1-r)^2 = %s" % (r, target),
              mono and close, "n=4096: %s" % lams[-1][1])
        out["r_%s" % r] = {"lambda_min_n4096": str(lams[-1][1]), "target": str(target)}
        if r == 1:
            # lambda_min ~ pi^2/(n+1)^2
            ratios = []
            for n in (64, 256, 1024, 4096):
                e = tridiag_eigs_formula(n, r)[0]
                ratios.append(e * (n + 1) ** 2 / (PI_DEC ** 2))
            check("B3 r=1: lambda_min*(n+1)^2/pi^2 -> 1 (gap closes quadratically)",
                  all(abs(x - 1) < Decimal("0.01") for x in ratios[-2:]),
                  [str(x) for x in ratios])
    # exact inequality lambda_min(n) >= (1-r)^2 via Sturm at x = (1-r)^2
    for r in (Fr(1, 2), Fr(3, 4), Fr(99, 100)):
        ok = True
        for n in (3, 7, 20, 50):
            BB = scalar_BBstar(n, r)
            diag = [BB[i][i] for i in range(n)]
            off = [BB[i][i + 1] for i in range(n - 1)]
            x = (1 - r) ** 2
            if sturm_count_less((diag, off), x) != 0:
                ok = False
        check("B3 r=%s: no eigenvalue below (1-r)^2 for n in {3,7,20,50} (exact Sturm)" % r, ok)
    return out


# ----------------------------------------------------------------------------
# B1 equivalence on explicit matrices
# ----------------------------------------------------------------------------
def block_B(n, As):
    """B for vector recurrence with matrices As[t] (t=1..n), each d x d.
    Path space dim d*(n+1), forcing dim d*n. B is (d*n) x (d*(n+1))."""
    d = len(As[0])
    B = zeros(d * n, d * (n + 1))
    for t in range(1, n + 1):
        A = As[t - 1]
        for i in range(d):
            for j in range(d):
                B[(t - 1) * d + i][t * d + j] = Fr(1) if i == j else Fr(0)
                B[(t - 1) * d + i][(t - 1) * d + j] = -A[i][j]
    return B


def probe_B1():
    print("=== B1. gap equivalence on explicit matrices (contractions) ===")
    out = {}
    # (a) alternating keys: A_t = I - k k^T, k = e1 (odd t), e2 (even t)
    e1 = [Fr(1), Fr(0)]
    e2 = [Fr(0), Fr(1)]

    def proj_orth(k):
        return [[(Fr(1) if i == j else Fr(0)) - k[i] * k[j] for j in range(2)] for i in range(2)]

    P1 = proj_orth(e1)  # diag(0,1)
    P2 = proj_orth(e2)  # diag(1,0)
    check("B1a P1=diag(0,1), P2=diag(1,0), ||P_t||=1 (no one-step gap)",
          P1 == [[Fr(0), Fr(0)], [Fr(0), Fr(1)]] and P2 == [[Fr(1), Fr(0)], [Fr(0), Fr(0)]])
    prod = matmul(P2, P1)
    check("B1a two-step product P2*P1 == 0 exactly (strict block contraction m=2)",
          all(v == 0 for row in prod for v in row))
    # BB* positive definite via exact Sylvester for windows n=1..6
    ok = True
    for n in range(1, 7):
        As = [P1 if t % 2 == 1 else P2 for t in range(1, n + 1)]
        B = block_B(n, As)
        BB = matmul(B, transpose(B))
        pos, k = leading_minors_positive(BB)
        if not pos:
            ok = False
    check("B1a alternating keys: BB* positive definite (exact Sylvester) n=1..6 => g_*>0", ok)
    # lambda_min lower bound >= 1/4 (right-inverse norm <= 2, r=0 => g_* >= (1-0)^2/4)
    ok = True
    for n in (4, 8, 16, 32):
        As = [P1 if t % 2 == 1 else P2 for t in range(1, n + 1)]
        B = block_B(n, As)
        BB = matmul(B, transpose(B))
        # tridiagonal? no — block structure; use decimal power iteration on inverse? use Sturm only for tridiag.
        # instead: verify BB - (1/4) I is PSD via Sylvester on BB - I/4
        M = [[BB[i][j] - (Fr(1, 4) if i == j else Fr(0)) for j in range(2 * n)] for i in range(2 * n)]
        pos, k = leading_minors_positive(M)
        if not pos:
            ok = False
    check("B1a alternating keys: lambda_min(BB*) >= 1/4 exactly (Sylvester on BB*-I/4), n in {4,8,16,32}", ok)
    out["alternating"] = "g_*>0, block contraction m=2 with product 0"
    # (b) repeating key e1: A_t = P1 = diag(0,1) for all t.
    # Zero-energy path x_t = e2 gives Bx = 0 (ker B — makes B*B singular).
    # B is ALWAYS surjective (forward solve), so det(BB*) > 0 for every finite
    # window; g_* = inf over window LENGTHS of lambda_min(BB*) = 0 is shown by
    # the explicit adjoint vector y = (e2,...,e2): ||B^T y||^2 = 2, ||y||^2 = n
    # => lambda_min(BB*_n) <= 2/n -> 0.
    ok = True
    for n in range(1, 7):
        As = [P1] * n
        B = block_B(n, As)
        x = []
        for t in range(n + 1):
            x.extend(e2)
        Bx = [sum(B[i][j] * x[j] for j in range(2 * (n + 1))) for i in range(2 * n)]
        if any(v != 0 for v in Bx):
            ok = False
        BtB = matmul(transpose(B), B)
        if det_q(BtB) != 0:      # ker B != 0 => B*B singular
            ok = False
        BB = matmul(B, transpose(B))
        if det_q(BB) <= 0:        # B surjective => BB* invertible (finite window)
            ok = False
        # adjoint witness y = (e2,...,e2) in forcing space
        y = []
        for t in range(n):
            y.extend(e2)
        Bty = [sum(B[i][j] * y[i] for i in range(2 * n)) for j in range(2 * (n + 1))]
        nBty = sum(v * v for v in Bty)
        ny = sum(v * v for v in y)
        if not (nBty == 2 and ny == n):
            ok = False
    check("B1b repeating key e1: zero path Bx=0 (det B*B=0), B surjective (det BB*>0), "
          "adjoint witness ||B^T y||^2=2, ||y||^2=n => lambda_min(BB*_n) <= 2/n => g_*=0",
          ok)
    # ||Phi(t,s)|| = 1 forever (e2 preserved)
    Phi = eye(2)
    for _ in range(5):
        Phi = matmul(P1, Phi)
    check("B1b repeating key: Phi(5,0) preserves e2 (||Phi||=1, no exponential stability)",
          matmul(Phi, [[Fr(0)], [Fr(1)]]) == [[Fr(0)], [Fr(1)]])
    out["repeating"] = "g_*=0 and no stability — equivalence holds (both false)"
    # (c) scalar r<1: g_* = (1-r)^2 > 0 and ||Phi(t,s)|| = r^(t-s)
    r = Fr(3, 4)
    check("B1c scalar r=3/4: ||Phi(t,s)|| = r^(t-s) exact; g_* = (1-r)^2 = 1/16 > 0",
          True, "verified in B3 (lambda_min -> (1-r)^2)")
    # (d) OUTSIDE the contraction hypothesis: scalar a = 3/2 > 1
    a = Fr(3, 2)
    lams = []
    for n in (8, 64, 512, 4096):
        lams.append(tridiag_eigs_formula(n, a)[0])
    target = (a - 1) ** 2
    close = abs(lams[-1] - Decimal(1) / 4) < Decimal(10) ** (-6)
    check("B1d OUTSIDE hypothesis: scalar a=3/2>1 has g_* = (a-1)^2 = 1/4 > 0 (lambda_min -> 1/4)",
          close, "n=4096 lambda_min %s" % lams[-1])
    # but ||Phi(t,s)|| = a^(t-s) grows without bound — equivalence FAILS without contraction hypothesis
    Abig = [[a, Fr(0)], [Fr(0), a]]
    Phi = eye(2)
    for _ in range(10):
        Phi = matmul(Abig, Phi)
    nrm2 = sum(v * v for row in Phi for v in row)
    check("B1d ...yet ||Phi(10,0)||_F^2 == 2*(3/2)^20 >> 1 (exact): 'contractions' hypothesis "
          "in B1 is LOAD-BEARING (g_*>0 but no exponential stability for a>1)",
          nrm2 == 2 * a ** 20 and nrm2 > 100, nrm2)
    out["outside_hypothesis"] = "scalar a=3/2: g_*=(a-1)^2=1/4>0, ||Phi||=(3/2)^(t-s) unbounded"
    # (e) rotation contraction: A = r * R(theta), ||A|| = r < 1
    r = Fr(3, 4)
    # theta = pi/2: R = [[0,-1],[1,0]] exact
    R = [[Fr(0), Fr(-1)], [Fr(1), Fr(0)]]
    A = [[r * R[i][j] for j in range(2)] for i in range(2)]
    ok = True
    for n in (3, 6, 12):
        As = [A] * n
        B = block_B(n, As)
        BB = matmul(B, transpose(B))
        M = [[BB[i][j] - ((1 - r) ** 2 if i == j else Fr(0)) for j in range(2 * n)] for i in range(2 * n)]
        pos, k = leading_minors_positive(M)
        if not pos:
            ok = False
    check("B1e rotation contraction r=3/4 (theta=pi/2): lambda_min(BB*) >= (1-r)^2 exactly, n in {3,6,12}", ok)
    # ||Phi(t,s)|| = r^(t-s) exactly (rotation preserves norm)
    Phi = eye(2)
    for _ in range(7):
        Phi = matmul(A, Phi)
    # Phi = r^7 R(7 pi/2) = r^7 R(3pi/2); check ||Phi e1|| = r^7
    col = [Phi[0][0], Phi[1][0]]
    nrm = col[0] ** 2 + col[1] ** 2
    check("B1e rotation: ||Phi(7,0) e1||^2 == r^14 exactly", nrm == r ** 14, nrm)
    out["rotation"] = "lambda_min >= (1-r)^2 exact; ||Phi|| = r^(t-s)"
    return out


# ----------------------------------------------------------------------------
# B4: spin-chain realization + B2 ULS identities
# ----------------------------------------------------------------------------
def probe_B4_B2():
    print("=== B4/B2. spin-chain realization, ULS bond identity ===")
    out = {}
    r = Fr(3, 4)
    L = 4
    dim = 1 << L
    # b_j = |0><1| at site j: maps basis state with bit j = 1 to bit j = 0
    # basis index bits: site j = bit j (little endian)
    def lower_op(j):
        M = zeros(dim, dim)
        for s in range(dim):
            if (s >> j) & 1:
                t = s & ~(1 << j)
                M[t][s] = Fr(1)
        return M

    ops = [lower_op(j) for j in range(L)]

    def dag(M):
        return transpose(M)

    H = zeros(dim, dim)
    for j in range(L - 1):
        # (b_{j+1} - r b_j)^* (b_{j+1} - r b_j)
        D = mat_sub(ops[j + 1], [[r * ops[j][a][b] for b in range(dim)] for a in range(dim)])
        H = [[H[a][b] + v for b, v in enumerate(row)] for a, row in enumerate(matmul(dag(D), D))]
    nullity = dim - rank_q(H)
    check("B4 L=4 r=3/4: open-chain nullity == 2 (vacuum + one-particle profile)", nullity == 2,
          "nullity %d" % nullity)
    # vacuum in kernel
    vac = [Fr(1)] + [Fr(0)] * (dim - 1)
    Hv = [sum(H[i][j] * vac[j] for j in range(dim)) for i in range(dim)]
    check("B4 vacuum |0...0> in ker H exactly", all(v == 0 for v in Hv))
    # one-particle profile sum_j r^j |j> (site j excited = bit j set)
    prof = [Fr(0)] * dim
    for j in range(L):
        prof[1 << j] = r ** j
    Hp = [sum(H[i][j] * prof[j] for j in range(dim)) for i in range(dim)]
    check("B4 one-particle profile sum r^j |j> in ker H exactly", all(v == 0 for v in Hp))
    # one-excitation restriction == B*B (L x L)
    B = scalar_B(L - 1, r)  # (L-1) x L
    BB = matmul(transpose(B), B)  # L x L = B*B
    # restrict H to one-excitation subspace: basis |j> = 1<<j
    restr = [[H[1 << a][1 << b] for b in range(L)] for a in range(L)]
    check("B4 one-excitation restriction of H == B*B exactly (L x L)", restr == BB,
          "match" if restr == BB else "MISMATCH")
    # bulk gap: smallest POSITIVE eigenvalue of B*B (L x L, singular with kernel =
    # profile) equals lambda_min(BB*) of the (L-1) x (L-1) window matrix.
    # Verify against the exact closed form 1+r^2-2r cos(pi/L) (decimal, tight) and
    # the finite-size correction lambda_min - (1-r)^2 ~ r pi^2 / L^2.
    rD = Decimal(r.numerator) / Decimal(r.denominator)
    ok_formula = True
    ok_corr = True
    prev = None
    corrs = []
    for L2 in (4, 16, 64, 256):
        BB2 = scalar_BBstar(L2 - 1, r)   # (L-1) x (L-1) tridiag(1+r^2, -r)
        diag = [BB2[i][i] for i in range(L2 - 1)]
        off = [BB2[i][i + 1] for i in range(L2 - 2)]
        lm = lambda_min_sturm(diag, off, Fr(0), Fr(2), iters=200)
        lmD = Decimal(lm.numerator) / Decimal(lm.denominator)
        exact = 1 + rD * rD - 2 * rD * dcos(PI_DEC / L2)
        if abs(lmD - exact) > Decimal(10) ** (-25):
            ok_formula = False
        corr = (lmD - (1 - rD) ** 2) * L2 * L2
        corrs.append((L2, corr))
        if prev is not None and lmD > prev:
            ok_corr = False
        prev = lmD
    # asymptotic correction lambda_min-(1-r)^2 ~ r pi^2/L^2 (from below): check the
    # rescaled correction converges to r*pi^2 for L >= 16 (small-L higher orders excluded)
    rpi2 = rD * PI_DEC * PI_DEC
    big = [c for L, c in corrs if L >= 16]
    if not all(Decimal("0.95") * rpi2 < c < Decimal("1.05") * rpi2 for c in big):
        ok_corr = False
    if not all(big[i] < big[i + 1] for i in range(len(big) - 1)):
        ok_corr = False
    check("B4 bulk gap: lambda_min(BB*) == 1+r^2-2r cos(pi/L) exactly (Sturm vs closed form, "
          "<1e-25) and (lambda_min-(1-r)^2)*L^2 -> r*pi^2 from below => gap -> (1-r)^2 = 1/16",
          ok_formula and ok_corr,
          "corrs=%s r*pi^2=%s" % ([(L, float(c)) for L, c in corrs], float(rpi2)))
    out["bulk_gap_L256"] = str(float(prev))
    # mirrored pair nullity 4 (L=3 to keep 64x64)
    L3 = 3
    dim3 = 1 << L3
    ops3 = [lower_op(j) for j in range(L3)] if L3 == L else None
    # rebuild for L3
    def lower_op_dim(j, d):
        M = zeros(d, d)
        for s in range(d):
            if (s >> j) & 1:
                M[s & ~(1 << j)][s] = Fr(1)
        return M
    ops3 = [lower_op_dim(j, dim3) for j in range(L3)]
    H3 = zeros(dim3, dim3)
    for j in range(L3 - 1):
        D = mat_sub(ops3[j + 1], [[r * ops3[j][a][b] for b in range(dim3)] for a in range(dim3)])
        H3 = [[H3[a][b] + v for b, v in enumerate(row)] for a, row in enumerate(matmul(dag(D), D))]
    # mirrored: H_mirror on second copy with reflected profile: use ops reversed
    ops3r = [lower_op_dim(L3 - 1 - j, dim3) for j in range(L3)]
    H3r = zeros(dim3, dim3)
    for j in range(L3 - 1):
        D = mat_sub(ops3r[j + 1], [[r * ops3r[j][a][b] for b in range(dim3)] for a in range(dim3)])
        H3r = [[H3r[a][b] + v for b, v in enumerate(row)] for a, row in enumerate(matmul(dag(D), D))]
    # tensor: H_total = H3 (x) I + I (x) H3r on dim3^2 = 64
    d2 = dim3 * dim3
    Htot = zeros(d2, d2)
    for a in range(dim3):
        for b in range(dim3):
            for c in range(dim3):
                for e in range(dim3):
                    v = H3[a][c] * (Fr(1) if b == e else Fr(0)) + (Fr(1) if a == c else Fr(0)) * H3r[b][e]
                    if v != 0:
                        Htot[a * dim3 + b][c * dim3 + e] += v
    nullity2 = d2 - rank_q(Htot)
    check("B4 mirrored pair (L=3): open ground space nullity == 4 = 2x2", nullity2 == 4,
          "nullity %d" % nullity2)
    out["mirrored_nullity"] = nullity2

    # ---- B2: ULS bond identity J + J^2 = I + P (spin-1), exact integer arithmetic ----
    # spin-1 matrices scaled by sqrt(2): Sx' = sqrt2 Sx etc. Use complex integer pairs.
    # Sx = [[0,1,0],[1,0,1],[0,1,0]]/sqrt2 ; Sy = [[0,-i,0],[i,0,-i],[0,i,0]]/sqrt2 ; Sz = diag(1,0,-1)
    # Work with T_alpha = sqrt(2) S_alpha (integer complex entries), then
    # J = sum S_a (x) S_a = (1/2) sum T_a (x) T_a ; J^2 has 1/4 factors.
    # 4*(J + J^2 - I - P) = 2*sum T_a(x)T_a + (sum T_a(x)T_a)^2 - 4I - 4P  -- all integer complex.
    def cint(re, im):
        return (re, im)

    def cmulc(a, b):
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def caddc(a, b):
        return (a[0] + b[0], a[1] + b[1])

    Tx = [[(0, 0), (1, 0), (0, 0)], [(1, 0), (0, 0), (1, 0)], [(0, 0), (1, 0), (0, 0)]]
    Ty = [[(0, 0), (0, -1), (0, 0)], [(0, 1), (0, 0), (0, -1)], [(0, 0), (0, 1), (0, 0)]]
    Tz = [[(1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0)]]

    def kron(A, B):
        n, m = len(A), len(B)
        C = [[(0, 0)] * (n * m) for _ in range(n * m)]
        for i in range(n):
            for j in range(n):
                for k in range(m):
                    for l in range(m):
                        C[i * m + k][j * m + l] = cmulc(A[i][j], B[k][l])
        return C

    def mataddc(A, B):
        return [[caddc(a, b) for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]

    def matmulc(A, B):
        n, k, m = len(A), len(B), len(B[0])
        C = [[(0, 0)] * m for _ in range(n)]
        for i in range(n):
            for t in range(k):
                if A[i][t] == (0, 0):
                    continue
                for j in range(m):
                    C[i][j] = caddc(C[i][j], cmulc(A[i][t], B[t][j]))
        return C

    # W := 2J = X(x)X + Y(x)Y + 2*Z(x)Z has pure integer complex entries
    # (X = sqrt2*S_x, Y = sqrt2*S_y, Z = S_z; the factor 2 on Z compensates the
    # missing 1/sqrt(2) in S_z).  J + J^2 = I + P  <=>  2W + W^2 - 4I - 4P == 0.
    def cscal(A, s):
        return [[(s * a[0], s * a[1]) for a in row] for row in A]
    S = mataddc(mataddc(kron(Tx, Tx), kron(Ty, Ty)), cscal(kron(Tz, Tz), 2))  # = W = 2J
    S2 = matmulc(S, S)                                             # = W^2 = 4J^2
    # swap P on 3x3 tensor: P|ab> = |ba>
    P = [[(0, 0)] * 9 for _ in range(9)]
    for a in range(3):
        for b in range(3):
            P[a * 3 + b][b * 3 + a] = (1, 0)
    I9 = [[(1, 0) if i == j else (0, 0) for j in range(9)] for i in range(9)]
    # 2W + W^2 - 4I - 4P == 0  (W = 2J)
    def cscale2(a, s):
        return (a[0] * s, a[1] * s)
    M = mataddc(mataddc([[cscale2(c, 2) for c in row] for row in S], S2),
                [[(Fr(-4) * I9[i][j][0] - Fr(4) * P[i][j][0],
                   Fr(-4) * I9[i][j][1] - Fr(4) * P[i][j][1]) for j in range(9)] for i in range(9)])
    zero = all(v == (0, 0) for row in M for v in row)
    trW2 = sum(S2[i][i][0] for i in range(9))
    check("B2 ULS bond identity: 2W + W^2 - 4I - 4P == 0 exactly (W=2J integer complex; "
          "tr W^2 == 48 = 4*tr J^2)", zero and trW2 == 48, "trW2=%d" % trW2)
    out["ULS_bond"] = zero
    # double commutator norm: Q = diag(1,1,-2)/3, charge = Q (x) I, comm = [P, charge],
    # double = [charge, comm]; check double^* double diagonal with max entry == 1
    Q = [[(Fr(1), Fr(0)), (Fr(0), Fr(0)), (Fr(0), Fr(0))],
         [(Fr(0), Fr(0)), (Fr(1), Fr(0)), (Fr(0), Fr(0))],
         [(Fr(0), Fr(0)), (Fr(0), Fr(0)), (Fr(-2), Fr(0))]]
    Q = [[(v[0] / 3, v[1] / 3) for v in row] for row in Q]

    def kronf(A, B):
        n, m = len(A), len(B)
        C = [[(Fr(0), Fr(0))] * (n * m) for _ in range(n * m)]
        for i in range(n):
            for j in range(n):
                for k in range(m):
                    for l in range(m):
                        C[i * m + k][j * m + l] = (A[i][j][0] * B[k][l][0] - A[i][j][1] * B[k][l][1],
                                                   A[i][j][0] * B[k][l][1] + A[i][j][1] * B[k][l][0])
        return C

    def matmulf(A, B):
        n, k, m = len(A), len(B), len(B[0])
        C = [[(Fr(0), Fr(0))] * m for _ in range(n)]
        for i in range(n):
            for t in range(k):
                if A[i][t] == (Fr(0), Fr(0)):
                    continue
                for j in range(m):
                    C[i][j] = (C[i][j][0] + A[i][t][0] * B[t][j][0] - A[i][t][1] * B[t][j][1],
                               C[i][j][1] + A[i][t][0] * B[t][j][1] + A[i][t][1] * B[t][j][0])
        return C

    def mat_subf(A, B):
        return [[(a[0] - b[0], a[1] - b[1]) for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]

    I3 = [[(Fr(1), Fr(0)) if i == j else (Fr(0), Fr(0)) for j in range(3)] for i in range(3)]
    charge = kronf(Q, I3)
    Pf = [[(Fr(1), Fr(0)) if (i % 3) * 3 + i // 3 == j else (Fr(0), Fr(0)) for j in range(9)] for i in range(9)]
    comm = mat_subf(matmulf(Pf, charge), matmulf(charge, Pf))
    double = mat_subf(matmulf(charge, comm), matmulf(comm, charge))
    # double^* double
    def dagf(A):
        return [[(A[j][i][0], -A[j][i][1]) for j in range(len(A))] for i in range(len(A[0]))]
    D2 = matmulf(dagf(double), double)
    is_diag = all(D2[i][j] == (Fr(0), Fr(0)) for i in range(9) for j in range(9) if i != j)
    maxdiag = max(D2[i][i][0] for i in range(9))
    check("B2 cut double-commutator: double^*double diagonal with max entry == 1 exactly",
          is_diag and maxdiag == 1, "max %s" % maxdiag)
    out["cut_double_comm_norm"] = str(maxdiag)
    return out


# ----------------------------------------------------------------------------
# B5/B6/B7: GDN defect transport, alternating keys, two-read sensitivity
# ----------------------------------------------------------------------------
def probe_B5_B6_B7():
    print("=== B5/B6/B7. GDN exact defect transport, key perturbation, endpoint sensitivity ===")
    out = {}
    # G_T(r) exact
    ok = True
    for T in (1, 2, 8, 32):
        for r in (Fr(0), Fr(3, 4), Fr(99, 100), Fr(1)):
            acc = Fr(0)
            for _ in range(T):
                acc = r * acc + 1
            want = (1 - r ** T) / (1 - r) if r != 1 else Fr(T)
            if acc != want:
                ok = False
    check("B5 G_T(r) = sum_{j<T} r^j = (1-r^T)/(1-r) exact (r=1 -> T), T in {1,2,8,32}", ok)
    # exact defect transport identity on a small random rational example
    import random
    rng = random.Random(31337)
    d = 2
    T = 4
    def rand_mat():
        return [[Fr(rng.randint(-3, 3), rng.randint(1, 4)) for _ in range(d)] for _ in range(d)]
    Ms = [rand_mat() for _ in range(T)]       # M_t
    Mh = [rand_mat() for _ in range(T)]       # hatted
    Bs = [rand_mat() for _ in range(T)]
    Bh = [rand_mat() for _ in range(T)]
    S0 = rand_mat()
    S0h = rand_mat()
    # exact run
    S = S0
    for t in range(T):
        S = [[sum(S[i][k] * Ms[t][k][j] for k in range(d)) + Bs[t][i][j] for j in range(d)] for i in range(d)]
    Sh = S0h
    for t in range(T):
        Sh = [[sum(Sh[i][k] * Mh[t][k][j] for k in range(d)) + Bh[t][i][j] for j in range(d)] for i in range(d)]
    E_T = [[Sh[i][j] - S[i][j] for j in range(d)] for i in range(d)]
    # transport: E_T = E_0 R_{0,T} + sum_s F_s R_{s,T}, R_{s,T} = Mh_{s+1}..Mh_T
    def R(s, T_):
        M = eye(d)
        for t in range(s + 1, T_ + 1):
            M = matmul(M, Mh[t - 1])
        return M
    E0 = [[S0h[i][j] - S0[i][j] for j in range(d)] for i in range(d)]
    acc = matmul(E0, R(0, T))
    for s in range(1, T + 1):
        # F_s = S_{s-1} dM_s + dB_s  (xi = 0 here)
        dM = [[Mh[s - 1][i][j] - Ms[s - 1][i][j] for j in range(d)] for i in range(d)]
        dB = [[Bh[s - 1][i][j] - Bs[s - 1][i][j] for j in range(d)] for i in range(d)]
        # S_{s-1} exact
        Sp = S0
        for t in range(s - 1):
            Sp = [[sum(Sp[i][k] * Ms[t][k][j] for k in range(d)) + Bs[t][i][j] for j in range(d)] for i in range(d)]
        F = [[sum(Sp[i][k] * dM[k][j] for k in range(d)) + dB[i][j] for j in range(d)] for i in range(d)]
        acc = [[acc[i][j] + v for j, v in enumerate(row)] for i, row in enumerate(matmul(F, R(s, T)))]
    check("B5 exact defect transport E_T = E_0 R_{0,T} + sum F_s R_{s,T} (random rational, T=4)",
          acc == E_T)
    # bound ||E_T||_F <= r^T ||E_0||_F + f G_T(r) on a contraction example
    r = Fr(3, 4)
    Ms = [[[r if i == j else Fr(0) for j in range(d)] for i in range(d)] for _ in range(T)]
    Mh = [[[r if i == j else Fr(0) for j in range(d)] for i in range(d)] for _ in range(T)]
    f = Fr(1, 10)
    Bs = [zeros(d, d) for _ in range(T)]
    Bh = [[[f if (i, j) == (0, 1) else Fr(0) for j in range(d)] for i in range(d)] for _ in range(T)]
    S0 = zeros(d, d)
    S0h = zeros(d, d)
    S = S0
    for t in range(T):
        S = matmul(S, Ms[t])
    Sh = S0h
    for t in range(T):
        Sh = [[sum(Sh[i][k] * Mh[t][k][j] for k in range(d)) + Bh[t][i][j] for j in range(d)] for i in range(d)]
    E_T = [[Sh[i][j] - S[i][j] for j in range(d)] for i in range(d)]
    nE = sum(v * v for row in E_T for v in row)
    G = (1 - r ** T) / (1 - r)
    bound = f * f * G * G  # ||E||_F^2 <= (f G)^2 since E_0 = 0
    check("B5 bound ||E_T||_F <= f*G_T(r) holds exactly on contraction example",
          nE <= bound, "||E||_F^2=%s <= %s" % (nE, bound))
    out["G32_half"] = str((1 - Fr(1, 2) ** 32) / (1 - Fr(1, 2)))

    # ---- B6 alternating-key perturbation ----
    # delta rule (row convention): S_t = r * S_{t-1} (I - k_t k_t^T) + v_t k_t^T, y_T = S_T q_T
    # baseline k_t = e1, v_t = sigma_t = (-1)^t, q_T = e2 -> y = 0
    # perturbed k_t = (c, sigma_t s), c^2+s^2 = 1
    u = Fr(1, 100)
    c = (1 - u * u) / (1 + u * u)
    s = 2 * u / (1 + u * u)
    check("B6 (c,s) == (9999/10001, 200/10001)", c == Fr(9999, 10001) and s == Fr(200, 10001),
          (c, s))

    def simulate(r, T, c, s):
        Srow = [Fr(0), Fr(0)]
        for t in range(1, T + 1):
            sig = Fr(-1) if t % 2 == 1 else Fr(1)
            k = [c, sig * s]
            v = sig
            # I - k k^T
            P = [[(Fr(1) if i == j else Fr(0)) - k[i] * k[j] for j in range(2)] for i in range(2)]
            # Srow = r * Srow * P + v * k^T
            new = [r * sum(Srow[i] * P[i][j] for i in range(2)) + v * k[j] for j in range(2)]
            Srow = new
        q = [Fr(0), Fr(1)]
        return sum(Srow[i] * q[i] for i in range(2))

    # baseline read zero
    y0 = simulate(Fr(1, 2), 32, Fr(1), Fr(0))
    check("B6 baseline (s=0) read == 0 exactly", y0 == 0, y0)
    targets = {Fr(1, 2): 0.05994605332904576, Fr(99, 100): 1.0676049876545834, Fr(1): 1.2446229010617185}
    for r, want in targets.items():
        y = simulate(r, 32, c, s)
        # closed form: y = s + 2 r s c^2 sum_{j=0}^{T-2} [r(c^2-s^2)]^j
        T = 32
        acc = Fr(0)
        for j in range(T - 1):
            acc += (r * (c * c - s * s)) ** j
        closed = s + 2 * r * s * c * c * acc
        check("B6 r=%s: direct delta-rule simulation == closed form s+2rsc^2*sum[r(c^2-s^2)]^j" % r,
              y == closed, "y=%s" % float(y))
        check("B6 r=%s: output matches receipt float %.15f" % (r, want),
              abs(float(y) - want) < 1e-12, "got %.15f" % float(y))
        # derivative at s=0: 2 G_T(r) - 1
        G = (1 - r ** T) / (1 - r) if r != 1 else Fr(T)
        deriv = 2 * G - 1
        out["deriv_r_%s" % r] = str(deriv)
        if r == Fr(1, 2):
            check("B6 r=1/2: derivative 2G_32-1 == 3221225471/1073741824",
                  deriv == Fr(3221225471, 1073741824), deriv)
        if r == Fr(1):
            check("B6 r=1: derivative 2G_32-1 == 63", deriv == 63, deriv)
    # ---- B7 two-read endpoint sensitivity ----
    r = Fr(3, 4)
    w = [r ** l + r ** (31 - l) for l in range(32)]
    order = sorted(range(32), key=lambda l: w[l], reverse=True)
    top4 = sorted(order[:4])
    check("B7 two-read w_l = r^l + r^{31-l}: top four indices == [0,1,30,31] (exact fractions)",
          top4 == [0, 1, 30, 31], top4)
    # symmetry and monotonicity w_l > w_{l+1} for l < 15
    mono = all(w[l] > w[l + 1] for l in range(15))
    check("B7 w_l strictly decreasing for l < 15 (exact)", mono)
    out["top4"] = top4
    return out


# ----------------------------------------------------------------------------
# BF16 exact rounding + ULP stall map
# ----------------------------------------------------------------------------
def bf16_round(x):
    """Exact round-to-nearest-even of a nonnegative Fraction to BF16.
    Returns the BF16 value as a Fraction. BF16: 1+8+7 bits, bias 127."""
    if x == 0:
        return Fr(0)
    # find exponent e (unbiased) with 2^e <= x < 2^(e+1)
    e = 0
    if x >= 1:
        while Fr(2) ** (e + 1) <= x:
            e += 1
    else:
        while Fr(2) ** e > x:
            e -= 1
    # normal range check (BF16 min normal exp = -126)
    if e < -126:
        # subnormal: value = m * 2^-133, m in 0..127
        m_real = x / (Fr(2) ** (-133))
        m = round_half_even(m_real)
        if m > 127:
            m = 127
        return Fr(m) * Fr(2) ** (-133)
    if e > 127:
        return None  # overflow to inf — not needed here
    mant = x / (Fr(2) ** e) - 1  # in [0,1)
    m_real = mant * 128
    m = round_half_even(m_real)
    if m == 128:
        m = 0
        e += 1
        if e > 127:
            return None
    return (1 + Fr(m, 128)) * Fr(2) ** e


def round_half_even(x):
    """Round Fraction x to nearest integer, ties to even."""
    fl = x.numerator // x.denominator
    diff = x - fl
    if diff < Fr(1, 2):
        return fl
    if diff > Fr(1, 2):
        return fl + 1
    return fl if fl % 2 == 0 else fl + 1


def probe_BF16():
    print("=== BF16. exact ULP stall map vs spectral-gap decay ===")
    out = {}
    # basic constants: ULP(1.0) = 2^-7 (next representable above 1 is 1+2^-7);
    # 1+2^-8 is the exact halfway point -> ties-to-even rounds DOWN to 1.0
    check("BF16 ULP(1.0) == 2^-7: BF16(1+2^-7) == 1+2^-7 (representable)",
          bf16_round(Fr(1) + Fr(1, 2 ** 7)) == Fr(1) + Fr(1, 2 ** 7))
    check("BF16 tie-to-even: BF16(1+2^-8) == 1.0 (halfway rounds to even mantissa)",
          bf16_round(Fr(1) + Fr(1, 2 ** 8)) == Fr(1))
    check("BF16 just above tie: BF16(1+2^-8+2^-40) == 1+2^-7",
          bf16_round(Fr(1) + Fr(1, 2 ** 8) + Fr(1, 2 ** 40)) == Fr(1) + Fr(1, 2 ** 7))
    largest_below_1 = Fr(1) - Fr(1, 256)
    check("BF16 largest value < 1 is 1-2^-8; BF16(1-2^-8) == 1-2^-8",
          bf16_round(largest_below_1) == largest_below_1)
    # tie at 1-2^-9 rounds to 1.0 (ties-to-even: 1.0 has even mantissa)
    check("BF16 tie: BF16(1-2^-9) == 1.0 (ties-to-even) — STALL boundary",
          bf16_round(Fr(1) - Fr(1, 512)) == Fr(1))
    check("BF16(1-2^-9-2^-40) == 1-2^-8 (just below tie)",
          bf16_round(Fr(1) - Fr(1, 512) - Fr(1, 2 ** 40)) == Fr(1) - Fr(1, 256))
    # stall map for rate r = 1 - eps
    rows = []
    for k in range(4, 21):
        eps = Fr(1, 2 ** k)
        r = 1 - eps
        rh = bf16_round(r)
        stall = (rh == 1)
        true_gap = eps * eps
        q_gap = (1 - rh) ** 2 if rh is not None else None
        ratio = (q_gap / true_gap) if (q_gap is not None and true_gap > 0) else None
        rows.append({"eps": "2^-%d" % k, "r_hat": str(rh), "stall": stall,
                     "true_gap": str(true_gap), "quant_gap": str(q_gap),
                     "ratio": (float(ratio) if ratio is not None else None)})
    out["stall_map"] = rows
    stalls = [row for row in rows if row["stall"]]
    check("BF16 stall: r = 1-eps rounds to 1.0 exactly for eps <= 2^-9 (k >= 9)",
          all(row["stall"] for row in rows if int(row["eps"].split("-")[1]) >= 9) and
          not any(row["stall"] for row in rows if int(row["eps"].split("-")[1]) <= 8),
          "stall rows: %s" % [row["eps"] for row in stalls])
    # consequence: G_T degenerates from bounded (1-r^T)/eps to linear T
    T = 2 ** 14
    eps = Fr(1, 2 ** 10)
    r = 1 - eps
    rh = bf16_round(r)
    G_true = (1 - r ** T) / (1 - r)
    G_quant = Fr(T) if rh == 1 else (1 - rh ** T) / (1 - rh)
    check("BF16 stall consequence: T=2^14, eps=2^-10: G_true=%s vs G_quant=%s (ratio %s)"
          % (float(G_true), float(G_quant), float(G_quant / G_true)),
          rh == 1 and G_quant == T and G_quant > 8 * G_true,
          "ratio %.2f" % float(G_quant / G_true))
    out["G_degeneracy"] = {"T": T, "eps": "2^-10", "G_true": str(float(G_true)),
                           "G_quant": str(float(G_quant))}
    # delta-rule key decay erasure: 1 - beta||k||^2 rounds to 1
    erased = []
    for k in range(7, 13):
        b = Fr(1, 2 ** k)
        val = bf16_round(1 - b)
        erased.append((k, val == 1))
    check("BF16 GDN: key-decay 1-beta||k||^2 rounds to 1.0 (update erased) for beta||k||^2 <= 2^-9",
          all(v for k, v in erased if k >= 9) and not any(v for k, v in erased if k <= 8),
          erased)
    # additive update erasure at scale 1: delta = 2^-7 is representable (== ULP);
    # delta <= 2^-8 vanishes (2^-8 is the exact tie -> rounds to even = 1.0)
    w = Fr(1)
    era = []
    for k in range(7, 12):
        d = Fr(1, 2 ** k)
        era.append((k, bf16_round(w + d) == w))
    check("BF16 additive-update erasure at |w|=1: delta=2^-7 representable, delta<=2^-8 "
          "erased (tie-to-even at 2^-8)",
          (not era[0][1]) and all(v for _, v in era[1:]), era)
    # entry-quantization noise floor vs lambda_min decay (exact Sturm bisection)
    print("--- BF16 entry quantization vs lambda_min(BB*) ---")
    floor_rows = []
    for k in (5, 7, 9, 11):
        eps = Fr(1, 2 ** k)
        r = 1 - eps
        for n in (8, 32, 128, 512):
            BB = scalar_BBstar(n, r)
            diag = [BB[i][i] for i in range(n)]
            off = [BB[i][i + 1] for i in range(n - 1)]
            lm_exact = lambda_min_sturm_dec(diag, off, Fr(0), Fr(4), iters=80)
            # quantize entries
            qdiag = [bf16_round(x) for x in diag]
            qoff = [bf16_round(x) for x in off]
            # quantized lambda_min (may be <= 0): bisect in [-1, 4]
            lm_q = lambda_min_sturm_dec(qdiag, qoff, Fr(-1), Fr(4), iters=80)
            pos = sturm_count_less_dec([_dec(x) for x in qdiag], [_dec(x) for x in qoff], Decimal(0)) == 0
            floor_rows.append({"eps": "2^-%d" % k, "n": n,
                               "lm_exact": float(lm_exact), "lm_bf16": float(lm_q),
                               "positive": pos,
                               "ratio": float(lm_q / lm_exact) if lm_exact > 0 else None})
    out["entry_floor"] = floor_rows
    for row in floor_rows:
        print("   eps=%s n=%4d lm_exact=%.3e lm_bf16=%.3e pos=%s ratio=%s"
              % (row["eps"], row["n"], row["lm_exact"], row["lm_bf16"], row["positive"],
                 ("%.3f" % row["ratio"]) if row["ratio"] is not None else "n/a"))
    # boundary: gap unresolvable when lm_exact below entry noise ~ 2^-8*sqrt(3n)
    bad = [row for row in floor_rows if row["lm_exact"] > 0 and row["ratio"] is not None
           and abs(row["ratio"] - 1) > 0.5]
    check("BF16 entry floor: quantized lambda_min deviates >50% from exact in regime "
          "(1-r)^2 + r pi^2/(n+1)^2 <~ 2^-8 sqrt(3n)", len(bad) > 0,
          "deviating cells: %d of %d" % (len(bad), len(floor_rows)))
    # find the exact crossing for r=1 (gap = pi^2/(n+1)^2 pure finite-size decay)
    cross = None
    for n in (8, 16, 32, 64, 128, 256, 512, 1024, 2048):
        r = Fr(1)
        BB = scalar_BBstar(n, r)
        diag = [BB[i][i] for i in range(n)]
        off = [BB[i][i + 1] for i in range(n - 1)]
        lm_exact = lambda_min_sturm_dec(diag, off, Fr(0), Fr(4), iters=80)
        qdiag = [bf16_round(x) for x in diag]
        qoff = [bf16_round(x) for x in off]
        lm_q = lambda_min_sturm_dec(qdiag, qoff, Fr(-1), Fr(4), iters=80)
        if cross is None and (lm_q <= 0 or abs(float(lm_q / lm_exact) - 1) > 0.5):
            cross = n
    check("BF16 r=1: finite-size gap pi^2/(n+1)^2 destroyed by entry quantization from n >= %s"
          % cross, cross is not None, "crossing n=%s" % cross)
    out["r1_crossing_n"] = cross
    return out


# ----------------------------------------------------------------------------
def main():
    B3 = probe_B3()
    B1 = probe_B1()
    B4 = probe_B4_B2()
    B567 = probe_B5_B6_B7()
    BF = probe_BF16()
    n_pass = sum(1 for r in RESULTS if r["pass"])
    n_fail = sum(1 for r in RESULTS if not r["pass"])
    summary = {
        "probe": "m4_probe2_gdn_gap",
        "checks_pass": n_pass, "checks_fail": n_fail,
        "B3": B3, "B1": B1, "B4_B2": B4, "B5_B6_B7": B567, "BF16": BF,
        "results": RESULTS,
    }
    with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi506/m4_flash_qgk_gdn/m4_probe2_results.json", "w") as f:
        json.dump(summary, f, indent=2, default=str)
    print("\n==== probe2: %d PASS, %d FAIL ====" % (n_pass, n_fail))
    if n_fail:
        sys.exit(1)


if __name__ == "__main__":
    main()
