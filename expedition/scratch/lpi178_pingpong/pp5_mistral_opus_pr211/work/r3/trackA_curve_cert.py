#!/usr/bin/env python3
"""Round 3 (Model A) -- Track A: conic-model curve certificates.

Extends the Round 2 squaring-chain Pell verifier to arbitrary genus-0 curves
that admit a polynomial conic model.  A certificate for F(x,y) = 0 consists of:
  - integer polynomials G, H, K, q in (f1, f2)
  - an integer affine map (f1, f2) = (a11*X + a12*Y + b1, a21*X + a22*Y + b2)
  - Pell parameters D, N and a squaring chain for X^2 - D*Y^2 = N

Verifier checks (all exact integer arithmetic, 0 floats, 0 bare asserts):
  1. F(G(f1,f2), H(f1,f2)) = q(f1,f2) * K(f1,f2)   (polynomial identity)
  2. q(affine(X,Y)) = X^2 - D*Y^2 - N               (polynomial identity)
  3. the squaring chain verifies for X^2 - D*Y^2 = N

Soundness (proved in CurveCert.lean): then there are integers x, y with
F(x,y) = 0, namely x = G(f1,f2), y = H(f1,f2) at the Pell solution (X,Y).

Polynomials are sparse dicts: {(xexp, yexp): coeff}.
"""
import sys

sys.set_int_max_str_digits(0)

FAILS = []
PASSES = [0]


def need(cond, msg):
    if cond:
        PASSES[0] += 1
    else:
        FAILS.append(msg)


# ---------- sparse polynomial arithmetic over Z ----------
# Poly = dict {(i, j): coeff}  representing sum coeff * X^i * Y^j

def padd(p, q):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + v
    return {k: v for k, v in r.items() if v}


def psmul(c, p):
    return {k: c * v for k, v in p.items() if c * v}


def pmul(p, q):
    r = {}
    for (i1, j1), c1 in p.items():
        for (i2, j2), c2 in q.items():
            k = (i1 + i2, j1 + j2)
            r[k] = r.get(k, 0) + c1 * c2
    return {k: v for k, v in r.items() if v}


def ppow(p, n):
    r = {(0, 0): 1}
    for _ in range(n):
        r = pmul(r, p)
    return r


def pcompose(F, G, H):
    """F(G, H): substitute X->G, Y->H in F."""
    r = {}
    for (i, j), c in F.items():
        term = psmul(c, pmul(ppow(G, i), ppow(H, j)))
        r = padd(r, term)
    return r


def peval(p, x, y):
    return sum(c * x**i * y**j for (i, j), c in p.items())


def linpoly(a, b, c):
    """a*X + b*Y + c"""
    r = {}
    if a:
        r[(1, 0)] = a
    if b:
        r[(0, 1)] = b
    if c:
        r[(0, 0)] = c
    return r


def pellpoly(D, N):
    """X^2 - D*Y^2 - N"""
    return {(2, 0): 1, (0, 2): -D, (0, 0): -N}


def poly_to_list(p):
    """Convert dict to sorted list of (coeff, xexp, yexp) for Lean."""
    items = sorted(p.items(), key=lambda kv: (kv[0][0], kv[0][1]))
    return [(c, i, j) for (i, j), c in items]


def poly_eq(p, q):
    """Check polynomial equality via canonical form."""
    return padd(p, psmul(-1, q)) == {}


# ---------- Z[sqrt D] arithmetic (for the Pell chain prover) ----------
def mulD(D, x, y):
    return (x[0] * y[0] + D * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def normD(D, x):
    return x[0] * x[0] - D * x[1] * x[1]


def conj(x):
    return (x[0], -x[1])


def isqrt(n):
    if n < 0:
        raise ValueError("isqrt of negative")
    if n == 0:
        return 0
    r = 1 << ((n.bit_length() + 1) // 2)
    while True:
        s = (r + n // r) // 2
        if s >= r:
            return r
        r = s


def sign_qd(D, a, b):
    if a >= 0 and b >= 0:
        return 0 if (a == 0 and b == 0) else 1
    if a <= 0 and b <= 0:
        return -1
    if a > 0:
        return 1 if a * a > D * b * b else -1
    return 1 if D * b * b > a * a else -1


def less_qd(D, x, y):
    return sign_qd(D, y[0] - x[0], y[1] - x[1]) > 0


def egcd(a, b):
    x0, y0, x1, y1 = 1, 0, 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    return a, x0, y0


def hnf_principal(D, alpha):
    r1 = alpha
    r2 = mulD(D, alpha, (0, 1))
    g, x, y = egcd(r1[1], r2[1])
    if g < 0:
        g, x, y = -g, -x, -y
    w = (x * r1[0] + y * r2[0], g)
    z1 = r1[0] - (r1[1] // g) * w[0]
    z2 = r2[0] - (r2[1] // g) * w[0]
    A = abs(egcd(z1, z2)[0])
    B = w[0] % A
    return (A, 0), (B, g)


def coords(basis, z):
    (A, _), (B, C) = basis
    if z[1] % C:
        return None
    c1 = z[1] // C
    r = z[0] - c1 * B
    if r % A:
        return None
    return (r // A, c1)


# ---------- squaring-chain prover (from Round 2) ----------
def cf_generators(D, count):
    a0 = isqrt(D)
    P, Q = 0, 1
    a = a0
    p_prev, p = 1, a0
    q_prev, q = 0, 1
    out = [(p, q)]
    for _ in range(count - 1):
        P = a * Q - P
        Q = (D - P * P) // Q
        a = (a0 + P) // Q
        p_prev, p = p, a * p + p_prev
        q_prev, q = q, a * q + q_prev
        out.append((p, q))
    return out


def cf_period(D):
    a0 = isqrt(D)
    P, Q, a = 0, 1, a0
    L = 0
    while True:
        P = a * Q - P
        Q = (D - P * P) // Q
        a = (a0 + P) // Q
        L += 1
        if a == 2 * a0:
            return L


def prove_pell(D, alpha, small_bound):
    """Squaring chain ending at alpha > 1 (from Round 2 trackA_compact_pell_cert.py)."""
    gens = []
    chunk = 64
    while True:
        gens = cf_generators(D, len(gens) + chunk)
        top = gens[-1]
        if not less_qd(D, mulD(D, top, top), alpha):
            break
        chunk *= 2
    chain = [alpha]
    cur = alpha
    while less_qd(D, (small_bound, 0), cur):
        lo, hi = 0, len(gens) - 1
        if less_qd(D, cur, mulD(D, gens[0], gens[0])):
            break
        while lo < hi:
            mid = (lo + hi + 1) // 2
            g = gens[mid]
            if less_qd(D, cur, mulD(D, g, g)):
                hi = mid - 1
            else:
                lo = mid
        nxt = gens[lo]
        if nxt == cur:
            break
        chain.append(nxt)
        cur = nxt
    chain.reverse()
    steps = []
    prev = (1, 0)
    prev_basis = ((1, 0), (0, 1))
    for a in chain:
        npv = normD(D, prev)
        d = npv * npv
        beta = mulD(D, a, mulD(D, conj(prev), conj(prev)))
        basis = hnf_principal(D, a)
        u, v = prev_basis
        cs = []
        for (x, y) in ((u, u), (u, v), (v, v)):
            z = mulD(D, mulD(D, x, y), beta)
            if z[0] % d or z[1] % d:
                raise RuntimeError("divisibility failed")
            c = coords(basis, (z[0] // d, z[1] // d))
            if c is None:
                raise RuntimeError("not in next lattice")
            cs.append(c)
        steps.append((basis[0], basis[1], beta, d, cs[0], cs[1], cs[2], normD(D, a)))
        prev, prev_basis = a, basis
    return steps


# ---------- independent curve verifier ----------
def verify_curve(F, G, H, K, q, a11, a12, b1, a21, a22, b2, D, N, pell_steps):
    """Independent verifier: checks all three conditions."""
    # Check 1: F(G, H) = q * K
    lhs = pcompose(F, G, H)
    rhs = pmul(q, K)
    if not poly_eq(lhs, rhs):
        return False, "identity 1 failed"
    # Check 2: q(affine(X,Y)) = X^2 - D*Y^2 - N
    aff1 = linpoly(a11, a12, b1)
    aff2 = linpoly(a21, a22, b2)
    q_affine = pcompose(q, aff1, aff2)
    pell = pellpoly(D, N)
    if not poly_eq(q_affine, pell):
        return False, "identity 2 failed"
    # Check 3: Pell chain (reuse Round 2 verifier logic inline)
    u, v = (1, 0), (0, 1)
    n = 1
    for (U, V, beta, d, cuu, cuv, cvv, n_next) in pell_steps:
        if d <= 0:
            return False, "pell: d <= 0"
        for (x, y, c) in ((u, u, cuu), (u, v, cuv), (v, v, cvv)):
            lhs_p = mulD(D, mulD(D, x, y), beta)
            rhs_p = (d * (c[0] * U[0] + c[1] * V[0]), d * (c[0] * U[1] + c[1] * V[1]))
            if lhs_p != rhs_p:
                return False, "pell: product check failed"
        if n_next * d * d != n * n * normD(D, beta):
            return False, "pell: norm check failed"
        u, v, n = U, V, n_next
    if n != N:
        return False, "pell: final norm mismatch"
    return True, "OK"


# ---------- test instances ----------
def instance_product_curve():
    """F(x,y) = (x^2 - 2y^2 - 1)(x^2 - 3y^2 - 1).
    G(f1,f2)=f1, H(f1,f2)=f2, q=f1^2-2f2^2-1, K=f1^2-3f2^2-1.
    Affine: identity.  Pell: X^2 - 2Y^2 = 1."""
    F = pmul({(2, 0): 1, (0, 2): -2, (0, 0): -1},
             {(2, 0): 1, (0, 2): -3, (0, 0): -1})
    G = {(1, 0): 1}
    H = {(0, 1): 1}
    q = {(2, 0): 1, (0, 2): -2, (0, 0): -1}
    K = {(2, 0): 1, (0, 2): -3, (0, 0): -1}
    return F, G, H, K, q, 1, 0, 0, 0, 1, 0, 2, 1


def instance_linear_change():
    """F(x,y) = x^2 - 6xy + y^2 + 4.
    Parametrized by x = t+s, y = t-s where t^2 - 2s^2 = 1.
    G(f1,f2)=f1+f2, H(f1,f2)=f1-f2, q=f1^2-2f2^2-1, K=-4.
    Affine: identity.  Pell: X^2 - 2Y^2 = 1."""
    F = {(2, 0): 1, (1, 1): -6, (0, 2): 1, (0, 0): 4}
    G = {(1, 0): 1, (0, 1): 1}
    H = {(1, 0): 1, (0, 1): -1}
    q = {(2, 0): 1, (0, 2): -2, (0, 0): -1}
    K = {(0, 0): -4}
    return F, G, H, K, q, 1, 0, 0, 0, 1, 0, 2, 1


def instance_shifted_affine():
    """F(x,y) = (x-3)^2 - 2(y-5)^2 - 1  (shifted Pell conic).
    G(f1,f2)=f1+3, H(f1,f2)=f2+5, q=f1^2-2f2^2-1, K=1.
    Affine: identity.  Pell: X^2 - 2Y^2 = 1.
    Then x = X+3, y = Y+5 where X^2-2Y^2=1."""
    F = {(2, 0): 1, (1, 0): -6, (0, 2): -2, (0, 1): 20, (0, 0): 9 - 50 - 1}
    # (x-3)^2 - 2(y-5)^2 - 1 = x^2 - 6x + 9 - 2(y^2 - 10y + 25) - 1
    # = x^2 - 6x + 9 - 2y^2 + 20y - 50 - 1 = x^2 - 6x - 2y^2 + 20y - 42
    F = {(2, 0): 1, (1, 0): -6, (0, 2): -2, (0, 1): 20, (0, 0): -42}
    G = {(1, 0): 1, (0, 0): 3}
    H = {(0, 1): 1, (0, 0): 5}
    q = {(2, 0): 1, (0, 2): -2, (0, 0): -1}
    K = {(0, 0): 1}
    return F, G, H, K, q, 1, 0, 0, 0, 1, 0, 2, 1


def run_instance(name, F, G, H, K, q, a11, a12, b1, a21, a22, b2, D, N, target_alpha):
    """Build a certificate for the given instance and verify it."""
    print(f"--- {name} ---")
    # Build the Pell chain for the target solution
    pell_steps = prove_pell(D, target_alpha, 4 * D)
    ok, msg = verify_curve(F, G, H, K, q, a11, a12, b1, a21, a22, b2, D, N, pell_steps)
    need(ok, f"{name}: verify failed: {msg}")
    # Also verify the conclusion directly: compute the curve point and check F(x,y)=0
    X, Y = target_alpha
    f1 = a11 * X + a12 * Y + b1
    f2 = a21 * X + a22 * Y + b2
    x = peval(G, f1, f2)
    y = peval(H, f1, f2)
    need(peval(F, x, y) == 0, f"{name}: F({x},{y}) != 0 (got {peval(F, x, y)})")
    need(X * X - D * Y * Y == N, f"{name}: Pell solution invalid")
    sol_bits = max(abs(x).bit_length(), abs(y).bit_length())
    print(f"  Pell solution: X={X} ({abs(X).bit_length()} bits), Y={Y} ({abs(Y).bit_length()} bits)")
    print(f"  Curve point: x={x} ({abs(x).bit_length()} bits), y={y} ({abs(y).bit_length()} bits)")
    print(f"  Pell chain steps: {len(pell_steps)}")
    print(f"  F(x,y) = {peval(F, x, y)} (expected 0)")
    # Tamper test: corrupt the certificate and check it's rejected
    bad_steps = list(pell_steps)
    U, V, beta, d, cuu, cuv, cvv, nn = bad_steps[-1]
    bad_steps[-1] = (U, V, beta, d, cuu, cuv, cvv, nn + 1)
    ok_bad, _ = verify_curve(F, G, H, K, q, a11, a12, b1, a21, a22, b2, D, N, bad_steps)
    need(not ok_bad, f"{name}: tampered certificate accepted")
    # Tamper test 2: corrupt polynomial identity
    bad_K = padd(K, {(0, 0): 1})
    ok_bad2, _ = verify_curve(F, G, H, bad_K, q, a11, a12, b1, a21, a22, b2, D, N, pell_steps)
    need(not ok_bad2, f"{name}: tampered K accepted")
    print(f"  tamper tests: PASS")
    return pell_steps


def main():
    print("=== Track A (R3-A): conic-model curve certificates ===")
    print()

    # Instance 1: product curve with a large Pell solution
    D = 2
    L = cf_period(D)
    gens = cf_generators(D, L)
    # For D=2, period L=1 (odd), gens[0] = (1,1) has norm -1.
    # The fundamental solution of norm 1 is gens[0]^2 = (3,2).
    eta = gens[L - 1]
    need(normD(D, eta) == -1, "D=2 period-1 generator has norm -1")
    eta1 = mulD(D, eta, eta)  # norm 1
    need(normD(D, eta1) == 1, "D=2 squared generator has norm 1")
    # Build a large solution: eta1^10
    alpha = (1, 0)
    for _ in range(10):
        alpha = mulD(D, alpha, eta1)
    N = normD(D, alpha)
    need(N == 1, "eta1^10 has norm 1")

    F, G, H, K, q, a11, a12, b1, a21, a22, b2, D_i, N_i = instance_product_curve()
    run_instance("product curve (deg 4)", F, G, H, K, q, a11, a12, b1, a21, a22, b2, D_i, N_i, alpha)

    F, G, H, K, q, a11, a12, b1, a21, a22, b2, D_i, N_i = instance_linear_change()
    run_instance("linear change (deg 2)", F, G, H, K, q, a11, a12, b1, a21, a22, b2, D_i, N_i, alpha)

    F, G, H, K, q, a11, a12, b1, a21, a22, b2, D_i, N_i = instance_shifted_affine()
    run_instance("shifted affine (deg 2)", F, G, H, K, q, a11, a12, b1, a21, a22, b2, D_i, N_i, alpha)

    # Instance 4: larger D with a big solution
    D2 = 1000033
    L2 = cf_period(D2)
    gens2 = cf_generators(D2, L2)
    eta2 = gens2[L2 - 1]
    N2 = normD(D2, eta2)
    # For D=1000033 (prime = 1 mod 4), the fundamental solution has norm -1
    # Use eta2^2 to get norm 1
    alpha2 = mulD(D2, eta2, eta2)
    need(normD(D2, alpha2) == 1, "eta2^2 has norm 1")

    # Product curve for D2: F(x,y) = (x^2 - D2*y^2 - 1)(x^2 - (D2+1)*y^2 - 1)
    F2 = pmul({(2, 0): 1, (0, 2): -D2, (0, 0): -1},
              {(2, 0): 1, (0, 2): -(D2 + 1), (0, 0): -1})
    G2 = {(1, 0): 1}
    H2 = {(0, 1): 1}
    q2 = {(2, 0): 1, (0, 2): -D2, (0, 0): -1}
    K2 = {(2, 0): 1, (0, 2): -(D2 + 1), (0, 0): -1}
    run_instance("product curve D=1000033 (deg 4)", F2, G2, H2, K2, q2,
                 1, 0, 0, 0, 1, 0, D2, 1, alpha2)

    print()
    print(f"checks passed: {PASSES[0]}, failed: {len(FAILS)}")
    for f in FAILS:
        print("FAIL:", f)
    if FAILS:
        sys.exit(1)
    print("ALL OK")


if __name__ == "__main__":
    main()
