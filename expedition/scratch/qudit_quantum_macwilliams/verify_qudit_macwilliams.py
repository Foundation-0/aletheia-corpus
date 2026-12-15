#!/usr/bin/env python3
# QUDIT_MACWILLIAMS_CERT — exact Z/Q certification suite for arbitrary-local-dimension
# quantum MacWilliams duality (Shor-Laflamme / Rains) and Krawtchouk projector LP bounds.
# Pure Python stdlib. Exact integer / Fraction arithmetic only. No floats. No bare asserts.
# Deterministic under: python3 -I -B / -I -O -B / -I -B -W error

import json
import hashlib
from fractions import Fraction
from math import comb
from itertools import product as iproduct
from pathlib import Path

# ---------------------------------------------------------------- check harness
TOTAL = 0
FAILURES = 0
FAIL_LABELS = []

def check(cond, label):
    global TOTAL, FAILURES
    TOTAL += 1
    if not cond:
        FAILURES += 1
        FAIL_LABELS.append(label)
    return cond

# ------------------------------------------------- bivariate polynomials Z[x,y]
# poly = {(i, j): coeff} meaning coeff * x^i * y^j
def p_add(p, q):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + v
        if r[k] == 0:
            del r[k]
    return r

def p_scale(p, c):
    return {k: v * c for k, v in p.items() if v * c != 0}

def p_monom(i, j, c=1):
    return {(i, j): c}

def p_compose_linear(p, a11, a12, a21, a22):
    # substitute x -> a11*x + a12*y, y -> a21*x + a22*y (integer coeffs)
    r = {}
    for (i, j), c in p.items():
        # (a11 x + a12 y)^i * (a21 x + a22 y)^j
        for u in range(i + 1):
            cx = comb(i, u) * (a11 ** (i - u)) * (a12 ** u)
            for v in range(j + 1):
                cy = comb(j, v) * (a21 ** (j - v)) * (a22 ** v)
                key = (i - u + j - v, u + v)
                r[key] = r.get(key, 0) + c * cx * cy
    return {k: v for k, v in r.items() if v != 0}

def T_D(p, D):
    # cleared-denominator quantum MacWilliams transform:
    # T_D(P)(x,y) = P(x + (D^2-1) y, x - y)
    return p_compose_linear(p, 1, D * D - 1, 1, -1)

def p_eq(p, q):
    return p_add(p, p_scale(q, -1)) == {}

# ---------------------------------------------------------------- Krawtchouk
def krawtchouk(k, j, n, D):
    # K_k^(D^2)(j; n) = sum_{r=0}^k (-1)^r (D^2-1)^(k-r) C(j,r) C(n-j, k-r)
    q1 = D * D - 1
    s = 0
    for r in range(k + 1):
        s += ((-1) ** r) * (q1 ** (k - r)) * comb(j, r) * comb(n - j, k - r)
    return s

# ================================================================ PILLAR 1
def pillar1():
    out = {}
    Ds = [2, 3, 4, 5, 7]
    ns = [1, 2, 3, 4, 5, 6, 7]
    for D in Ds:
        for n in ns:
            for j in range(n + 1):
                mono = p_monom(n - j, j)
                t1 = T_D(mono, D)
                t2 = T_D(t1, D)
                expect = p_scale(mono, D ** (2 * n))
                check(p_eq(t2, expect),
                      "P1 involution T^2=D^(2n) D=%d n=%d j=%d" % (D, n, j))
                # matrix identity: coeff of x^(n-k) y^k in T(x^(n-j) y^j) == K_k(j)
                for k in range(n + 1):
                    check(t1.get((n - k, k), 0) == krawtchouk(k, j, n, D),
                          "P1 matrix-identity D=%d n=%d j=%d k=%d" % (D, n, j, k))
            # Krawtchouk involution K^2 = D^(2n) I : sum_k K_i(k) K_k(j) = D^(2n) delta_ij
            for i in range(n + 1):
                for j in range(n + 1):
                    s = sum(krawtchouk(i, k, n, D) * krawtchouk(k, j, n, D)
                            for k in range(n + 1))
                    check(s == (D ** (2 * n) if i == j else 0),
                          "P1 krawtchouk-involution D=%d n=%d i=%d j=%d" % (D, n, i, j))
            # Krawtchouk orthogonality
            q1 = D * D - 1
            for i in range(n + 1):
                for j in range(n + 1):
                    s = sum(krawtchouk(i, k, n, D) * krawtchouk(j, k, n, D)
                            * comb(n, k) * (q1 ** k) for k in range(n + 1))
                    rhs = (D ** (2 * n)) * comb(n, i) * (q1 ** i) if i == j else 0
                    check(s == rhs,
                          "P1 krawtchouk-orthogonality D=%d n=%d i=%d j=%d" % (D, n, i, j))
    out["Ds"] = Ds
    out["ns"] = ns
    return out

# ------------------------------------------------- finite field F_p linear alg
def f_add(u, v, p):
    return tuple((a + b) % p for a, b in zip(u, v))

def f_scale(c, u, p):
    return tuple((c * a) % p for a in u)

def f_dot(u, v, p):
    return sum(a * b for a, b in zip(u, v)) % p

def symplectic(u, v, p):
    # u = (a, b), v = (a', b'); <u,v> = a.b' - b.a' mod p
    n = len(u) // 2
    a, b = u[:n], u[n:]
    a2, b2 = v[:n], v[n:]
    return (f_dot(a, b2, p) - f_dot(b, a2, p)) % p

def f_rank(rows, p, ncols):
    rows = [list(r) for r in rows]
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(rows)):
            if rows[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c] % p, p - 2, p)
        rows[r] = [(x * inv) % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % p != 0:
                f = rows[i][c] % p
                rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[r])]
        r += 1
        if r == len(rows):
            break
    return r

def f_nullspace(rows, p, ncols):
    # basis of {v : rows . v = 0}
    m = len(rows)
    M = [list(r) + [0] * 0 for r in rows]
    # RREF on rows
    r = 0
    pivots = []
    for c in range(ncols):
        piv = None
        for i in range(r, m):
            if M[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c] % p, p - 2, p)
        M[r] = [(x * inv) % p for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] % p != 0:
                f = M[i][c] % p
                M[i] = [(x - f * y) % p for x, y in zip(M[i], M[r])]
        pivots.append(c)
        r += 1
    free = [c for c in range(ncols) if c not in pivots]
    basis = []
    for fc in free:
        v = [0] * ncols
        v[fc] = 1
        for i, pc in enumerate(pivots):
            v[pc] = (-M[i][fc]) % p
        basis.append(tuple(v))
    return basis

def subgroup(gens, p, dim):
    # all linear combinations of gens over F_p (gens assumed independent)
    els = []
    for coeffs in iproduct(range(p), repeat=len(gens)):
        v = tuple([0] * dim)
        for c, g in zip(coeffs, gens):
            if c:
                v = f_add(v, f_scale(c, g, p), p)
        els.append(v)
    return els

def weight(v):
    n = len(v) // 2
    return sum(1 for i in range(n) if v[i] != 0 or v[n + i] != 0)

def weight_enumerator(els, n):
    w = [0] * (n + 1)
    for e in els:
        w[weight(e)] += 1
    return w

def code_data(gens, p, n):
    # returns (a, b, S, Sperp) with a/b normalized enumerators
    dim = 2 * n
    r = f_rank(gens, p, dim)
    basis = f_nullspace(gens, p, dim)  # this is S^perp
    S = subgroup(gens, p, dim)
    Sperp = subgroup(basis, p, dim)
    a = weight_enumerator(S, n)
    b = weight_enumerator(Sperp, n)
    return a, b, S, Sperp, r, len(basis)

def macwilliams_holds(a, b, D, n, k):
    # normalized identity: b(x,y) = (1/|S|) T_D(a), |S| = D^(n-k)
    pa = {(n - j, j): a[j] for j in range(n + 1) if a[j] != 0}
    pb = {(n - j, j): b[j] for j in range(n + 1) if b[j] != 0}
    lhs = p_scale(T_D(pa, D), D ** (n - k))  # |S| * b
    return p_eq(lhs, pb)

# ------------------------------------------------------- code constructions
def cyclic_shifts(v, k):
    n = len(v)
    return tuple(v[(i - k) % n] for i in range(n))

def code_5_1_3(D):
    # [[5,1,3]]_D for prime D: cyclic shifts of (a|b), a=(1,0,0,1,0), b=(0,1,1,0,0)
    a = [1, 0, 0, 1, 0]
    b = [0, 1, 1, 0, 0]
    gens = []
    for k in range(4):
        gens.append(tuple(cyclic_shifts(a, k)) + tuple(cyclic_shifts(b, k)))
    return gens

def code_steane():
    # [[7,1,3]]_2 CSS from Hamming [7,4,3]
    cols = [(1, 0, 1), (0, 1, 1), (1, 1, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0)]
    gens = []
    for r in range(3):
        xpart = tuple(1 if cols[c][r] else 0 for c in range(7))
        gens.append(xpart + (0,) * 7)
    for r in range(3):
        zpart = tuple(1 if cols[c][r] else 0 for c in range(7))
        gens.append((0,) * 7 + zpart)
    return gens

def code_shor():
    # [[9,1,3]]_2 Shor code
    gens = []
    for start in (0, 3, 6):
        for off in (0, 1):
            z = [0] * 9
            z[start + off] = 1
            z[start + off + 1] = 1
            gens.append(tuple([0] * 9) + tuple(z))
    x1 = [1] * 6 + [0] * 3
    x2 = [0] * 3 + [1] * 6
    gens.append(tuple(x1) + tuple([0] * 9))
    gens.append(tuple(x2) + tuple([0] * 9))
    return gens

def code_4_2_2(D):
    # [[4,2,2]]_D : g1 = X1 X2 X3 X4, g2 = Z1 Z2^{-1} Z3 Z4^{-1}
    a = (1, 1, 1, 1)
    b = (1, (-1) % D, 1, (-1) % D)
    return [a + (0,) * 4, (0,) * 4 + b]

# ================================================================ PILLAR 2
def pillar2():
    out = {}
    cases = []
    a, b, S, Sp, r, rb = code_data(code_5_1_3(2), 2, 5)
    cases.append(("five_qubit_5_1_3_D2", 2, 5, 1, a, b, r, rb))
    check(a == [1, 0, 0, 0, 15, 0], "P2 five-qubit a enumerator exact")
    check(b == [1, 0, 0, 30, 15, 18], "P2 five-qubit b enumerator exact")
    a, b, S, Sp, r, rb = code_data(code_steane(), 2, 7)
    cases.append(("steane_7_1_3_D2", 2, 7, 1, a, b, r, rb))
    a, b, S, Sp, r, rb = code_data(code_shor(), 2, 9)
    cases.append(("shor_9_1_3_D2", 2, 9, 1, a, b, r, rb))
    check(a[2] > 0 and b[1] == 0 and a[1] == 0 and b[2] == a[2],
          "P2 Shor degeneracy: a2>0, b1=a1=0, b2=a2")
    for D in (2, 3, 5):
        a, b, S, Sp, r, rb = code_data(code_4_2_2(D), D, 4)
        cases.append(("qmds_4_2_2_D%d" % D, D, 4, 2, a, b, r, rb))
    for D in (3, 5):
        a, b, S, Sp, r, rb = code_data(code_5_1_3(D), D, 5)
        cases.append(("five_qudit_5_1_3_D%d" % D, D, 5, 1, a, b, r, rb))

    for name, D, n, k, a, b, r, rb in cases:
        check(r == n - k and rb == n + k, "P2 %s ranks |S|=D^(n-k), |Sperp|=D^(n+k)" % name)
        check(sum(a) == D ** (n - k) and sum(b) == D ** (n + k), "P2 %s subgroup sizes" % name)
        check(macwilliams_holds(a, b, D, n, k), "P2 %s exact MacWilliams b=(1/|S|)T_D(a)" % name)
        K = D ** k
        for j in range(n + 1):
            check(0 <= a[j] <= b[j], "P2 %s projector inequality 0<=a_j<=b_j j=%d" % (name, j))
            check(0 <= a[j] * K * K <= K * b[j] * K, "P2 %s unnormalized 0<=A_j<=K*B_j j=%d" % (name, j))
        # distance-3 cases: b1=b2=0
        if "5_1_3" in name or "7_1_3" in name or "9_1_3" in name:
            check(b[1] == 0 and b[2] == 0, "P2 %s distance 3 (b1=b2=0)" % name)
        if "4_2_2" in name:
            check(b[1] == 0 and a[1] == 0, "P2 %s distance 2" % name)
        out[name] = {"D": D, "n": n, "k": k, "a": a, "b": b}
    return out

# --------------------------------------- polynomial in D over Q (PolyD) + Q(D)
def pd_add(p, q):
    r = dict(p)
    for k, v in q.items():
        nv = r.get(k, Fraction(0)) + v
        if nv == 0:
            r.pop(k, None)
        else:
            r[k] = nv
    return r

def pd_neg(p):
    return {k: -v for k, v in p.items()}

def pd_sub(p, q):
    return pd_add(p, pd_neg(q))

def pd_mul(p, q):
    r = {}
    for i, a in p.items():
        for j, b in q.items():
            r[i + j] = r.get(i + j, Fraction(0)) + a * b
    return {k: v for k, v in r.items() if v != 0}

def pd_pow(p, e):
    r = {0: Fraction(1)}
    for _ in range(e):
        r = pd_mul(r, p)
    return r

def pd_scale(p, c):
    return {k: v * c for k, v in p.items() if v * c != 0}

def pd_is_zero(p):
    return len(p) == 0

def pd_div_exact(p, q):
    # exact division of polynomials over Q; returns None if not exact
    r = dict(p)
    q = {k: v for k, v in q.items() if v != 0}
    if not q:
        return None
    qdeg = max(q)
    out = {}
    while r:
        d = max(r)
        if d < qdeg:
            return None
        c = r[d] / q[qdeg]
        out[d - qdeg] = c
        for k, v in q.items():
            nv = r.get(d - qdeg + k, Fraction(0)) - c * v
            if nv == 0:
                r.pop(d - qdeg + k, None)
            else:
                r[d - qdeg + k] = nv
    return out

def pd_str(p):
    if not p:
        return "0"
    parts = []
    for e in sorted(p, reverse=True):
        c = p[e]
        if e == 0:
            parts.append(str(c))
        elif e == 1:
            parts.append("%s*D" % c)
        else:
            parts.append("%s*D^%d" % (c, e))
    return " + ".join(parts)

# RatFuncD = (num PolyD, den PolyD)
def rf(num, den=None):
    if den is None:
        den = {0: Fraction(1)}
    return (num, den)

def rf_add(x, y):
    return (pd_add(pd_mul(x[0], y[1]), pd_mul(y[0], x[1])), pd_mul(x[1], y[1]))

def rf_neg(x):
    return (pd_neg(x[0]), x[1])

def rf_sub(x, y):
    return rf_add(x, rf_neg(y))

def rf_mul(x, y):
    return (pd_mul(x[0], y[0]), pd_mul(x[1], y[1]))

def rf_div(x, y):
    return (pd_mul(x[0], y[1]), pd_mul(x[1], y[0]))

def rf_from_int(c):
    return rf({0: Fraction(c)}, {0: Fraction(1)})

def rf_eval(x, D):
    def ev(p):
        return sum(c * Fraction(D) ** e for e, c in p.items())
    return ev(x[0]) / ev(x[1])

# Krawtchouk as polynomial in D: K_k^(D^2)(j; n)
def krawtchouk_poly(k, j, n):
    s = {}
    for r in range(k + 1):
        term = pd_scale(pd_pow({1: Fraction(1), 2: Fraction(1)}, k - r),  # (D^2-1)^(k-r) via (D^2-1)
                        Fraction((-1) ** r) * comb(j, r) * comb(n - j, k - r))
        # (D^2-1)^(k-r): build directly
        base = {2: Fraction(1), 0: Fraction(-1)}
        term = pd_scale(pd_pow(base, k - r), Fraction((-1) ** r) * comb(j, r) * comb(n - j, k - r))
        s = pd_add(s, term)
    return s

def solve_linear_QD(A, b):
    # solve A x = b over Q(D); A: list of rows of RatFuncD, b: list of RatFuncD
    # returns (solution list or None if singular/inconsistent)
    m = len(A)
    n = len(A[0])
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if not pd_is_zero(M[i][c][0]):
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = rf_div(rf_from_int(1), M[r][c])
        M[r] = [rf_mul(x, inv) for x in M[r]]
        for i in range(m):
            if i != r and not pd_is_zero(M[i][c][0]):
                f = M[i][c]
                M[i] = [rf_sub(M[i][j], rf_mul(f, M[r][j])) for j in range(n + 1)]
        piv_cols.append(c)
        r += 1
    # consistency: rows with all-zero coeffs but nonzero rhs
    for i in range(r, m):
        if all(pd_is_zero(M[i][c][0]) for c in range(n)) and not pd_is_zero(M[i][n][0]):
            return None
    if len(piv_cols) < n:
        return None  # underdetermined; not expected here
    sol = [None] * n
    for i, c in enumerate(piv_cols):
        sol[c] = M[i][n]
    return sol

# ================================================================ PILLAR 3
def universal_5_1_3():
    # solve for a3,a4,a5 from b0=1, b1=0, b2=0 over Q(D), n=5, k=1, |S|=D^4
    n, k = 5, 1
    exp = n - k  # 4
    # unknowns x = (a3, a4, a5); a0=1, a1=a2=0
    # b_j * D^exp = sum_i a_i K_j(i)
    # E0 (b0=1): sum a_i = D^exp
    # E1 (b1=0), E2 (b2=0)
    def row(j):
        r = []
        for idx, i in enumerate((3, 4, 5)):
            r.append(rf(krawtchouk_poly(j, i, n)))
        return r
    A = [row(0), row(1), row(2)]
    b = [rf({exp: Fraction(1)}),  # D^4 * b0 = D^4
         rf_sub(rf_from_int(0), rf(krawtchouk_poly(0, 0, n))),  # -K_j(0)*a0
         rf_sub(rf_from_int(0), rf(krawtchouk_poly(1, 0, n)))]
    # subtract a0*K_j(0) and a1,a2 are zero
    b = [rf_sub(rf({exp: Fraction(1)}), rf(krawtchouk_poly(0, 0, n))),
         rf_sub(rf_from_int(0), rf(krawtchouk_poly(1, 0, n))),
         rf_sub(rf_from_int(0), rf(krawtchouk_poly(2, 0, n)))]
    sol = solve_linear_QD(A, b)
    check(sol is not None, "P3 universal [[5,1,3]]_D 3x3 system solvable over Q(D)")
    a = {0: rf_from_int(1), 1: rf_from_int(0), 2: rf_from_int(0),
         3: sol[0], 4: sol[1], 5: sol[2]}
    # b_j = D^(-4) sum_i a_i K_j(i)
    bpol = {}
    for j in range(6):
        s = rf_from_int(0)
        for i in range(6):
            s = rf_add(s, rf_mul(a[i], rf(krawtchouk_poly(j, i, n))))
        bpol[j] = rf_div(s, rf({4: Fraction(1)}))
    # verify integrality + inequalities for D = 2..12, and match pillar2 at 2,3,5
    ok_int = True
    ok_ineq = True
    for D in range(2, 13):
        av = [rf_eval(a[j], D) for j in range(6)]
        bv = [rf_eval(bpol[j], D) for j in range(6)]
        for j in range(6):
            if av[j].denominator != 1 or bv[j].denominator != 1:
                ok_int = False
            if not (0 <= av[j] <= bv[j]):
                ok_ineq = False
    check(ok_int, "P3 universal [[5,1,3]]_D coefficients integral for D=2..12")
    check(ok_ineq, "P3 universal [[5,1,3]]_D 0<=a_j<=b_j identically D=2..12")
    # match pillar 2
    match = True
    for D in (2, 3, 5):
        av = [int(rf_eval(a[j], D)) for j in range(6)]
        bv = [int(rf_eval(bpol[j], D)) for j in range(6)]
        aa, bb, _, _, _, _ = code_data(code_5_1_3(D), D, 5)
        if av != aa or bv != bb:
            match = False
    check(match, "P3 universal formula matches symplectic oracle for D=2,3,5")
    return {"a": [pd_str(a[j][0]) + (" / " + pd_str(a[j][1]) if a[j][1] != {0: Fraction(1)} else "")
                 for j in range(6)],
            "b": [pd_str(bpol[j][0]) + (" / " + pd_str(bpol[j][1]) if bpol[j][1] != {0: Fraction(1)} else "")
                  for j in range(6)]}

def lp_infeasible(D_sym, n, k, d, D_val=None):
    # Build exact system over Q(D) (or Q if D_val given):
    # vars: a_1..a_n, b_1..b_n ; a_0 = b_0 = 1 ; a_j = 0, b_j = 0 for 1<=j<d ;
    # MacWilliams cleared: b_j * D^(n-k) - sum_i a_i K_j(i) = 0 for j=0..n
    # Returns dict with 'infeasible' bool and 'witness' (list of (label, multiplier))
    # if a contradictory row 0 = c(D), c != 0 is derived.
    def K(j, i):
        if D_val is not None:
            return rf_from_int(krawtchouk(j, i, n, D_val))
        return rf(krawtchouk_poly(j, i, n))
    def DV(e):
        if D_val is not None:
            return rf_from_int(D_val ** e)
        return rf({e: Fraction(1)})
    nv = 2 * n
    def av(i):  # variable index for a_i (i>=1)
        return i - 1
    def bv(j):  # variable index for b_j (j>=1)
        return n + j - 1
    rows = []       # each: (label, coeffs list of RatFuncD length nv, rhs RatFuncD)
    for j in range(n + 1):
        coeffs = [rf_from_int(0)] * nv
        for i in range(1, n + 1):
            coeffs[av(i)] = rf_neg(K(j, i))
        if j >= 1:
            coeffs[bv(j)] = rf_mul(DV(n - k), rf_from_int(1))
        rhs = K(j, 0)  # a_0 * K_j(0) moves to rhs
        rows.append(("MW j=%d" % j, coeffs, rhs))
    for j in range(1, d):
        coeffs = [rf_from_int(0)] * nv
        coeffs[av(j)] = rf_from_int(1)
        rows.append(("a_%d=0" % j, coeffs, rf_from_int(0)))
        coeffs = [rf_from_int(0)] * nv
        coeffs[bv(j)] = rf_from_int(1)
        rows.append(("b_%d=0" % j, coeffs, rf_from_int(0)))
    # Gaussian elimination over Q(D) with multiplier tracking
    m = len(rows)
    M = [r[1][:] + [r[2]] for r in rows]
    hist = [{i: rf_from_int(1)} for i in range(m)]
    labels = [r[0] for r in rows]
    r = 0
    for c in range(nv):
        piv = None
        for i in range(r, m):
            if not pd_is_zero(M[i][c][0]):
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        hist[r], hist[piv] = hist[piv], hist[r]
        inv = rf_div(rf_from_int(1), M[r][c])
        M[r] = [rf_mul(x, inv) for x in M[r]]
        for i in range(m):
            if i != r and not pd_is_zero(M[i][c][0]):
                f = M[i][c]
                M[i] = [rf_sub(M[i][j], rf_mul(f, M[r][j])) for j in range(nv + 1)]
                for key in hist[r]:
                    hist[i][key] = rf_add(hist[i].get(key, rf_from_int(0)), rf_mul(f, hist[r][key]))
        r += 1
    for i in range(r, m):
        if all(pd_is_zero(M[i][c][0]) for c in range(nv)) and not pd_is_zero(M[i][nv][0]):
            # contradiction row: 0 = c(D); witness = multipliers
            witness = []
            for key in sorted(hist[i]):
                mu = hist[i][key]
                if not pd_is_zero(mu[0]):
                    witness.append((labels[key], pd_str(mu[0]) + (" / " + pd_str(mu[1]) if mu[1] != {0: Fraction(1)} else "")))
            return {"infeasible": True, "contradiction": pd_str(M[i][nv][0]) + " / " + pd_str(M[i][nv][1]),
                    "witness": witness}
    return {"infeasible": False, "witness": []}

def pillar3():
    out = {}
    out["universal_5_1_3_D"] = universal_5_1_3()
    w1 = lp_infeasible(True, 3, 1, 2)
    check(w1["infeasible"], "P3 LP infeasible [[3,1,2]]_D all D>=2 (witness exists)")
    out["witness_3_1_2_D"] = w1
    w2 = lp_infeasible(True, 4, 1, 3)
    check(w2["infeasible"], "P3 LP infeasible [[4,1,3]]_D all D>=2")
    out["witness_4_1_3_D"] = w2
    w3 = lp_infeasible(True, 5, 2, 3)
    check(w3["infeasible"], "P3 LP infeasible [[5,2,3]]_D all D>=2")
    out["witness_5_2_3_D"] = w3
    # verify the universal witnesses are strict for D=2..12 (contradiction != 0)
    for name, w, (n, k, d) in (("3_1_2", w1, (3, 1, 2)), ("4_1_3", w2, (4, 1, 3)), ("5_2_3", w3, (5, 2, 3))):
        strict = True
        for D in range(2, 13):
            r = lp_infeasible(False, n, k, d, D_val=D)
            if not r["infeasible"]:
                strict = False
        check(strict, "P3 witness %s strictly infeasible for every D=2..12" % name)
    # non-Singleton wall: search D=2 for (n,k,d) with Singleton n-k >= 2(d-1) but LP infeasible
    wall = None
    for n in range(5, 11):
        for k in range(0, n):
            for d in range(2, n + 1):
                if n - k >= 2 * (d - 1):
                    r = lp_infeasible(False, n, k, d, D_val=2)
                    if r["infeasible"]:
                        wall = (n, k, d, r)
                        break
            if wall:
                break
        if wall:
            break
    check(wall is not None, "P3 found non-Singleton LP wall (Singleton satisfied, LP infeasible)")
    if wall:
        n, k, d, r = wall
        out["non_singleton_wall"] = {"n": n, "k": k, "d": d, "D": 2,
                                     "singleton": "%d >= %d" % (n - k, 2 * (d - 1)),
                                     "witness": r["witness"], "contradiction": r["contradiction"]}
    return out

# ================================================================ PILLAR 4
def pillar4():
    out = {}
    # (a) non-isotropic S: n=2, D=2, gens X1 and Z1 (do not commute)
    p, n = 2, 2
    gens = [((1, 0), (0, 0)), ((0, 0), (1, 0))]
    gens = [g[0] + g[1] for g in gens]
    a, b, S, Sp, r, rb = code_data(gens, p, n)
    check(symplectic(gens[0], gens[1], p) != 0, "P4 control subgroup is non-isotropic")
    check(not macwilliams_holds(a, b, p, n, 1), "P4 non-isotropic S breaks MacWilliams identity")
    ineq_broken = any(not (0 <= a[j] <= b[j]) for j in range(n + 1))
    out["non_isotropic"] = {"a": a, "b": b, "macwilliams_holds": macwilliams_holds(a, b, p, n, 1),
                            "inequality_broken": ineq_broken}
    # (b) classical D-1 substitution on the five-qubit code
    D, n, k = 2, 5, 1
    a, b, _, _, _, _ = code_data(code_5_1_3(2), 2, 5)
    pa = {(n - j, j): a[j] for j in range(n + 1) if a[j] != 0}
    pb = {(n - j, j): b[j] for j in range(n + 1) if b[j] != 0}
    classical = p_compose_linear(pa, 1, D - 1, 1, -1)
    lhs = p_scale(classical, D ** (n - k))
    check(not p_eq(lhs, pb), "P4 classical (D-1) transform fails on quantum stabilizer code")
    # and the correct D^2-1 transform holds (control)
    check(p_eq(p_scale(T_D(pa, D), D ** (n - k)), pb), "P4 quantum (D^2-1) transform holds (control)")
    out["classical_D_minus_1_fails"] = True
    return out

# ================================================================ main
def main():
    p1 = pillar1()
    p2 = pillar2()
    p3 = pillar3()
    p4 = pillar4()
    cert = {
        "suite": "QUDIT_MACWILLIAMS_CERT",
        "scope": "Arbitrary-D quantum MacWilliams duality + Krawtchouk projector LP bounds",
        "arithmetic": "exact Z / Q (int, Fraction); zero floating point",
        "checks": {"total": TOTAL, "failures": FAILURES},
        "pillar1": p1,
        "pillar2": p2,
        "pillar3": p3,
        "pillar4": p4,
    }
    if FAILURES:
        cert["failed_labels"] = sorted(FAIL_LABELS)
    out_path = Path(__file__).resolve().parent / "QUDIT_MACWILLIAMS_CERT.json"
    text = json.dumps(cert, sort_keys=True, indent=1, separators=(",", ": "))
    out_path.write_text(text + "\n", encoding="utf-8")
    digest = hashlib.sha256((text + "\n").encode("utf-8")).hexdigest()
    print("TOTAL=%d FAILURES=%d" % (TOTAL, FAILURES))
    print("CERT_SHA256=%s" % digest)
    print("CERT_PATH=%s" % out_path)
    return 0 if FAILURES == 0 else 1

if __name__ == "__main__":
    raise SystemExit(main())
