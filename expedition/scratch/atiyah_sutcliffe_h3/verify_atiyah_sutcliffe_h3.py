#!/usr/bin/env python3
"""Exact zero-error verification suite for the n=3 / n=4 Atiyah-Sutcliffe
determinant in Euclidean R^2/R^3 and hyperbolic H^3 (Poincare ball).

All arithmetic is exact: fractions.Fraction inside a multiquadratic
extension Q(sqrt(d1), sqrt(d2), ..., i) represented as a dict from a
frozenset of squarefree moduli (use -1 for i) to a Fraction coefficient.
No floats, no RNG, no asserts.  Deterministic output.
"""

import json
import math
import hashlib
from fractions import Fraction
from itertools import combinations
from pathlib import Path

F = Fraction
failures = []
checks = []


def check(cond, label):
    checks.append({"label": label, "ok": bool(cond)})
    if not cond:
        failures.append(label)


# ---------------------------------------------------------------- MQ field
# element = dict {frozenset(int moduli) -> Fraction};  key K represents
# prod(sqrt(m) for m in K).  -1 in a key represents i.

ZERO = {}
ONE = {frozenset(): F(1)}
I = {frozenset([-1]): F(1)}


def mq_rat(f):
    f = F(f)
    if f == 0:
        return {}
    return {frozenset(): f}


def mq_root(m):
    m = int(m)
    if m == 1:
        return dict(ONE)
    return {frozenset([m]): F(1)}


def mq_add(a, b):
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, F(0)) + v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def mq_neg(a):
    return {k: -v for k, v in a.items()}


def mq_sub(a, b):
    return mq_add(a, mq_neg(b))


def mq_mul(a, b):
    out = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            sign = 1
            for m in k1 & k2:
                sign *= m
            key = k1 ^ k2
            out[key] = out.get(key, F(0)) + v1 * v2 * sign
    return {k: v for k, v in out.items() if v != 0}


def mq_conj(a):
    """Complex conjugate: flip the sign of every term containing i."""
    out = {}
    for k, v in a.items():
        key = k ^ frozenset([-1])
        out[key] = v
    return out


def mq_abs2(a):
    r = mq_mul(a, mq_conj(a))
    return r.get(frozenset(), F(0)) if mq_is_rational(r) else None


def mq_is_rational(a):
    return all(k == frozenset() for k in a)


def mq_inv(a):
    if not a:
        raise ZeroDivisionError("inverse of zero")
    if mq_is_rational(a):
        return {frozenset(): 1 / a[frozenset()]}
    gens = sorted(set().union(*[set(k) for k in a]))
    # product of all conjugates except the identity conjugate
    acc = dict(ONE)
    n_sub = 1 << len(gens)
    for mask in range(1, n_sub):
        flip = frozenset(gens[b] for b in range(len(gens)) if mask >> b & 1)
        term = {k ^ flip: (v if len(k & flip) % 2 == 0 else -v) for k, v in a.items()}
        acc = mq_mul(acc, term)
    norm = mq_mul(a, acc)  # rational
    nf = norm[frozenset()]
    return {k: v / nf for k, v in acc.items()}


def mq_div(a, b):
    return mq_mul(a, mq_inv(b))


def mq_is_zero(a):
    return len(a) == 0


def mq_eq(a, b):
    return a == b


def mq_sqrt_fraction(f):
    """Exact sqrt of a nonnegative Fraction as an MQ element."""
    f = F(f)
    if f < 0:
        raise ValueError("sqrt of negative")
    if f == 0:
        return {}
    n = f.numerator * f.denominator  # sqrt(f) = sqrt(n)/denominator
    sf, sq = 1, 1
    p = 2
    m = n
    while p * p <= m:
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        if e % 2 == 1:
            sf *= p
        sq *= p ** (e // 2)
        p += 1
    sf *= m
    if sf == 1:
        return {frozenset(): F(sq, f.denominator)}
    return {frozenset([sf]): F(sq, f.denominator)}


def mq_str(a):
    if not a:
        return "0"
    parts = []
    for k in sorted(a.keys(), key=lambda s: (len(s), sorted(s))):
        v = a[k]
        mods = sorted(k)
        sym = "*".join(("i" if m == -1 else "sqrt(%d)" % m) for m in mods)
        if not sym:
            parts.append("%s" % v)
        elif v == 1:
            parts.append(sym)
        elif v == -1:
            parts.append("-" + sym)
        else:
            parts.append("%s*%s" % (v, sym))
    return " + ".join(parts).replace("+ -", "- ")


# ------------------------------------------------------------- polynomials
def poly_mul(p, q):
    out = [ZERO] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if not a:
            continue
        for j, b in enumerate(q):
            if not b:
                continue
            out[i + j] = mq_add(out[i + j], mq_mul(a, b))
    return out


def det_mq(rows):
    n = len(rows)
    m = [list(r) for r in rows]
    det = dict(ONE)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if m[r][col]:
                piv = r
                break
        if piv is None:
            return {}
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            det = mq_neg(det)
        det = mq_mul(det, m[col][col])
        inv = mq_inv(m[col][col])
        for r in range(col + 1, n):
            if m[r][col]:
                factor = mq_mul(m[r][col], inv)
                for c in range(col, n):
                    m[r][c] = mq_sub(m[r][c], mq_mul(factor, m[col][c]))
    return det


def as_det(zp, n):
    """Normalized Atiyah-Sutcliffe determinant det(P)/Delta where row i of
    P holds coefficients of prod_{j!=i} (b_ij t - a_ij) for the
    homogeneous boundary point z_ij = a_ij / b_ij (handles z = infinity)."""
    rows = []
    for i in range(n):
        poly = [dict(ONE)]
        for j in range(n):
            if j == i:
                continue
            a, b = zp[(i, j)]
            poly = poly_mul(poly, [mq_neg(a), b])
        poly += [ZERO] * (n - len(poly))
        rows.append(poly)
    detp = det_mq(rows)
    delta = dict(ONE)
    for i, j in combinations(range(n), 2):
        a_ij, b_ij = zp[(i, j)]
        a_ji, b_ji = zp[(j, i)]
        delta = mq_mul(delta, mq_sub(mq_mul(a_ij, b_ji), mq_mul(a_ji, b_ij)))
    return mq_div(detp, delta)


# ------------------------------------------------------- Euclidean geometry
def euclidean_directions(pts, sides):
    """pts: list of (x, y) with x Fraction, y MQ dict.  sides[(i,j)] = |p_i-p_j|
    as MQ element.  Returns zp[(i,j)] = (a, b) with z = u_x + i u_y."""
    n = len(pts)
    zp = {}
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            dx = mq_sub(pts[j][0] if isinstance(pts[j][0], dict) else mq_rat(pts[j][0]),
                        pts[i][0] if isinstance(pts[i][0], dict) else mq_rat(pts[i][0]))
            dy = mq_sub(pts[j][1], pts[i][1])
            L = sides[(i, j)]
            ux = mq_div(dx, L)
            uy = mq_div(dy, L)
            zp[(i, j)] = (mq_add(ux, mq_mul(I, uy)), dict(ONE))
    return zp


def D_eucl_en(a, b, c):
    a, b, c = F(a), F(b), F(c)
    return 1 + (a + b - c) * (a + c - b) * (b + c - a) / (8 * a * b * c)


def triangle_points(a, b, c):
    """v1=(0,0), v2=(c,0), v3=(x,y); a=|v2-v3|, b=|v1-v3|, c=|v1-v2|."""
    a, b, c = F(a), F(b), F(c)
    x = (b * b + c * c - a * a) / (2 * c)
    y2 = b * b - x * x
    y = mq_sqrt_fraction(y2)
    pts = [(mq_rat(F(0)), {}), (mq_rat(c), {}), (mq_rat(x), y)]
    sides = {}
    for (i, j), L in [((0, 1), c), ((0, 2), b), ((1, 2), a)]:
        sides[(i, j)] = sides[(j, i)] = mq_rat(L)
    return pts, sides


# ------------------------------------------------------- hyperbolic H^3
def _sq(x):
    return mq_mul(x, x) if isinstance(x, dict) else x * x


def _add(a, b):
    return mq_add(a, b) if isinstance(a, dict) or isinstance(b, dict) else a + b


def _sub(a, b):
    return mq_sub(a, b) if isinstance(a, dict) or isinstance(b, dict) else a - b


def _div(a, b):
    return mq_div(a, b) if isinstance(a, dict) or isinstance(b, dict) else a / b


def lorentz(p):
    q = _sq(p[0]) + _sq(p[1]) + _sq(p[2])
    den = _sub(1, q)
    return [_div(_add(1, q), den)] + [_div(_add(x + x, 0) if not isinstance(x, dict) else mq_add(x, x), den) for x in p]


def lorentz_dot(X, Y):
    return -X[0] * Y[0] + sum(X[k] * Y[k] for k in (1, 2, 3))


def cosh_ball(p, q):
    num = sum((p[k] - q[k]) ** 2 for k in range(3))
    return 1 + 2 * num / ((1 - sum(x * x for x in p)) * (1 - sum(x * x for x in q)))


def hyp_zp(pts):
    """Boundary endpoints of geodesic rays for Poincare ball points pts."""
    n = len(pts)
    X = [lorentz(p) for p in pts]
    zp = {}
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            c = cosh_ball(pts[i], pts[j])
            c_l = lorentz_dot(X[i], X[j])
            check(c == -c_l, "cosh matches Lorentz inner product (%d,%d)" % (i, j))
            s = mq_sqrt_fraction(c * c - 1)
            cq = mq_sub(mq_rat(c), s)
            N = []
            for k in range(4):
                Nk = mq_rat(X[j][k])
                if k == 0:
                    Nk = mq_sub(Nk, mq_mul(cq, mq_rat(X[i][0])))
                else:
                    Nk = mq_sub(Nk, mq_mul(cq, mq_rat(X[i][k])))
                N.append(Nk)
            nn = mq_add(mq_neg(mq_mul(N[0], N[0])),
                        mq_add(mq_mul(N[1], N[1]),
                               mq_add(mq_mul(N[2], N[2]), mq_mul(N[3], N[3]))))
            check(mq_is_zero(nn), "N_ij null: <N,N>_L == 0 (%d,%d)" % (i, j))
            inv0 = mq_inv(N[0])
            u = [mq_mul(N[k], inv0) for k in (1, 2, 3)]
            a = mq_add(u[0], mq_mul(I, u[1]))
            b = mq_add(u[2], dict(ONE))
            if mq_is_zero(b):
                # south pole u = (0,0,-1): stereographic infinity
                a, b = dict(ONE), ZERO
            zp[(i, j)] = (a, b)
    return zp


# ------------------------------------------------- rational interpolation
def solve_linear(A, b):
    n = len(A)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        inv = 1 / M[col][col]
        M[col] = [x * inv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [x - fac * y for x, y in zip(M[r], M[col])]
    return [M[i][n] for i in range(n)]


def fit_rational(pts, deg):
    """Fit y = P(u)/Q(u), deg P <= deg, deg Q = deg with leading coeff 1.
    pts: list of (Fraction u, Fraction y).  Uses 2*deg+1 points, verifies rest."""
    u = [p[0] for p in pts]
    y = [p[1] for p in pts]
    n = 2 * deg + 1
    A, b = [], []
    for i in range(n):
        row = [u[i] ** k for k in range(deg + 1)]
        row += [-y[i] * u[i] ** k for k in range(deg)]
        A.append(row)
        b.append(-y[i] * u[i] ** deg)
    sol = solve_linear(A, b)
    P = sol[: deg + 1]
    Q = sol[deg + 1:] + [F(1)]
    for ui, yi in pts:
        pv = sum(P[k] * ui ** k for k in range(deg + 1))
        qv = sum(Q[k] * ui ** k for k in range(deg + 1))
        if qv == 0 or pv != yi * qv:
            return None
    return P, Q


def ratfun_eval(P, Q, u):
    pv = sum(P[k] * u ** k for k in range(len(P)))
    qv = sum(Q[k] * u ** k for k in range(len(Q)))
    return pv / qv


# =============================================================== PILLAR 1
def pillar1():
    triples = [(3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (13, 14, 15),
               (5, 5, 6), (5, 5, 8), (10, 17, 21), (3, 4, 7), (1, 1, 1)]
    for (a, b, c) in triples:
        pts, sides = triangle_points(a, b, c)
        zp = euclidean_directions(pts, sides)
        d_direct = as_det(zp, 3)
        d_en = D_eucl_en(a, b, c)
        check(mq_eq(d_direct, mq_rat(d_en)),
              "P1 det match a,b,c=(%d,%d,%d): %s vs %s" % (a, b, c, mq_str(d_direct), d_en))
        tri = (a + b >= c) and (a + c >= b) and (b + c >= a)
        if tri:
            check(F(1) <= d_en <= F(9, 8), "P1 bounds (%d,%d,%d) D=%s" % (a, b, c, d_en))
            if (a + b == c) or (a + c == b) or (b + c == a):
                check(d_en == 1, "P1 collinear D==1 (%d,%d,%d)" % (a, b, c))
            if a == b == c:
                check(d_en == F(9, 8), "P1 equilateral D==9/8")
    # universal Schur identities on the test triples + 100 ordered triples
    grid = []
    a = 1
    while len(grid) < 100:
        for b in range(1, a + 1):
            for c in range(1, b + 1):
                grid.append((a, b, c))
                if len(grid) == 100:
                    break
            if len(grid) == 100:
                break
        a += 1
    all_triples = [(a, b, c) for (a, b, c) in triples] + grid
    ok1 = ok2 = True
    for (a, b, c) in all_triples:
        a, b, c = F(a), F(b), F(c)
        lhs = a * b * c - (a + b - c) * (a + c - b) * (b + c - a)
        r1 = (a - b) ** 2 * (a + b - c) + c * (a - c) * (b - c)
        r2 = a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b)
        if lhs != r1:
            ok1 = False
        if lhs != r2:
            ok2 = False
    check(ok1, "P1 Schur identity 1 (all triples + grid of 100)")
    check(ok2, "P1 Schur identity 2 (Schur form, all triples + grid of 100)")
    return {"tested_triples": ["%d,%d,%d" % t for t in triples], "grid_size": 100}


# =============================================================== PILLAR 2
def pillar2():
    out = {}
    # (a) hyperbolic collinear
    coll = []
    for r in [F(1, 5), F(1, 3), F(1, 2), F(2, 3), F(4, 5)]:
        pts = [(F(0), F(0), -r), (F(0), F(0), F(0)), (F(0), F(0), r)]
        d = as_det(hyp_zp(pts), 3)
        a2 = mq_abs2(d)
        check(a2 == 1 and mq_is_rational(d) or a2 == 1,
              "P2a collinear r=%s |D|==1 (D=%s)" % (r, mq_str(d)))
        coll.append({"r": str(r), "D": mq_str(d)})
    out["collinear"] = coll
    # (b) hyperbolic equilateral, exact closed form in u = r^2
    radii = [F(1, 10), F(1, 5), F(1, 3), F(1, 2), F(2, 3), F(4, 5)]
    extra = [F(1, k) for k in range(2, 13)] + [F(3, 7), F(5, 9)]
    vals = {}
    for r in radii + extra:
        pts = [(r, F(0), F(0)),
               (mq_rat(-r / 2), mq_mul(mq_root(3), mq_rat(r / 2)), F(0)),
               (mq_rat(-r / 2), mq_neg(mq_mul(mq_root(3), mq_rat(r / 2))), F(0))]
        d = as_det(hyp_zp(pts), 3)
        a2 = mq_abs2(d)
        check(a2 is not None, "P2b |D|^2 rational r=%s" % r)
        vals[r] = a2
    eq_pts = [(r, vals[r]) for r in radii + extra]
    closed = None
    for deg in range(1, 8):
        fit = fit_rational(eq_pts, deg)
        if fit is not None:
            closed = fit
            break
    check(closed is not None, "P2b closed form fit in u=r^2")
    P, Q = closed
    out["eq_closed_abs2"] = {"P": [str(x) for x in P], "Q": [str(x) for x in Q]}
    seq = []
    prev = None
    for r in radii:
        v = vals[r]
        check(v > F(81, 64), "P2b D^2 > (9/8)^2 r=%s (%s)" % (r, v))
        if prev is not None:
            check(v > prev, "P2b strictly increasing at r=%s" % r)
        prev = v
        seq.append({"r": str(r), "abs2": str(v)})
    out["eq_values"] = seq
    lim0 = ratfun_eval(P, Q, F(0))
    lim1 = ratfun_eval(P, Q, F(1))
    check(lim0 == F(81, 64), "P2b lim r->0 |D|^2 == 81/64 (D=9/8)")
    out["eq_limit_r0_abs2"] = str(lim0)
    out["eq_limit_ideal_abs2"] = str(lim1)
    # (c) right-isosceles + Mobius invariance
    ri = []
    t, gamma = F(3, 5), F(5, 4)
    for r in [F(1, 5), F(1, 3), F(1, 2), F(2, 3), F(3, 4)]:
        pts = [(F(0), F(0), F(0)), (r, F(0), F(0)), (F(0), r, F(0))]
        d = as_det(hyp_zp(pts), 3)
        a2 = mq_abs2(d)
        # exact D_Eucl(1,1,sqrt2) = 1 + (2 - sqrt2)*sqrt2*sqrt2/(8*sqrt2)
        s2 = mq_root(2)
        num = mq_sub(mq_rat(2), s2)  # (2 - sqrt2)
        den = mq_mul(mq_rat(8), s2)
        d_eucl_val = mq_add(mq_rat(1), mq_div(mq_mul(num, mq_mul(s2, s2)), den))
        de2 = mq_abs2(d_eucl_val)
        check(a2 > de2, "P2c |D_H|^2 > D_Eucl(1,1,sqrt2)^2 r=%s" % r)
        # exact Mobius boost invariance
        boosted = []
        for p in pts:
            x, y, z = p
            denb = 1 + t * x
            boosted.append(((x + t) / denb, (y / gamma) / denb, (z / gamma) / denb))
        d2 = as_det(hyp_zp(boosted), 3)
        check(mq_eq(d, d2), "P2c PSL(2,C) invariance r=%s" % r)
        ri.append({"r": str(r), "D": mq_str(d), "abs2": str(a2)})
    out["right_isosceles"] = ri
    return out


# =============================================================== PILLAR 3
def tetra_points(r):
    vs = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    return [(F(r * a), F(r * b), F(r * c)) for (a, b, c) in vs]


def euclidean_tetra_z(r):
    pts = tetra_points(r)
    zp = {}
    n = 4
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            d = [pts[j][k] - pts[i][k] for k in range(3)]
            L = mq_sqrt_fraction(sum(x * x for x in d))
            u = [mq_div(mq_rat(x), L) for x in d]
            zp[(i, j)] = (mq_add(u[0], mq_mul(I, u[1])), mq_add(u[2], dict(ONE)))
    return zp


def pillar3():
    out = {}
    d_eucl = as_det(euclidean_tetra_z(F(1)), 4)
    a2_eucl = mq_abs2(d_eucl)
    out["euclidean_tetra_abs2"] = str(a2_eucl)
    out["euclidean_tetra_D"] = mq_str(d_eucl)
    check(mq_abs2(d_eucl) is not None and a2_eucl > 0, "P3 Euclidean |D4|>0")
    check(a2_eucl >= 1, "P3 Euclidean |D4|^2 >= 1 (C2 euclid)")
    radii = [F(1, 10), F(1, 5), F(1, 4), F(1, 3), F(1, 2)]
    rows = []
    for r in radii:
        zp = hyp_zp(tetra_points(r))
        d4 = as_det(zp, 4)
        a4 = mq_abs2(d4)
        check(a4 is not None and a4 > 0, "P3 C1 r=%s |D4|>0" % r)
        check(a4 >= 1, "P3 C2 r=%s |D4|^2>=1 (%s)" % (r, a4))
        prod3 = F(1)
        faces = []
        for k in range(4):
            sub = [i for i in range(4) if i != k]
            zsub = {}
            for i in sub:
                for j in sub:
                    if i != j:
                        zsub[(sub.index(i), sub.index(j))] = zp[(i, j)]
            d3 = as_det(zsub, 3)
            f3 = mq_abs2(d3)
            faces.append(str(f3))
            prod3 *= f3
        check(a4 >= prod3, "P3 C3 r=%s |D4|^2 >= prod|D3| (%s vs %s)" % (r, a4, prod3))
        rows.append({"r": str(r), "abs2_D4": str(a4), "faces_abs2": faces,
                     "margin": str(a4 / prod3)})
    out["hyperbolic_tetra"] = rows
    # Euclidean face product for the r->0 margin
    ze = euclidean_tetra_z(F(1))
    prod3e = F(1)
    for k in range(4):
        sub = [i for i in range(4) if i != k]
        zsub = {}
        for i in sub:
            for j in sub:
                if i != j:
                    zsub[(sub.index(i), sub.index(j))] = ze[(i, j)]
        prod3e *= mq_abs2(as_det(zsub, 3))
    out["euclidean_margin"] = str(a2_eucl / prod3e)
    return out


def main():
    cert = {
        "suite": "atiyah_sutcliffe_h3_exact_verification",
        "arithmetic": "fractions.Fraction + exact multiquadratic Q(sqrt(d),i)",
        "rng": "deterministic, seed 0, no randomness used",
        "pillar1": pillar1(),
        "pillar2": pillar2(),
        "pillar3": pillar3(),
    }
    cert["checks_total"] = len(checks)
    cert["failures"] = failures
    cert["failures_count"] = len(failures)
    cert["all_checks_passed"] = len(failures) == 0
    cert["checks"] = checks
    here = Path(__file__).resolve().parent
    out = here / "ATIYAH_SUTCLIFFE_H3_CERT.json"
    text = json.dumps(cert, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    out.write_text(text + "\n", encoding="utf-8")
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
    print("checks=%d failures=%d all_checks_passed=%s" %
          (len(checks), len(failures), cert["all_checks_passed"]))
    print("cert_sha256=" + digest)
    if failures:
        for f in failures[:20]:
            print("FAIL: " + f)


if __name__ == "__main__":
    main()
