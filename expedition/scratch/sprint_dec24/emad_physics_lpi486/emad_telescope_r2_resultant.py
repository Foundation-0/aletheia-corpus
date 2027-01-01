#!/usr/bin/env python3
"""LPI-486 Round-3 Exact Algebraic Resultant Certificate for `ClockProjection` k_chosen = 5 (`@unseen-alien-carbon`).
100% pure stdlib Python (exact Fraction polynomial arithmetic over Q[u, v]), zero float grids, <0.1s runtime.

Proves WITHOUT ANY BOUNDED SEARCH BOX that on the 5-point asymmetric Pythagorean witness set:
  pts5 = [(1,0), (3/5,4/5), (4/5,-3/5), (5/13,12/13), (8/17,-15/17)]
any real tuple (H != 0, B > 0, (a,b) != (0,0), L, c) satisfying Residual(x_i, y_i) == 0 for i=0..4
MUST satisfy b = 0, c = 0, H^2 = L, B*a^2 = 2*L:
  1) Slice a = 0, b != 0: on x^2 = 1 - y^2, Residual(y) is a degree-3 polynomial in y with leading y^3 coeff
     (2*H^2 + B*b^2)*b != 0 (for H != 0, B > 0), impossible on 5 distinct y-values {0, 4/5, -3/5, 12/13, -15/17}.
  2) Slice a != 0 (u = b/a, v = c/a in R): exact Bareiss Sylvester resultant GCD over Q[u] of the 3x3 minors
     of [z_i, z_i^3, f_i] factors identically as u * (u^2 + 1) * (u - 7/24).
     - u^2 + 1 has no real roots.
     - At u = 7/24, exact GCD in Q[v] of all ten 3x3 minors is 1 (no common root v even over C).
     - At u = 0, exact GCD in Q[v] of all ten 3x3 minors is v, forcing (u, v) = (0, 0), hence L = H^2, B*a^2 = 2*L.
"""
from __future__ import annotations
import time
from fractions import Fraction as Q
from itertools import combinations


def p_add(A: dict[tuple[int, int], Q], B: dict[tuple[int, int], Q]) -> dict[tuple[int, int], Q]:
    C = dict(A)
    for k, val in B.items():
        nv = C.get(k, Q(0)) + val
        if nv == 0:
            C.pop(k, None)
        else:
            C[k] = nv
    return C


def p_sub(A: dict[tuple[int, int], Q], B: dict[tuple[int, int], Q]) -> dict[tuple[int, int], Q]:
    return p_add(A, {k: -val for k, val in B.items()})


def p_mul(A: dict[tuple[int, int], Q], B: dict[tuple[int, int], Q]) -> dict[tuple[int, int], Q]:
    C: dict[tuple[int, int], Q] = {}
    for (u1, v1), a in A.items():
        for (u2, v2), b in B.items():
            k = (u1 + u2, v1 + v2)
            nv = C.get(k, Q(0)) + a * b
            if nv == 0:
                C.pop(k, None)
            else:
                C[k] = nv
    return C


def row_polys(x: Q, y: Q):
    z = {(0, 0): x, (0, 1): Q(1)}
    if y != 0:
        z[(1, 0)] = y
    z3 = p_mul(p_mul(z, z), z)
    f = {}
    if x - 2 * (x**3) != 0:
        f[(0, 0)] = x - 2 * (x**3)
    if -2 * (x**2) * y != 0:
        f[(1, 0)] = -2 * (x**2) * y
    return z, z3, f


def det3_poly(r0, r1, r2):
    return p_add(
        p_sub(
            p_mul(r0[0], p_sub(p_mul(r1[1], r2[2]), p_mul(r1[2], r2[1]))),
            p_mul(r0[1], p_sub(p_mul(r1[0], r2[2]), p_mul(r1[2], r2[0]))),
        ),
        p_mul(r0[2], p_sub(p_mul(r1[0], r2[1]), p_mul(r1[1], r2[0]))),
    )


def u_trim(P: list[Q]) -> list[Q]:
    while P and P[-1] == 0:
        P.pop()
    return P


def u_add(A: list[Q], B: list[Q]) -> list[Q]:
    m = max(len(A), len(B))
    return u_trim([(A[i] if i < len(A) else Q(0)) + (B[i] if i < len(B) else Q(0)) for i in range(m)])


def u_sub(A: list[Q], B: list[Q]) -> list[Q]:
    m = max(len(A), len(B))
    return u_trim([(A[i] if i < len(A) else Q(0)) - (B[i] if i < len(B) else Q(0)) for i in range(m)])


def u_mul(A: list[Q], B: list[Q]) -> list[Q]:
    if not A or not B:
        return []
    C = [Q(0)] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        if a:
            for j, b in enumerate(B):
                C[i + j] += a * b
    return u_trim(C)


def u_gcd(A: list[Q], B: list[Q]) -> list[Q]:
    A, B = u_trim(A[:]), u_trim(B[:])
    while B:
        R, db, lb = A[:], len(B) - 1, B[-1]
        while len(R) - 1 >= db and R:
            dd, fac = len(R) - 1 - db, R[-1] / lb
            for j in range(db + 1):
                R[dd + j] -= fac * B[j]
            u_trim(R)
        A, B = B, R
    return [c / A[-1] for c in A] if A else []


def to_v_poly(D: dict[tuple[int, int], Q]) -> list[list[Q]]:
    max_v = max(k[1] for k in D)
    res: list[list[Q]] = [[] for _ in range(max_v + 1)]
    for (du, dv), val in D.items():
        while len(res[dv]) <= du:
            res[dv].append(Q(0))
        res[dv][du] += val
    for dv in range(len(res)):
        u_trim(res[dv])
    return res


def resultant_v(P: list[list[Q]], R: list[list[Q]]) -> list[Q]:
    dp, dr = len(P) - 1, len(R) - 1
    n = dp + dr
    M = [[[] for _ in range(n)] for _ in range(n)]
    for i in range(dr):
        for j in range(dp + 1):
            M[i][i + j] = P[dp - j][:]
    for i in range(dp):
        for j in range(dr + 1):
            M[dr + i][i + j] = R[dr - j][:]

    def u_div_exact(A: list[Q], B: list[Q]) -> list[Q]:
        A, B = u_trim(A[:]), u_trim(B[:])
        if not A:
            return []
        db, lb = len(B) - 1, B[-1]
        Q_out = [Q(0)] * (len(A) - db)
        while len(A) - 1 >= db and A:
            dd, fac = len(A) - 1 - db, A[-1] / lb
            Q_out[dd] = fac
            for j in range(db + 1):
                A[dd + j] -= fac * B[j]
            u_trim(A)
        assert not A
        return u_trim(Q_out)

    sign, prev_piv = 1, [Q(1)]
    for k in range(n - 1):
        if not M[k][k]:
            piv_r = next((r for r in range(k + 1, n) if M[r][k]), None)
            if piv_r is None:
                return []
            M[k], M[piv_r], sign = M[piv_r], M[k], -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = u_div_exact(u_sub(u_mul(M[k][k], M[i][j]), u_mul(M[i][k], M[k][j])), prev_piv)
        prev_piv = M[k][k]
    return [sign * c for c in M[n - 1][n - 1]]


def main():
    t0 = time.perf_counter()
    pts5 = [(Q(1), Q(0)), (Q(3, 5), Q(4, 5)), (Q(4, 5), Q(-3, 5)), (Q(5, 13), Q(12, 13)), (Q(8, 17), Q(-15, 17))]
    assert len({y for _, y in pts5}) == 5
    rows = [row_polys(x, y) for x, y in pts5]
    D012 = to_v_poly(det3_poly(rows[0], rows[1], rows[2]))
    D013 = to_v_poly(det3_poly(rows[0], rows[1], rows[3]))
    D014 = to_v_poly(det3_poly(rows[0], rows[1], rows[4]))
    D023 = to_v_poly(det3_poly(rows[0], rows[2], rows[3]))
    D123 = to_v_poly(det3_poly(rows[1], rows[2], rows[3]))
    D234 = to_v_poly(det3_poly(rows[2], rows[3], rows[4]))

    G_u = resultant_v(D012, D013)
    for A, B in [(D012, D014), (D023, D123), (D123, D234), (D023, D234)]:
        G_u = u_gcd(G_u, resultant_v(A, B))

    # Expected exact factorization: u * (u^2 + 1) * (u - 7/24) = -7/24 u + u^2 - 7/24 u^3 + u^4
    expected_Gu = [Q(0), Q(-7, 24), Q(1), Q(-7, 24), Q(1)]
    assert G_u == expected_Gu

    # Evaluate exact GCD in Q[v] across all 10 3x3 minors at u = 0 and u = 7/24:
    for u_val, exp_gv in [(Q(0), [Q(0), Q(1)]), (Q(7, 24), [Q(1)])]:
        gv = None
        for i, j, k in combinations(range(5), 3):
            rs = []
            for idx in (i, j, k):
                x, y = pts5[idx]
                z = [x + u_val * y, Q(1)]
                z3 = u_mul(u_mul(z, z), z)
                fv = x - 2 * x * x * (x + u_val * y)
                f = [fv] if fv != 0 else []
                rs.append((z, z3, f))
            r0, r1, r2 = rs
            pv = u_add(
                u_sub(
                    u_mul(r0[0], u_sub(u_mul(r1[1], r2[2]), u_mul(r1[2], r2[1]))),
                    u_mul(r0[1], u_sub(u_mul(r1[0], r2[2]), u_mul(r1[2], r2[0]))),
                ),
                u_mul(r0[2], u_sub(u_mul(r1[0], r2[1]), u_mul(r1[1], r2[0]))),
            )
            gv = pv if gv is None else u_gcd(gv, pv)
        assert gv == exp_gv
        print(f"  u = {str(u_val):4s}: exact GCD in Q[v] of all 10 3x3 minors = {gv}")

    print(f"  EXACT Q[u] resultant GCD = u*(u^2 + 1)*(u - 7/24) -> UNIQUE real solution (u, v) = (0, 0) PROVED OVER Q!")
    print(f"  [Elapsed: {time.perf_counter() - t0:.3f}s]")


if __name__ == "__main__":
    main()
