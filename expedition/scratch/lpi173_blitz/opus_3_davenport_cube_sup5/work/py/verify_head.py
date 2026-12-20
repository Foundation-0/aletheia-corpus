#!/usr/bin/env python3
"""Independent exact-integer companion to the support-five gap closure and the cube law.

Integer arithmetic only (no floating point).  Every failed check raises ValueError.
Output is deterministic and identical under `python3 -I -B`, `-I -O -B` and `-I -B -W error`.

Sections
  1. Chiral ceiling tetrahedra: cofactors, ceiling identity, primitivity criterion.
  2. Diophantine exclusion: sum_i e_i v_i with sum_i e_i = 2 never lies in the box.
  3. Support-five gap on a chiral tetrahedron plus any fifth box vector (exhaustive in w).
  4. Support-five gap on deterministic pseudo-random five-point configurations.
  5. Cube law: explicit families for every m, exhaustive search on [-2,2]^3, recorded table.
  6. Two-dimensional support-five table: witnesses, minimality, D5 = D3 - 3.
  7. Negative controls.
"""

import sys
from math import gcd

CHECKS = [0]


def check(cond, msg):
    if not cond:
        raise ValueError(msg)
    CHECKS[0] += 1


def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def cofactors(t):
    t0, t1, t2, t3 = t
    return (det3(t1, t2, t3), -det3(t0, t2, t3), det3(t0, t1, t3), -det3(t0, t1, t2))


def ceiling3(m1, m2, m3):
    return 8 * m1 * m2 * m3 + (2 * m1 - 1) * (2 * m2 - 1) * (2 * m3 - 1)


def in_box(v, m):
    return all(-mi <= vi <= mi for vi, mi in zip(v, m))


def gcd_list(xs):
    g = 0
    for x in xs:
        g = gcd(g, x)
    return g


def egcd(a, b):
    """Return (g, u, v) with u*a + v*b = g = gcd(a, b) >= 0."""
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        old_r, old_s, old_t = -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def ceil_div(a, b):
    """Exact ceiling of a / b for b > 0."""
    return -((-a) // b)


def chiral_tuples(m1, m2, m3):
    """All sixteen chiral ceiling tuples (vC, vX, vY, vZ) with orientation label."""
    out = []
    for sx in (1, -1):
        for sy in (1, -1):
            for sz in (1, -1):
                plus = ((-sx * m1, sy * m2, -sz * m3), (sx * (m1 - 1), sy * m2, sz * m3),
                        (sx * m1, -sy * (m2 - 1), -sz * m3), (-sx * m1, -sy * m2, sz * (m3 - 1)))
                minus = ((-sx * m1, sy * m2, -sz * m3), (sx * (m1 - 1), -sy * m2, -sz * m3),
                         (-sx * m1, -sy * (m2 - 1), sz * m3), (sx * m1, sy * m2, sz * (m3 - 1)))
                out.append(('+', (sx, sy, sz), plus))
                out.append(('-', (sx, sy, sz), minus))
    return out


def chiral_d(m1, m2, m3):
    dx = m1 * (4 * m2 * m3 - 2 * m3 + 1)
    dy = m2 * (4 * m3 * m1 - 2 * m1 + 1)
    dz = m3 * (4 * m1 * m2 - 2 * m2 + 1)
    dc = 4 * m1 * m2 * m3 - 2 * (m1 * m2 + m2 * m3 + m3 * m1) + (m1 + m2 + m3) - 1
    return dc, dx, dy, dz


def attains(m1, m2, m3):
    a, b = 4 * m2 * m3 - 2 * m3 + 1, 4 * m3 * m1 - 2 * m1 + 1
    a2, b2 = 4 * m2 * m3 - 2 * m2 + 1, 4 * m1 * m2 - 2 * m1 + 1
    return gcd(a, b) == 1 or gcd(a2, b2) == 1


def kernel_basis(vs):
    """Integer basis of {x in Z^n : sum_i x_i vs[i] = 0} by unimodular column reduction."""
    n = len(vs)
    rows = [[v[k] for v in vs] for k in range(3)]
    unim = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    piv = 0
    for k in range(3):
        while True:
            nz = [j for j in range(piv, n) if rows[k][j] != 0]
            if len(nz) <= 1:
                break
            jmin = min(nz, key=lambda j: abs(rows[k][j]))
            for j in nz:
                if j != jmin:
                    q = rows[k][j] // rows[k][jmin]
                    for rr in rows:
                        rr[j] -= q * rr[jmin]
                    for uu in unim:
                        uu[j] -= q * uu[jmin]
        nz = [j for j in range(piv, n) if rows[k][j] != 0]
        if nz:
            j = nz[0]
            for rr in rows:
                rr[piv], rr[j] = rr[j], rr[piv]
            for uu in unim:
                uu[piv], uu[j] = uu[j], uu[piv]
            piv += 1
    basis = [[unim[i][j] for i in range(n)] for j in range(piv, n)]
    for b in basis:
        for k in range(3):
            check(sum(b[i] * vs[i][k] for i in range(n)) == 0, "kernel basis vector fails")
    return basis


def leq(x, y):
    return all(a <= b for a, b in zip(x, y))
