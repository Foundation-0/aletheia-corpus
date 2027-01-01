#!/usr/bin/env python3
"""Icosahedral triple eigenvalue versus det G_7 = 0.

Ngô's floor (2-phi)/(2+phi) is lambda_min of the unit Gram on triple (0,1,2).
The GTZ objective on the same frame is the maximum over the 20 triples of
lambda_min(S_C), with S_C = 3 * sum_{i in C} u_i u_i^T.
det G_7 = 0 is the dimension of Sym_3 and does not determine either number.
Arithmetic is exact in Z[phi], phi^2 = phi + 1. Pairs are (a, b) = a + b*phi.
"""
from itertools import combinations


def padd(p, q):
    return (p[0] + q[0], p[1] + q[1])


def psub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def pmul(p, q):
    a1, b1 = p
    a2, b2 = q
    return (a1 * a2 + b1 * b2, a1 * b2 + b1 * a2 + b1 * b2)


def pscale(k, p):
    return (k * p[0], k * p[1])


def dot(u, v):
    acc = (0, 0)
    for a, b in zip(u, v):
        acc = padd(acc, pmul(a, b))
    return acc


def gram(vs):
    return [[dot(u, v) for v in vs] for u in vs]


def det3(M):
    a, b, c = M[0]
    d, e, f = M[1]
    g, h, i = M[2]

    def minor(p, q, r, s):
        return psub(pmul(p, s), pmul(q, r))

    t1 = pmul(a, minor(e, f, h, i))
    t2 = pmul(b, minor(d, f, g, i))
    t3 = pmul(c, minor(d, e, g, h))
    return padd(psub(t1, t2), t3)


def charpoly(M):
    """det(t I - M) = t^3 + c2 t^2 + c1 t + c0, coefficients in Z[phi]."""
    tr = padd(padd(M[0][0], M[1][1]), M[2][2])

    def minor(a, b, c, d):
        return psub(pmul(a, d), pmul(b, c))

    s1 = padd(
        padd(minor(M[0][0], M[0][1], M[1][0], M[1][1]),
             minor(M[0][0], M[0][2], M[2][0], M[2][2])),
        minor(M[1][1], M[1][2], M[2][1], M[2][2]),
    )
    return (pscale(-1, det3(M)), s1, pscale(-1, tr), (1, 0))


def eval_poly(coeffs, x):
    acc = (0, 0)
    for c in reversed(coeffs):
        acc = padd(pmul(acc, x), c)
    return acc


def to_float(p):
    phi = (1 + 5 ** 0.5) / 2
    return p[0] + p[1] * phi


def cubic_roots(cp):
    """Real roots of c0 + c1 t + c2 t^2 + t^3."""
    import math
    c0, c1, c2 = (to_float(c) for c in cp[:3])
    a, b, c = c2, c1, c0
    p = b - a * a / 3
    q = c + (2 * a * a * a - 9 * a * b) / 27
    disc = (q / 2) ** 2 + (p / 3) ** 3
    shift = -a / 3
    r = math.sqrt(max(0.0, -p / 3))
    ang = math.acos(max(-1.0, min(1.0, (-q / 2) / (r ** 3)))) if r > 1e-15 else 0.0
    return sorted(2 * r * math.cos((ang + 2 * math.pi * k) / 3) + shift for k in range(3))


def main():
    P = (0, 1)  # phi
    O = (0, 0)
    I = (1, 0)

    def neg(p):
        return (-p[0], -p[1])

    ico = [
        (O, I, P),
        (O, I, neg(P)),
        (I, P, O),
        (I, neg(P), O),
        (P, O, I),
        (neg(P), O, I),
    ]
    # norm squared of each raw vector
    n2 = dot(ico[0], ico[0])
    assert n2 == (2, 1), n2  # 2 + phi

    weak = (2, -1)   # 2 - phi
    two = (2, 0)
    rows = []
    for comb in combinations(range(6), 3):
        Gm = gram([ico[i] for i in comb])
        cp = charpoly(Gm)
        at_weak = eval_poly(cp, weak)
        at_two = eval_poly(cp, two)
        rows.append((comb, det3(Gm), at_weak, at_two))

    n_weak = sum(1 for _, _, w, _ in rows if w == (0, 0))
    n_two = sum(1 for _, _, _, t in rows if t == (0, 0))
    n_det0 = sum(1 for _, d, _, _ in rows if d == (0, 0))
    print(f"norm^2 = 2+phi = {n2}")
    print(f"triples with charpoly(2-phi)=0: {n_weak}/20")
    print(f"triples with charpoly(2)=0: {n_two}/20")
    print(f"triples with det Gram = 0: {n_det0}/20")
    w012 = [r for r in rows if r[0] == (0, 1, 2)][0]
    print(f"triple (0,1,2) det={w012[1]} char(2-phi)={w012[2]} char(2)={w012[3]}")
    specs = []
    for comb in combinations(range(6), 3):
        cp = charpoly(gram([ico[i] for i in comb]))
        roots = cubic_roots(cp)
        specs.append((roots[0], comb, roots))
    specs.sort()
    print(f"smallest integer lambda_min={specs[0][0]:.10f} at {specs[0][1]} roots={[round(x,6) for x in specs[0][2]]}")
    print(f"largest  integer lambda_min={specs[-1][0]:.10f} at {specs[-1][1]} roots={[round(x,6) for x in specs[-1][2]]}")
    weak_f = to_float((2, -1))
    two_f = 2.0
    n2_f = to_float(n2)
    print(f"2-phi={weak_f:.10f}  2={two_f:.1f}  2+phi={n2_f:.10f}")
    print(f"unit weak={(weak_f/n2_f):.12f}")
    print(f"S_C weak={3*weak_f/n2_f:.12f}")
    print(f"S_C max ={3*two_f/n2_f:.12f}")

    # Unit Gram = integer Gram / (2+phi). Eigenvalues scale by 1/(2+phi).
    # S_C = 3 * sum u u^T has the same eigenvalues as 3/(2+phi) * integer Gram.
    # Weak triple: lambda_min(unit sum) = (2-phi)/(2+phi)
    #            lambda_min(S_C) = 3(2-phi)/(2+phi)
    # If the strong triples have integer eigenvalue 2:
    #            lambda_min(S_C) = 6/(2+phi)
    print("unit weak floor (2-phi)/(2+phi)")
    print("S_C weak = 3(2-phi)/(2+phi) = (15-6*sqrt(5))/5")
    print("S_C objective on this frame = max = 6/(2+phi) = (15-3*sqrt(5))/5")
    print("det G_7 = 0 holds for every real 7-tuple in Sym_3; it does not fix these eigenvalues.")


if __name__ == "__main__":
    main()
