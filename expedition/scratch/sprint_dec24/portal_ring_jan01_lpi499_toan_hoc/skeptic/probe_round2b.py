#!/usr/bin/env python3
"""Round-2b: peer claims from board seq 9-11. Pure stdlib."""

from __future__ import annotations

import math
from fractions import Fraction
from itertools import combinations


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def det_frac(rows: list[list[Fraction]]) -> Fraction:
    A = [list(r) for r in rows]
    n = len(A)
    sign = 1
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            sign = -sign
        pivv = A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] / pivv
            if f == 0:
                continue
            for c in range(i, n):
                A[r][c] -= f * A[i][c]
    det = Fraction(sign)
    for i in range(n):
        det *= A[i][i]
    return det


def gram_det() -> Fraction:
    G = [[Fraction(0) for _ in range(7)] for _ in range(7)]
    for i in range(6):
        for j in range(6):
            if i == j:
                G[i][j] = Fraction(1)
            elif (i < 3) == (j < 3):
                G[i][j] = Fraction(1, 3)
            else:
                G[i][j] = Fraction(1, 9)
        G[i][6] = G[6][i] = Fraction(1, 3)
    G[6][6] = Fraction(1)
    return det_frac(G)


def somos4(N: int) -> list[int]:
    s = [1, 1, 1, 1]
    for n in range(4, N + 1):
        num = s[n - 1] * s[n - 3] + s[n - 2] * s[n - 2]
        den = s[n - 4]
        if num % den != 0:
            raise SystemExit(f"Somos broke at {n}")
        s.append(num // den)
    return s


def count_short(p: int, rhs_at) -> tuple[int, list[tuple[int, int]]]:
    affine = 0
    sing = []
    for x in range(p):
        rhs = rhs_at(x) % p
        ys = [y for y in range(p) if (y * y - rhs) % p == 0]
        affine += len(ys)
        # singular if rhs=0 and derivative condition is supplied by caller via empty
    return affine, sing


def e37_points(p: int) -> dict:
    """y^2 + y = x^3 - x. Complete the square: Y^2 = 4x^3 - 4x + 1, Y=2y+1."""
    sing = []
    for x in range(p):
        for y in range(p):
            if (y * y + y - x * x * x + x) % p == 0:
                if (-3 * x * x + 1) % p == 0 and (2 * y + 1) % p == 0:
                    sing.append((x, y))
    order = 1  # infinity
    for x in range(p):
        rhs = (4 * x * x * x - 4 * x + 1) % p
        order += 1 + legendre(rhs, p)
    return {"proj_all_formula": order, "sing": sing, "ns": order - len(sing)}


def e53_points(p: int) -> dict:
    sing = []
    affine = 0
    for x in range(p):
        for y in range(p):
            if (y * y + x * y + y - x ** 3 + x * x) % p == 0:
                affine += 1
                if (y + 2 * x - 3 * x * x) % p == 0 and (2 * y + x + 1) % p == 0:
                    sing.append((x, y))
    return {"affine": affine, "sing": sing, "proj": affine + 1, "ns": affine - len(sing) + 1}


def primes_upto(n: int) -> list[int]:
    out = []
    for x in range(2, n + 1):
        if all(x % p for p in out):
            out.append(x)
    return out


def hitchin(p: int) -> dict:
    buckets = {k: [] for k in ("smooth", "split", "nonsplit", "cusp")}
    mismatch = 0
    for A in range(p):
        for B in range(p):
            disc = (4 * A * A * A + 27 * B * B) % p
            order_raw = 1
            for x in range(p):
                rhs = (x * x * x + A * x + B) % p
                order_raw += 1 + legendre(rhs, p)
            if disc != 0:
                buckets["smooth"].append(order_raw)
                continue
            if A == 0 and B == 0:
                buckets["cusp"].append(order_raw - 1)
                continue
            r = None
            for x in range(p):
                if (3 * x * x + A) % p == 0 and (x * x * x + A * x + B) % p == 0:
                    r = x
                    break
            sroot = (-2 * r) % p
            c = (r - sroot) % p  # 3r; split iff square
            kind = "split" if legendre(c, p) == 1 else ("cusp" if legendre(c, p) == 0 else "nonsplit")
            ns = order_raw - 1  # drop the node
            buckets[kind].append(ns)
            expect = p - 1 if kind == "split" else (p if kind == "cusp" else p + 1)
            if ns != expect:
                mismatch += 1
    summary = {}
    for k, orders in buckets.items():
        summary[k] = {
            "count": len(orders),
            "orders": sorted(set(orders)),
            "n_pm1": sum(1 for g in orders if g == p - 1),
        }
    summary["mismatch"] = mismatch
    summary["total"] = sum(v["count"] for v in summary.values() if isinstance(v, dict))
    return summary


PHI = (1 + math.sqrt(5)) / 2


def icosa_floor() -> None:
    raw = [
        (0.0, 1.0, PHI),
        (0.0, 1.0, -PHI),
        (1.0, PHI, 0.0),
        (1.0, -PHI, 0.0),
        (PHI, 0.0, 1.0),
        (PHI, 0.0, -1.0),
    ]

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))

    # exact via Fraction in Z[phi]: phi^2 = phi+1, represent a+b*phi
    P = (0, 1)
    O = (0, 0)
    I = (1, 0)

    def padd(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def pmul(a, b):
        # (a0+a1 phi)(b0+b1 phi) = a0 b0 + (a0 b1+a1 b0) phi + a1 b1 (phi+1)
        return (a[0] * b[0] + a[1] * b[1], a[0] * b[1] + a[1] * b[0] + a[1] * b[1])

    vecs = [
        (O, I, P),
        (O, I, (-P[0], -P[1])),
        (I, P, O),
        (I, (-P[0], -P[1]), O),
        (P, O, I),
        ((-P[0], -P[1]), O, I),
    ]

    def vdot(u, v):
        acc = (0, 0)
        for a, b in zip(u, v):
            acc = padd(acc, pmul(a, b))
        return acc

    def det3(M):
        a, b, c = M
        # brute
        t = (0, 0)
        # det = a0(b1 c2 - b2 c1) - a1(b0 c2 - b2 c0) + a2(b0 c1 - b1 c0)
        def sub(x, y):
            return (x[0] - y[0], x[1] - y[1])

        t = padd(t, pmul(a[0], sub(pmul(b[1], c[2]), pmul(b[2], c[1]))))
        t = sub(t, pmul(a[1], sub(pmul(b[0], c[2]), pmul(b[2], c[0]))))
        t = padd(t, pmul(a[2], sub(pmul(b[0], c[1]), pmul(b[1], c[0]))))
        return t

    zeros = 0
    mins = []
    target = None
    for comb in combinations(range(6), 3):
        vs = [vecs[i] for i in comb]
        G = [[vdot(vs[i], vs[j]) for j in range(3)] for i in range(3)]
        d = det3(G)
        if d == (0, 0):
            zeros += 1
        # numerical eigenvalues of the unit Gram: divide by norm^2 = 2+phi
        Gu = [[dot(raw[i], raw[j]) / math.sqrt(dot(raw[i], raw[i]) * dot(raw[j], raw[j])) for j in comb] for i in comb]
        # Jacobi-free: characteristic polynomial via numpy-less closed form
        # For 3x3 symmetric use the same cubic formula lightly: eigenvalues from trace invariants
        # Compute via the unnormalized exact candidate only for (0,1,2)
        if comb == (0, 1, 2):
            target = G
    # eigenvalue check: (G - (2-phi) I) on (0,1,2)
    # 2-phi = 2 + (-1)*phi = (2, -1)
    print("triple (0,1,2) Gram", target)
    print("zero dets", zeros, "of", 20)
    floor = (2 - PHI) / (2 + PHI)
    print(f"unit floor (2-phi)/(2+phi)={floor:.12f}")
    # confirm 2-phi is an eigenvalue by matrix-vector on integer model
    # G - (2-phi)I applied to (1,1,-1) should vanish in Z[phi]
    G = target
    lam = (2, -1)  # 2 - phi
    vec = ((1, 0), (1, 0), (-1, 0))

    def apply():
        out = []
        for i in range(3):
            acc = (0, 0)
            for j in range(3):
                entry = G[i][j]
                if i == j:
                    entry = (entry[0] - lam[0], entry[1] - lam[1])
                acc = padd(acc, pmul(entry, vec[j]))
            out.append(acc)
        return out

    print("kernel residual", apply())


def sign_glide_det() -> None:
    def seq(beta, gamma, N=12):
        s = [1, 1, 1, 1]
        for n in range(4, N + 1):
            c = beta + gamma * (1 if n % 2 == 0 else -1)
            num = s[n - 1] * s[n - 3] + c * s[n - 2] * s[n - 2]
            den = s[n - 4]
            if den == 0 or num % den != 0:
                return None
            s.append(num // den)
        return s

    def det4(M):
        # integer det via fractions
        return det_frac([[Fraction(x) for x in row] for row in M])

    line = 0
    off = 0
    bad = 0
    for beta in range(-6, 7):
        for gamma in range(-6, 7):
            if beta == 0 and gamma == 0:
                continue
            s = seq(beta, gamma)
            if s is None:
                continue
            H = [[s[i + j] for j in range(4)] for i in range(4)]
            d = det4(H)
            if beta + gamma == 0:
                line += 1
                if d != 0:
                    bad += 1
                    print("nonzero on c+=0", beta, gamma, d)
            else:
                off += 1
    print(f"c+=0 points with a length-12 integral sequence: {line}, detH4 failures {bad}, off-line {off}")


def main() -> None:
    d = gram_det()
    print(f"det G7 = {d} float={float(d):.12f} equals 256/729? {d == Fraction(256, 729)}")

    print("=== icosa ===")
    icosa_floor()

    print("=== sign glide ===")
    sign_glide_det()

    print("=== somos ===")
    N = 160
    s = somos4(N)
    claimed = {
        3: 7,
        7: 9,
        11: 17,
        41: 51,
        47: 57,
        53: 53,
        71: 63,
        73: 75,
    }
    div37 = div53 = two_hits = 0
    for p in primes_upto(73):
        hits = [n for n in range(N + 1) if s[n] % p == 0]
        e37 = e37_points(p)
        e53 = e53_points(p)
        if len(hits) < 2:
            print(
                f"p={p:3d} hits={len(hits):2d} first={hits[:4]} "
                f"#E37ns={e37['ns']} sing37={e37['sing']} #E53ns={e53['ns']} sing53={e53['sing']}"
            )
            continue
        gaps = [hits[i + 1] - hits[i] for i in range(len(hits) - 1)]
        pure = len(set(gaps)) == 1
        gap = gaps[0]
        two_hits += 1
        ok37 = e37["ns"] % gap == 0 if gap else False
        ok53 = e53["ns"] % gap == 0 if gap else False
        div37 += int(ok37 and pure)
        div53 += int(ok53 and pure)
        flag = ""
        if p in claimed:
            flag = f" claimed_gap={claimed[p]} match={gap == claimed[p] and gap == e37['ns']}"
        print(
            f"p={p:3d} rho={hits[0]:3d} gap={gap:3d} pure={pure} hits={len(hits):2d} "
            f"#E37ns={e37['ns']:3d} div37={ok37} #E53ns={e53['ns']:3d} div53={ok53} "
            f"sing37={e37['sing']} sing53={e53['sing']}{flag}"
        )
    print(f"two-hit primes {two_hits} pure-gap|E37 {div37} pure-gap|E53 {div53}")

    print("=== hitchin ===")
    for p in (11, 53):
        h = hitchin(p)
        print(p, "mismatch", h["mismatch"], "total", h["total"])
        for k in ("smooth", "split", "nonsplit", "cusp"):
            print(f"  {k}: {h[k]}")


if __name__ == "__main__":
    main()
