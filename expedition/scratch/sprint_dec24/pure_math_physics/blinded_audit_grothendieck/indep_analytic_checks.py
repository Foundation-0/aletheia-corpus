"""Supplement to Axis 1: attacks on individual lemmas of REPORT.md sections 3-6.

Part 1 is exact (Fractions).  Part 2 uses floats and only searches for
counterexamples; it certifies nothing.  Run with part names 1 4 7 8, or none for all.
"""
import importlib.util
import itertools
import math
import multiprocessing
import random
import sys
from fractions import Fraction as Q

HERE = __file__.rsplit("/", 1)[0] if "/" in __file__ else "."
spec = importlib.util.spec_from_file_location("V", HERE + "/indep_groth_verifier.py")
V = importlib.util.module_from_spec(spec)
spec.loader.exec_module(V)
req = V.req


def norm2(f):
    return sum(V.sphere_mean(V.smul(f, f), 4).values(), Q(0))


def equation_one(seed):
    """Exact test of (1) for d=5: G = right side + dropped squares, for random
    odd polynomial p, v (no |p|+|v|<=1 needed: (1) is an algebraic identity)."""
    rng = random.Random(seed)
    d, n, e = 5, 4, Q(1, 4)
    dual = V.load(5)["dual"]
    u = V.Setup(5, dual)
    mu = Q(3, 8)

    def randpoly():
        f = {}
        for deg in (1, 3, 5):
            for _ in range(12):
                ex = [0] * 5
                for _ in range(deg):
                    ex[rng.randrange(5)] += 1
                f[tuple(ex)] = f.get(tuple(ex), 0) + Q(rng.randint(-9, 9), 7)
        return {k: x for k, x in f.items() if x}
    mean = lambda f: sum(V.sphere_mean(f, 5).values(), Q(0))
    coord = [{tuple(int(i == j) for i in range(5)): Q(1)} for j in range(5)]
    p, v = randpoly(), randpoly()
    for j in range(4):                            # align m1(p) with the last axis
        p = V.ssum((1, p), (-5 * mean(V.smul(p, coord[j])), coord[j]))

    def m1(f):
        return [mean(V.smul(f, x)) for x in coord]

    def m3(f):
        return {t: mean(V.smul(f, V.smul(coord[t[0]], V.smul(coord[t[1]], coord[t[2]]))))
                for t in itertools.combinations_with_replacement(range(5), 3)}
    mult = lambda t: {1: 1, 2: 3, 3: 6}[len(set(t))]
    sq1 = lambda f: sum(x * x for x in m1(f))
    sq3 = lambda f: sum(mult(t) * x * x for t, x in m3(f).items())
    req(all(x == 0 for x in m1(p)[:4]), "lemma", "alignment")
    C = sq1(p) - u.c * sq3(p) - (1 - u.xi) * sq1(v) + u.c * sq3(v)
    Lc = mu ** 2 * (1 - u.c * Q(3 * d + 1, (d + 1) ** 2))
    G = u.S * (Lc - C) / mu ** 2
    X = 1 - m1(p)[4] / mu
    mp = m3(p)
    eZ = Q(2, n + 2) - mp[4, 4, 4] / mu
    Z = n * eZ
    T = [[(Q(1, n + 2) * mu if i == j else 0) - mp[min(i, j), max(i, j), 4] for j in range(4)]
         for i in range(4)]
    tr = sum(T[i][i] for i in range(4))
    req(tr == mu * (X - eZ), "lemma", "trace of T")
    rho2 = n * n * sum((T[i][j] - (tr / n if i == j else 0)) ** 2 for i in range(4) for j in range(4)) / mu ** 2
    D3 = u.S * u.c
    dropped = D3 * sum(mult(t) * x * x for t, x in mp.items()
                       if sum(1 for a in t if a == 4) in (0, 2)) / mu ** 2

    def beta_int(k, a):                           # int_0^1 u^k (1-u^2)^a du
        return sum(Q((-1) ** i * V.binom(a, i), k + 2 * i + 1) for i in range(a + 1))

    def W(j):
        """W_j as a homogeneous quintic/quartic in w, sqrt(n)=2 included."""
        front, uj, rj = {0: (2, 0, 5), 1: (4, 1, 4), 2: (8, 2, 3), 3: (16, 3, 2)}[j]
        out = {}
        top = 5 if j % 2 == 0 else 4
        for ex, x in v.items():
            k = sum(ex[:4])
            if k % 2 == j % 2:                    # O is odd in w, F is even
                continue
            f = {ex[:4]: x * front * beta_int(ex[4] + uj, (rj + k) // 2)}
            for _ in range((top - k) // 2):
                f = V.smul(f, {(2, 0, 0, 0): 1, (0, 2, 0, 0): 1, (0, 0, 2, 0): 1, (0, 0, 0, 2): 1})
            out = V.ssum((1, out), (1, f))
        return out, top
    pi = {}
    for j in range(4):
        f, top = W(j)
        for l in range(top % 2, 4, 2):
            pi[l, j] = V.harmonic_part(f, top, l, 4) if f else {}

    def inner(f, g, lf, lg):
        return sum(V.sphere_mean(V.smul(f, g), 4).values(), Q(0)) if f and g else Q(0)
    quad = lambda M, f, h: (M[0][0] * norm2(f) + 2 * M[0][1] * inner(f, h, 0, 0) + M[1][1] * norm2(h))
    cal = (norm2(pi[3, 0]) + quad(u.K, pi[1, 0], pi[1, 2]) + (1 + 4 * e) * norm2(pi[2, 1])
           + quad(u.J, pi[0, 1], pi[0, 3]))
    rhs = ((2 - 2 * u.s) * X + (4 * e + u.s) * X ** 2 + (u.A - u.B0 * X) * Z + u.C * Z ** 2
           + u.B0 * rho2 / 2 - cal + dropped)
    req(G == rhs, "lemma", "equation (1), seed %d" % seed)
    return (cal != 0) and (dropped != 0) and (rho2 != 0)


# --------------------------------------------------------------- float attacks
def mesh(n, M=300):
    """Midpoints in angle: (weight of g dt, t)."""
    out = []
    for i in range(M):
        th = (i + 0.5) * math.pi / 2 / M
        r, u = math.cos(th), math.sin(th)
        out.append((math.sqrt(n) * r ** (n + 2) * math.pi / 2 / M, math.sqrt(n) * u / r))
    return out


def attack_four(args):
    """Convex ascent on W0^2+(1+4e)W1^2-2Y+eps Y^2 over meridian pairs."""
    d, seed = args
    rng = random.Random(seed)
    n = d - 1
    eps, q = float(V.TABLE[d][3]), 1 + 4.0 / n
    pts = mesh(n)
    worst = -9.0
    for _ in range(40):
        a, b, y = rng.uniform(-2, 2), rng.uniform(-2, 2), rng.uniform(0, 0.8)
        for _ in range(25):
            W0 = W1 = Y = 0.0
            for g, t in pts:
                # maximise 2a t^0 O + 2 q b t F - (2-2 eps y) t max(|O|,|F|)
                o, f, c = 2 * a, 2 * q * b * t, (2 - 2 * eps * y) * t
                cand = [(0.0, 0, 0), (abs(o) - c, math.copysign(1, o), 0), (abs(f) - c, 0, math.copysign(1, f)),
                        ((abs(o) + abs(f) - c) / 2, math.copysign(.5, o), math.copysign(.5, f))]
                _, O, F = max(cand)
                W0 += g * O
                W1 += g * t * F
                Y += g * t * max(abs(O), abs(F))
            val = W0 * W0 + q * W1 * W1 - 2 * Y + eps * Y * Y
            if Y > 1e-3:
                worst = max(worst, val / Y)
            if (a, b, y) == (W0, W1, Y):
                break
            a, b, y = W0, W1, Y
    return d, worst


def attack_eight(args):
    """Convex ascent on the left side of (8) from a grid of starting tangents."""
    d, idx = args
    n = d - 1
    row = V.load(d)["dual"]["rows"][idx]
    P, H, k, th, hs = row[0] / 1000, 1 / n + row[1] / 1000, row[2] / 1000, row[3] / 1000, row[4] / 1000
    pts = mesh(n)
    best = -9.0
    for i in range(0, 13):
        for j in range(-12, 13):
            y, z, last = i / 12, j / 6, None
            for _ in range(30):
                W0 = W2 = rest = 0.0
                for g, t in pts:
                    L = 2 * math.sqrt(n) * (y + z * (t * t - th))
                    C, D = t * (P + H * t * t), t * (1 + t * t / n)
                    half = abs(L) / 2 + D / 4 - C / 2
                    full = abs(L) - C
                    if max(half, full) <= 0:
                        continue
                    O, F = (1.0, 0.0) if full >= half else (.5, .5)
                    O = math.copysign(O, L)
                    W0 += g * O
                    W2 += g * t * t * O
                    rest += g * (D * F * F - C * max(abs(O), F))
                val = W0 * W0 + k * (W2 - th * W0) ** 2 + rest
                best = max(best, val)
                y, z = W0 / math.sqrt(n), k * (W2 - th * W0) / math.sqrt(n)
                if last is not None and abs(val - last) < 1e-12:
                    break
                last = val
    return d, idx, best, hs


def attack_seven(job):
    """Inequality (7), order 4: interval-type and random meridians, all strips, h on a fine grid."""
    rng = random.Random(job)
    u = V.Setup(4, V.load(4)["dual"])
    lam = V.schur_needed(Q(0), u.K)
    tau = V.schur_needed(1 + 4 * u.e, u.J)
    C1 = u.residual(lam, tau)
    strips = []
    for up, P, b, c in V.load(4)["dual"]["strips"]:
        H = u.A + u.e * Q(P, 1000) - (u.B0 + lam) * Q(up, 1000) + Q(11, 1000) * C1
        strips.append((P / 1000, float(H), b / 1e4, c / 1e4))
    A, q = 7 / 9, 7 / 3
    pts = mesh(3, 200)
    worst = 9.0
    for trial in range(400):
        c1, c2, c3 = sorted(rng.random() ** 2 * 3 for _ in range(3))
        s1, s2, s3 = (rng.choice((-1, 0, 1)) for _ in range(3))
        top = rng.choice((1, 1, rng.random()))
        mode = trial % 3
        if mode == 0:                             # one or two opposite initial intervals
            s1, s2, s3 = 1, -1, 0
            if trial % 2:
                c1 = 0.0
        W0 = W1 = Y = 0.0
        for g, t in pts:
            vp = top * ((1 if t < c2 else s3 if t < c3 else 0) if mode == 0 else (s1 if t < c1 else s2 if t < c2 else s3 if t < c3 else 0))
            vm = top * ((-1 if t < c1 else 0) if mode == 0 else rng.choice((-1, -vp, 0)))
            O, F = (vp - vm) / 2, (vp + vm) / 2
            W0 += g * O
            W1 += g * t * F
            Y += g * t * (abs(vp) + abs(vm)) / 2
        if Y < 1e-3:
            continue
        for P, H, b, c in strips:
            for i in range(0, 121):
                h = i / 40
                gap = (P * Y + H * Y * Y / (1 - A * Y) + 2 / P * h * h - b * h ** 4 + c * h ** 6
                       - 2 * h * abs(W0) - q * W1 * W1)
                worst = min(worst, gap / Y)
    return worst


def main():
    parts = sys.argv[1:] or ["1", "4", "7", "8"]
    with multiprocessing.get_context("fork").Pool(6) as pool:
        if "1" in parts:
            res = pool.map(equation_one, range(24), 1)
            req(sum(res) >= 20, "lemma", "degenerate trials")
            print("(1) exact for d=5 on 24 random odd quintic pairs (p,v), including dropped squares; "
                  "all of W, rho, dropped terms nonzero in %d" % sum(res))
        if "4" in parts:
            got = pool.map(attack_four, [(d, 10 * d + s) for d in V.ORDERS for s in range(3)], 1)
            for d in V.ORDERS:
                w = max(x for e, x in got if e == d)
                print("(4) d=%d: largest (lhs-rhs)/Y found %.6f" % (d, w))
                req(w <= 1e-4, "lemma", "(4) violated")
        if "7" in parts:
            w = min(pool.map(attack_seven, range(12), 1))
            print("(7) order 4: smallest slack/Y found over Y>=0.001: %.3e" % w)
            req(w >= -1e-4, "lemma", "(7) violated")
        if "8" in parts:
            for d, i, best, hs in pool.map(attack_eight, [(d, i) for d in V.ORDERS for i in (0, 1)], 1):
                print("(8) d=%d row %d: largest lhs found %.6f <= h*=%.3f" % (d, i, best, hs))
                req(best <= hs, "lemma", "(8) violated")
    print("ANALYTIC SUPPLEMENT PASSED (%s)" % ",".join(parts))


if __name__ == "__main__":
    main()
