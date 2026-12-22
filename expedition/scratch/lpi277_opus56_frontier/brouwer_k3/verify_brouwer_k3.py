"""Exact verifier for REPORT_BROUWER_K3.md. Integers and Fractions only, no floats, no bare asserts."""
import os
import re
import sys
from fractions import Fraction as Fr
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
PASSED = [0]


def check(cond, msg):
    if not cond:
        print("FAIL: " + msg)
        sys.exit(1)
    PASSED[0] += 1


def done(msg):
    print("ok   " + msg)


# ---------- exact linear algebra ----------
def lap(n, edges):
    a = [[0] * n for _ in range(n)]
    for u, v in edges:
        a[u][u] += 1
        a[v][v] += 1
        a[u][v] -= 1
        a[v][u] -= 1
    return a


def charpoly(a):
    """Monic integer characteristic polynomial, coefficients low to high (Faddeev-LeVerrier)."""
    n = len(a)
    c = [0] * n + [1]
    m = [[0] * n for _ in range(n)]
    for k in range(1, n + 1):
        m = [[sum(a[i][t] * m[t][j] for t in range(n)) + (c[n - k + 1] if i == j else 0)
              for j in range(n)] for i in range(n)]
        tr = sum(a[i][t] * m[t][i] for i in range(n) for t in range(n))
        check(tr % k == 0, "Faddeev-LeVerrier divisibility")
        c[n - k] = -(tr // k)
    return c


def above(p, num, den):
    """Number of roots > num/den (with multiplicity) of a real-rooted integer polynomial (Descartes)."""
    n = len(p) - 1
    b = [p[i] * den ** (n - i) for i in range(n + 1)]
    for i in range(n):
        for j in range(n - 1, i - 1, -1):
            b[j] += b[j + 1] * num
    s = [1 if x > 0 else -1 for x in b if x]
    return sum(1 for x, y in zip(s, s[1:]) if x != y)


def eig_upper(p, i, den, lo, hi):
    """Least integer a in (lo, hi] with mu_i <= a/den."""
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if above(p, mid, den) <= i - 1:
            hi = mid
        else:
            lo = mid
    return hi


def gap_bounds(a, m, k, den):
    """Rational enclosure lower <= gap <= upper with width <= k/den."""
    n = len(a)
    p = charpoly(a)
    s = sum(eig_upper(p, i, den, -(n + 1) * den, (n + 1) * den) for i in range(1, k + 1))
    base = m + k * (k + 1) // 2
    return base - Fr(s, den), base - Fr(s - k, den)


def exceeds_alpha(x):
    """x > 2 - sqrt 2, exactly."""
    return x > 2 or (2 - x) ** 2 < 2


def is_split(n, edges):
    d = [0] * n
    for u, v in edges:
        d[u] += 1
        d[v] += 1
    d.sort(reverse=True)
    h = max(i for i in range(1, n + 1) if d[i - 1] >= i - 1)
    return sum(d[:h]) == h * (h - 1) + sum(d[h:])


def cone(n, edges, r):
    e = list(edges)
    for _ in range(r):
        e += [(i, n) for i in range(n)]
        n += 1
    return n, e


# ---------- 1. polynomial identities (degree-complete integer grids) ----------
def cubic(p, x):
    return x ** 3 - (p + 7) * x * x + (4 * p + 14) * x - (2 * p + 8)


def sec_identities():
    for p in range(-3, 4):
        for x in range(-4, 5):
            check(cubic(p, x) == (x - 1) * (x - 2) * (x - 4) - p * (x * x - 4 * x + 2), "cubic split")
            det = (1 - x) * ((p + 2 - x) * ((2 - x) ** 2 - 2) - 2 * (2 - x)) - p * ((2 - x) ** 2 - 2)
            check(det == x * cubic(p, x), "quotient determinant")

    def mul(u, v):  # Z[sqrt 2]
        return (u[0] * v[0] + 2 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])
    al = (2, -1)
    a2 = mul(al, al)
    a3 = mul(a2, al)
    for p in range(200):
        v = tuple(a3[i] - (p + 7) * a2[i] + (4 * p + 14) * al[i] - ((2 * p + 8) if i == 0 else 0) for i in (0, 1))
        check(v == (-2, 0), "cubic value at 2 - sqrt 2")
    done("cubic identities; value at 2 - sqrt 2 equals -2 for p = 0..199")


# ---------- 2. witness family ----------
def witness(p, k):
    e = [(0, 1), (1, 2), (2, 3), (3, 0)] + [(0, 4 + i) for i in range(p)]
    return cone(4 + p, e, k - 2)


def sec_witness():
    print("     p   k   n   e   gap enclosure (denominator 1048576)")
    den = 1 << 20
    for p in (1, 2, 4, 8):
        ref = None
        for k in (2, 3, 4, 5):
            n, e = witness(p, k)
            check(not is_split(n, e), "witness is non-split")
            a = lap(n, e)
            lo, hi = gap_bounds(a, len(e), k, den)
            check(exceeds_alpha(lo), "witness gap above alpha")
            if k == 2:
                c = [-(2 * p + 8), 4 * p + 14, -(p + 7), 1]
                q = charpoly(a)
                f = [1]
                for r in [0, 2] + [1] * (p - 1):
                    f = [(f[i - 1] if i else 0) - r * (f[i] if i < len(f) else 0) for i in range(len(f) + 1)]
                prod = [0] * (len(f) + 3)
                for i, x in enumerate(f):
                    for j, y in enumerate(c):
                        prod[i + j] += x * y
                check(prod == q, "full characteristic polynomial factorisation")
                g = eig_upper(c, 3, den, 0, den)
                ref = (Fr(g - 1, den), Fr(g, den))
            check(lo <= ref[1] and ref[0] <= hi, "gap equals least cubic root in every k")
            print("    %2d  %2d  %2d  %2d   [%s, %s]" % (p, k, n, len(e), lo * den, hi * den))
    for p in (1, 10, 100, 10 ** 6, 10 ** 12):
        sq2hi = Fr(141421356237309504880168872421, 10 ** 29)  # rational above sqrt 2
        check(sq2hi ** 2 > 2, "sqrt 2 bound")
        x = 2 - sq2hi + Fr(1, 10 ** 28) + 2 * (sq2hi - 1) / p
        check(exceeds_alpha(x) and cubic(p, x) > 0, "explicit rate: root < alpha + 2(sqrt2-1)/p")
    done("witness family K_(k-2) join (C_4 + p pendants), k = 2, 3, 4, 5, and explicit rate")


# ---------- 3. small graphs, independent of the C++ code ----------
def sec_small():
    rows = []
    for n in range(4, 7):
        pairs = list(combinations(range(n), 2))
        seen = {}
        nons = 0
        for mask in range(1 << len(pairs)):
            e = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
            if is_split(n, e):
                continue
            nons += 1
            seen[tuple(charpoly(lap(n, e)))] = len(e)
        mins = {}
        for p, m in seen.items():
            up = {}
            s = 0
            for k in range(1, (n - 1) // 2 + 1):
                up[k] = eig_upper(p, k, 256, -1, 256 * n)
                s += up[k]
                t = 256 * (m + k * (k + 1) // 2) - s
                check(exceeds_alpha(Fr(t, 256)), "small non-split graph above alpha")
                mins[k] = min(mins.get(k, t), t)
        rows.append((n, nons, mins))
        print("     n=%d labelled_nonsplit=%d lower_bounds_over_256=%s" % (n, nons, " ".join("%d:%d" % x for x in sorted(mins.items()))))
    done("independent exhaustive check of all labelled non-split graphs, n = 4, 5, 6")
    return rows


# ---------- 4. cographs ----------
def sec_cographs():
    # state: (n, e, sorted integer spectrum, split)
    lev = {1: {(1, 0, (0,), True)}}
    tot = 0
    for n in range(2, 11):
        cur = set()
        for a in range(1, n // 2 + 1):
            for A in lev[a]:
                for B in lev[n - a]:
                    sp = (A[3] and B[1] == 0) or (B[3] and A[1] == 0)
                    e = A[1] + B[1]
                    s = tuple(sorted(A[2] + B[2], reverse=True))
                    cur.add((n, e, s, sp))
                    comp = tuple(sorted([n - x for x in s[:-1]], reverse=True)) + (0,)
                    cur.add((n, n * (n - 1) // 2 - e, comp, sp))
        lev[n] = cur
        mn = {}
        for (_, e, s, sp) in cur:
            check(sum(s) == 2 * e and s[-1] == 0, "cograph trace")
            t = 0
            for k in range(0, n + 1):
                t += s[k - 1] if k else 0
                g = e + k * (k + 1) // 2 - t
                check(g >= (0 if sp else 1), "cograph gap")
                if not sp:
                    mn[k] = min(mn.get(k, g), g)
        if n >= 4:
            check(all(mn[k] == 1 for k in range(1, n - 1)) and mn[0] == 2 and mn[n - 1] == 2, "cograph sharpness")
        tot += len(cur)
    n, e = 4, [(0, 1), (2, 3)]
    for k in range(1, 6):
        nn, ee = cone(n, e, k - 1)
        lo, hi = gap_bounds(lap(nn, ee), len(ee), k, 64)
        check(lo <= 1 <= hi and not is_split(nn, ee), "2K_2 cone witness")
    done("cographs up to n = 10: %d spectral types, non-split gap >= 1, minimum exactly 1 for 1 <= k <= n-2, n >= 4" % tot)


# ---------- 5. limit functional ----------
def sec_limits():
    # P_3 with centre lowered: char poly (x-1)(x^2-2x-1), so Phi_1 = 2 + 1 - (1 + sqrt 2)
    a = lap(3, [(0, 1), (1, 2)])
    a[1][1] -= 1
    check(charpoly(a) == [1, 1, -3, 1], "P_3 limit polynomial")
    for s in range(3, 60):
        # x0 = s - 1 + r, r = sqrt 2: value (s-2)(r-1) > 0, so lambda_1 < s - 1 + sqrt 2
        lo = Fr(s + 1) - Fr(eig_upper([-1, -s, 1], 1, 4096, 0, 4096 * (s + 1)), 4096)
        check(exceeds_alpha(lo), "star limit")
    # double stars, value of the comparison at x = n - alpha computed exactly in Q(sqrt 2)
    for a_ in range(1, 25):
        for b_ in range(1, 25):
            if a_ == b_ == 1:
                continue
            n = a_ + b_ + 2
            e = [(0, 1)] + [(0, 2 + i) for i in range(a_)] + [(1, 2 + a_ + i) for i in range(b_)]
            # quotient on (x, y, leaves of x, leaves of y)
            q = [[a_ + 1, -1, -a_, 0], [-1, b_ + 1, 0, -b_], [-1, 0, 1, 0], [0, -1, 0, 1]]
            top = eig_upper(charpoly(q), 1, 4096, 0, 4096 * n)
            check(exceeds_alpha(n - Fr(top, 4096)) and len(e) == n - 1, "double star gap_1")
    # explicit constants of the compactness theorem
    for k in range(1, 7):
        C = 4 * k * (k + 1)
        s = 2 + k + C
        D = k + (k + 1) * s
        check(s - k - C + k * (k + 1) // 2 > 1, "degree cut")
        print("     k=%d universal S_k <= e + %d; degree of rank k+1 below %d; edges off hubs <= %d" % (k, C, D, 1 + k * k + 2 * k * D))
    done("limit functional core, stars, double stars, compactness constants")


# ---------- 6. certificate integrity ----------
COUNTS = {2: 2, 3: 4, 4: 11, 5: 34, 6: 156, 7: 1044, 8: 12346, 9: 274668, 10: 12005168}


def sec_cert(rows):
    with open(os.path.join(HERE, "work", "cert_k3_exact.txt"), encoding="ascii") as fh:
        lines = fh.read().split("\n")
    check(lines[-2:] == ["COMPLETE", ""], "certificate complete")
    got = {}
    rx = re.compile(r"(graphs|limits) N=(\d+) all_graphs=(\d+) checked_pairs=(\d+) equality_P3=(\d+) violations=(\d+) lower_bounds_over_256:((?: \d+:\d+)+)\Z")
    for ln in lines[:-2]:
        m = rx.match(ln)
        check(m is not None, "certificate line format")
        n = int(m.group(2))
        check(int(m.group(3)) == COUNTS[n], "isomorphism class count")
        check(int(m.group(6)) == 0, "no violations")
        b = {int(x.split(":")[0]): int(x.split(":")[1]) for x in m.group(7).split()}
        got[(m.group(1), n)] = b
        for k, t in b.items():
            special = m.group(1) == "limits" and k == 1 and n >= 3
            if special:
                check(t == 149 and int(m.group(5)) == 1, "only equality case is P_3")
            else:
                check(exceeds_alpha(Fr(t, 256)), "certified lower bound above alpha")
    check(set(got) == {("graphs", n) for n in range(4, 11)} | {("limits", n) for n in range(2, 11)}, "certificate scope")
    for n, _, mins in rows:
        check(got[("graphs", n)] == mins, "C++ and Python agree")
    done("certificate: non-split graphs n = 4..10 and limit configurations |H| = 2..10, zero violations")
    print("     k=3 certified lower bounds over 256: " + " ".join("n=%d:%d" % (n, got[("graphs", n)][3]) for n in range(7, 11)))
    print("     l=2 certified lower bounds over 256: " + " ".join("H=%d:%d" % (n, got[("limits", n)][2]) for n in range(2, 11)))


def main():
    sec_identities()
    sec_witness()
    rows = sec_small()
    sec_cographs()
    sec_limits()
    sec_cert(rows)
    print("ALL CHECKS PASSED (%d)" % PASSED[0])


if __name__ == "__main__":
    main()
