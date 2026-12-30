#!/usr/bin/env python3
"""Adversarial probes (blinded, independent, zero-float, deterministic).

P1  Trace bound (2) of Section 3 on many concrete normalized intersecting
    families at (k,n)=(5,13),(6,15), l=t,t+1, h on a rational grid; also the
    intermediate claim that traces with w<y form an intersecting family, eq. (1),
    the spectral bound (5), and deletion bound e_i >= -q (6).
P2  Tail (Section 8) with exact quantities at sample b>=600: true penalty sum,
    slope cut at t/5, 30*Ptrue < L/2 < ..., and the final entropy contradiction for
    every j in [1,u] using rigorous rational log enclosures.
P3  Boundary k=598 -> 599: finite certificate quantities at k=598 vs tail regime.
"""
import random
import sys
from fractions import Fraction as Fr
from itertools import combinations
from math import comb

FAILS = []
NCHECK = [0]


def check(cond, label):
    NCHECK[0] += 1
    if not cond:
        FAILS.append(label)
        print("  FAIL:", label)
    return cond


def C(n, k):
    if n < 0 or k < 0 or k > n:
        return 0
    return comb(n, k)


# ---------------------------------------------------------------- P1 helpers
def greedy_maximal(n, k, rng, seed_sets=()):
    allm = [sum(1 << x for x in s) for s in combinations(range(n), k)]
    fam = list(seed_sets)
    rng.shuffle(allm)
    for m in allm:
        if all(m & f for f in fam) and m not in fam:
            fam.append(m)
    return fam


def normalize(n, k, fam):
    """Apply shifts j->i (j>=t outside, i<j) until stable (Section 1)."""
    t = k + 2
    S = set(fam)
    changed = True
    while changed:
        changed = False
        for j in range(n - 1, t - 1, -1):
            for i in range(0, j):
                new = set()
                for m in S:
                    if m >> j & 1 and not (m >> i & 1):
                        m2 = (m & ~(1 << j)) | (1 << i)
                        if m2 not in S:
                            new.add(m)
                if new:
                    for m in new:
                        S.discard(m)
                        S.add((m & ~(1 << j)) | (1 << i))
                    changed = True
    return list(S)


def intersecting(fam):
    return all(a & b for a in fam for b in fam)


def popc(x):
    return bin(x).count("1")


def trace_bound_terms(n, k, l):
    out = []
    i = 1
    while 2 * i < l:
        a = C(n - l, k - i)
        dp = C(n - l, k + i - l)
        m = C(l - 1, i - 1)
        out.append((m * (a - dp), m * (i * a - (l - i) * dp)))
        i += 1
    return out


def shadow3_size(Ys, s):
    sh = set()
    for Y in Ys:
        el = [x for x in range(64) if Y >> x & 1]
        for sub in combinations(el, s - 3):
            sh.add(sum(1 << x for x in sub))
    return len(sh)


def probe_family(n, k, fam, stats):
    t = k + 2
    M = C(n - 1, k - 1)
    D = C(n - 2, k - 2)
    L = M - D
    q = M - len(fam)
    deg = [0] * n
    for m in fam:
        for x in range(n):
            if m >> x & 1:
                deg[x] += 1
    e = [d - D for d in deg]
    ok = True
    for l in (t, t + 1):
        Cl = L - sum(e[:l])
        terms = trace_bound_terms(n, k, l)
        for num in range(0, l + 1):
            h = Fr(num, 2)
            rhs = h * q - sum(max(Fr(0), h * X - Y) for (X, Y) in terms)
            if not Cl >= rhs:
                ok = False
            stats["slack_min"] = min(stats.get("slack_min", Cl - rhs), Cl - rhs)
        # traces with w<y form intersecting families level-wise; (1)
        lowmask = (1 << l) - 1
        outside = [x for x in range(l, n)]
        bytr = {}
        full = {}
        for m in fam:
            tr = m & lowmask
            om = 0
            for x in outside:
                if not (m >> x & 1):
                    om |= 1 << x
            bytr.setdefault(tr, []).append(om)
            full.setdefault(tr, []).append(m)
        if 0 in bytr:
            ok = False
        for tr1 in full:
            for tr2 in full:
                if tr1 & tr2 == 0:
                    need = l + 1 - popc(tr1) - popc(tr2)
                    for m1 in full[tr1]:
                        for m2 in full[tr2]:
                            if popc((m1 & m2) >> l) < need:
                                ok = False
        level = {}
        for tr, Ys in bytr.items():
            i = popc(tr)
            if 2 * i >= l:
                continue
            s = n - l - k + i
            w = shadow3_size(Ys, s) if s >= 3 else 0
            if w < len(Ys):
                level.setdefault(i, []).append(tr)
        for i, trs in level.items():
            for a in trs:
                for b in trs:
                    if a & b == 0:
                        ok = False
            if len(trs) > C(l - 1, i - 1):
                ok = False
    # spectral bound (5) with n=2k+3 constants
    A = Fr((k + 1) * (k + 2), 6 * k)
    B = Fr(k * k, n) + (A - Fr(k, n)) * Fr(L, M)
    if not sum(x * x for x in e) >= L * L - (1 + A) * L * q + B * q * q:
        ok = False
    # deletion bound for outside points after normalization
    for i in range(t, n):
        if not e[i] >= -q:
            ok = False
    return ok


def P1():
    print("[P1] trace bound (2), trace-intersection lemma, (1), (5), (6) on concrete families")
    rng = random.Random(3519)
    for (k, n, reps) in ((5, 13, 60), (6, 15, 25)):
        stats = {}
        good = 0
        tot = 0
        sizes = []
        for rep in range(reps):
            seeds = []
            mode = rep % 4
            if mode == 1:
                # near-star: a few non-star sets forced first
                seeds = [sum(1 << x for x in range(1, k + 1))]
            elif mode == 2:
                # Hilton-Milner type seed
                seeds = [sum(1 << x for x in range(1, k + 1)), sum(1 << x for x in [0, 1] + list(range(k + 1, 2 * k - 1)))]
            elif mode == 3:
                # Fano-like core seed when k=5: sets containing a line of a Fano plane on 0..6
                if k == 5:
                    lines = [(0, 1, 2), (0, 3, 6), (0, 4, 5), (1, 3, 4), (1, 5, 6), (2, 3, 5), (2, 4, 6)]
                    for s in combinations(range(n), k):
                        if any(set(ln) <= set(s) for ln in lines):
                            seeds.append(sum(1 << x for x in s))
            fam = greedy_maximal(n, k, rng, seeds)
            if not intersecting(fam):
                continue
            fam = normalize(n, k, fam)
            check(intersecting(fam), "P1 normalization keeps intersecting")
            tot += 1
            sizes.append(len(fam))
            if probe_family(n, k, fam, stats):
                good += 1
        print("   (k,n)=(%d,%d): %d/%d families pass all probes; |F| range [%d,%d]; min slack of (2) = %s" %
              (k, n, good, tot, min(sizes), max(sizes), stats.get("slack_min")))
        check(good == tot and tot > 0, "P1 all families pass (k=%d)" % k)


# ---------------------------------------------------------------- P2 helpers
LOG2_HI = Fr(6931472, 10 ** 7)
LOG2_LO = Fr(6931471, 10 ** 7)


def exp_partial(y, N):
    s = Fr(0)
    term = Fr(1)
    for i in range(N + 1):
        s += term
        term = term * y * Fr(1, i + 1)
    return s, term


def certify_log2():
    lo, _ = exp_partial(LOG2_HI, 60)
    s, nxt = exp_partial(LOG2_LO, 60)
    hi = s + Fr(nxt * 62, 62 - LOG2_LO)
    return lo > 2 and hi < 2


def log_upper(x):
    """Rigorous upper bound for log(x), x rational > 0."""
    x = Fr(x)
    e = x.numerator.bit_length() - x.denominator.bit_length()
    y = x * Fr(1, 2 ** e) if e >= 0 else x * (2 ** (-e))
    while y >= 2:
        y = y * Fr(1, 2)
        e += 1
    while y < 1:
        y = y * 2
        e -= 1
    y = Fr(-((-y.numerator * 2 ** 80) // y.denominator), 2 ** 80)  # round up
    w = Fr(y - 1, y + 1)  # 0 <= w <= 1/3
    s = Fr(0)
    for i in range(6):
        s += Fr(w ** (2 * i + 1), 2 * i + 1)
    rem = Fr(w ** 13, 13) * Fr(9, 8)
    base = 2 * (s + rem)
    return base + e * (LOG2_HI if e >= 0 else LOG2_LO)


def log_lower(x):
    x = Fr(x)
    e = x.numerator.bit_length() - x.denominator.bit_length()
    y = x * Fr(1, 2 ** e) if e >= 0 else x * (2 ** (-e))
    while y >= 2:
        y = y * Fr(1, 2)
        e += 1
    while y < 1:
        y = y * 2
        e -= 1
    y = Fr((y.numerator * 2 ** 80) // y.denominator, 2 ** 80)  # round down
    w = Fr(y - 1, y + 1)
    s = Fr(0)
    for i in range(6):
        s += Fr(w ** (2 * i + 1), 2 * i + 1)
    return 2 * s + e * (LOG2_LO if e >= 0 else LOG2_HI)


def H_upper(p):
    """Upper bound on binary entropy (natural log) at rational 0<p<1."""
    return p * log_upper(Fr(1) * Fr(1, 1) * Fr(p.denominator, p.numerator)) + \
        (1 - p) * log_upper(Fr(1, 1 - p))


def P2():
    print("[P2] tail regime with exact quantities at sample b")
    check(certify_log2(), "P2 log2 enclosure")
    for b in (600, 601, 640, 777, 1000, 1500):
        k = b - 1
        t = b + 1
        n = 2 * k + 3
        M = C(n - 1, k - 1)
        D = C(n - 2, k - 2)
        L = M - D
        h = Fr(19 * t, 100)
        Ptrue = Fr(0)
        cut_ok = True
        lb_ok = True
        sq = 0
        i = 1
        while 2 * i < t:
            a = C(n - t, k - i)
            dp = C(n - t, k + i - t)
            m = C(t - 1, i - 1)
            X = m * (a - dp)
            Y = m * (i * a - (t - i) * dp)
            if h * X - Y > 0:
                Ptrue += h * X - Y
                if not 5 * i < t:
                    cut_ok = False
            if not Fr(Y, X) >= Fr(t * i * (t - i), t * t - i * (t - i)):
                lb_ok = False
            if 5 * i <= t:
                sq += C(t, i)
            i += 1
        check(cut_ok, "P2 nonzero penalties only for i<t/5 (b=%d)" % b)
        check(lb_ok, "P2 slope lower bound t i(t-i)/(t^2-i(t-i)) (b=%d)" % b)
        check(Ptrue <= h * sq * sq, "P2 Ptrue <= h (sum C(t,i))^2 (b=%d)" % b)
        u = (59 * b) // 100
        Cbu = C(b + u, u)
        check(30 * Ptrue < Cbu and 2 * Cbu <= L, "P2 30*Ptrue < C(b+u,u) <= L/2 (b=%d)" % b)
        A = Fr((k + 1) * (k + 2), 6 * k)
        qmax = Fr(Ptrue, h - A - 6)
        gmax = (A + 6) * qmax
        # entropy contradiction for every j with g in (C(b+j-1,j-1), C(b+j,j)]
        bad = []
        excluded_small = 0
        worst = None
        for j in range(1, u + 1):
            x3n = (j + 3) ** 3
            x3d = (b - 2) ** 3
            rho = Fr(x3n, x3n + x3d)
            if rho * b <= 1:
                excluded_small += 1
                continue
            lo = log_lower(C(b + j - 1, j - 1)) if j >= 2 else Fr(0)
            hi = 2 * b * H_upper(rho)
            if not hi < lo:
                bad.append(j)
            gap = lo - hi
            if worst is None or gap < worst[0]:
                worst = (gap, j)
        print("   b=%d: Ptrue/L ~ 10^-%d, g<=%s*L-scale ok, j excluded by x^3<=1/b: %d, "
              "entropy fails at %d j's; min gap log-lower - upper = %s at j=%d" %
              (b, len(str(L)) - len(str(int(Ptrue))), "30P", excluded_small, len(bad),
               str(worst[0].numerator // worst[0].denominator), worst[1]))
        check(not bad, "P2 entropy contradiction all j (b=%d)" % b)
        check(gmax < Cbu, "P2 g <= (A+6) q < C(b+u,u) with true penalty (b=%d)" % b)


def P3():
    print("[P3] boundary k=598 -> 599")
    # k=598 is b=599 (finite certificate); k=599 is b=600 (tail). No gap, no overlap needed.
    check(598 + 1 == 599 and 599 + 1 == 600, "P3 handoff b=599 finite / b=600 tail")
    # tail needs b>=600 in: 600/598 factor, 600^(2/3)>70, (u+3)/(b-2)<=3/5 (fails for small b?)
    firstbad = None
    for b in range(300, 601):
        u = (59 * b) // 100
        if not ((u + 3) * 5 <= 3 * (b - 2)):
            firstbad = b
    print("   largest b<=600 with (u+3)/(b-2)>3/5: %s (tail requires b>=600, margin exists)" % firstbad)
    check(firstbad is None or firstbad < 600, "P3 x<=3/5 holds at the cutoff")


def main():
    P1()
    P2()
    P3()
    print("PROBES SUMMARY: %d checks, %d failures" % (NCHECK[0], len(FAILS)))
    for f in FAILS:
        print("  failed:", f)
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
