#!/usr/bin/env python3
"""Exact (int / Fraction only) verifier for the audit and sharpening of arXiv:2612.39689v1.
No floats, no bare asserts; any failed check exits with status 1."""
import sys
from fractions import Fraction as F
from itertools import product

COUNT = 0


def check(cond, label):
    global COUNT
    COUNT += 1
    if not cond:
        sys.stdout.write("FAIL: " + label + "\n")
        sys.exit(1)


def say(s):
    sys.stdout.write(s + "\n")


def alpha_of(g):
    return 1 / (1 - g)


def cap(beta):
    return 1 + 1 / beta


# ------------------------------------------------------------------ 1. paper
def paper_params(d, beta):
    b = 1 - F(3, 3 * d - 7)
    eta = F(1, (3 * d - 7) ** 3)
    al = min(F(d - 1, 3), cap(beta))
    return b, eta, al


def paper_ok(d, b, eta, al):
    """Every exponent inequality of Lemma 3 / (12), with the paper's margin eta."""
    g = 1 - 1 / al
    dl = b + eta
    return all([
        0 < b, eta > 0, dl < 1, al >= 2,
        g < b * dl,                                         # w(X)=o(W)
        b * dl < b,                                         # W=o(R)
        2 * g < b * dl + g * dl,                            # w(X)^2=o(W w(D))
        dl * (g - b) <= b * dl - b,                         # w(D)/D^b <= D^b/R
        1 - (d - 1) * b * (1 - dl) <= -eta,                 # stage-hit term of (12)
        dl + (g - b) + (d - 2) * (g - b * dl) <= -eta,      # connection term of (12)
        2 * eta <= 1 - b,                                   # Fact 2 geometric sum
    ])


def section_paper():
    betas = [F(1), F(9, 10), F(3, 4), F(2, 3), F(1, 2), F(1, 3), F(1, 5), F(1, 10), F(1, 50)]
    n = 0
    for d in range(7, 121):
        q = 3 * d - 7
        for be in betas:
            b, eta, al = paper_params(d, be)
            check(paper_ok(d, b, eta, al), "paper exponents d=%d beta=%s" % (d, be))
            n += 1
        b = 1 - F(3, q)
        eta = F(1, q ** 3)
        # printed identities
        check((2 - b) * F(d - 4, d - 1) - b * b == -F(12, (d - 1) * q * q), "identity 12/((d-1)(3d-7)^2)")
        check(1 - (d - 1) * b * (1 - b - eta) == -F(3 * d - 19, q * q) + (d - 1) * b * eta, "identity 3d-19")
        check(d - 4 - (d - 2) * b * b == -F(3 * d - 4, q * q), "identity 3d-4")
        check(F(3, d - 1) - F(6, q) == F(3 * (d - 5), (d - 1) * q), "identity 3(d-5)")
    b, eta, _ = paper_params(6, F(1))
    check(1 - 5 * b * (1 - b - eta) > 0, "paper choice of b fails at d=6")
    say("[1] paper: %d (d,beta) pairs satisfy every Lemma 3/(12) exponent inequality; 4 printed identities exact for 7<=d<=120" % n)
    say("    printed b at d=6: stage-hit exponent = %s > 0 (3d-19<0), so the paper's b needs d>=7" % (1 - 5 * b * (1 - b - eta)))


def section_constants():
    check(1 + F(15, 8) <= 3, "p' <= 3")
    check(16 * (1 + 63 ** 2) <= 256 ** 2, "sqrt(1+63^2)/256 <= 1/4")
    check(9 * 65 <= 27 ** 2, "3 sqrt65 <= 27")
    check(2 - F(5, 4) / F(3, 4) == F(1, 3), "D Pi > 1/3")
    check(F(1, 108) > F(1, 256) and F(1, 256) - F(1, 512) > F(1, 4096), "delta chain")
    check(512 ** 2 * 17 < 4096 ** 2, "512 sqrt17 < 4096")
    check(-1 + 6 * F(1, 16) < -F(1, 2), "t<0 slope")
    check(F(1, 8) + F(1, 4) == F(3, 8), "3/8")
    # s' ^2 <= 90 (1-s) on [0,1]: 900 x^4 (1-x)^4 <= 90 (1-x)^3 (1+3x+6x^2); checked by Bernstein-free reduction
    # 10 x^4 (1-x) <= 1+3x+6x^2 since x^4(1-x) <= 256/3125 <= 1/10
    check(F(256, 3125) * 10 <= 1, "s'^2 <= 90(1-s)")
    for i in range(0, 101):
        x = F(i, 100)
        s = 10 * x ** 3 - 15 * x ** 4 + 6 * x ** 5
        check(1 - s == (1 - x) ** 3 * (1 + 3 * x + 6 * x * x), "1-s factorisation")
        check((30 * x * x * (1 - x) ** 2) ** 2 <= 90 * (1 - s), "s'^2 pointwise")
        r = x
        check(1 - 3 * (1 - r) ** 2 + 2 * (1 - r) ** 3 == r * r * (3 - 2 * r), "U_A formula")
        check(1 - r * r * (3 - 2 * r) <= 3 * (1 - r) ** 2, "1-u <= v")
    # size of S0 forced by Fact 2 at d=7: 34 S0^-eta <= 1/2, eta = 1/14^3
    e = 14 ** 3
    check(68 ** e > 10 ** 5000, "S0 >= 68^2744 > 10^5000")
    say("[2] numeric constants of Facts 6,15-17, Lemma 6, Fact 25 verified; at d=7 Fact 2 as written forces S0 >= 68^2744 > 10^5000")


# --------------------------------------------------------- 2. K-scale family
def family_slacks(d, g, xs, rhos, om, hess_mode):
    """xs = [x_0=1,...,x_K=dl], rhos=[rho_0..rho_{K-1}], om = platform radius exponent.
    All returned slacks must be > 0 (nu <= om is allowed with equality)."""
    K = len(rhos)
    dl = xs[K]
    nu = rhos[0] * dl
    out = {}
    out["x0"] = F(1) if xs[0] == 1 else F(-1)
    out["dl>0"] = dl
    out["g>0"] = g
    for m in range(K):
        out["x%d>x%d" % (m, m + 1)] = xs[m] - xs[m + 1]
        out["gap%d" % m] = xs[m + 1] - rhos[m]                       # R_m = o(X_{m+1})
        out["stage%d" % m] = (d - 1) * (rhos[m] - om) - xs[m]        # rule 1
        if m + 1 < K:
            out["rho%d>rho%d" % (m, m + 1)] = rhos[m] - rhos[m + 1]
            out["conn%d" % m] = -(xs[m + 1] + (g - rhos[m]) + (d - 2) * (g - rhos[m + 1]))
            out["wait%d" % m] = -(xs[m + 1] + (d - 1) * (g - rhos[m + 1]))
    out["plateau"] = F(1) if nu <= om else F(-1)                     # V <= W/20
    out["w<V"] = nu - g                                              # w(X)=o(V)
    out["conn_last"] = -(dl + (g - rhos[K - 1]) + (d - 2) * (g - nu))
    out["wait_last"] = -(dl + (d - 1) * (g * dl - nu))
    out["hessian"] = om + dl * g - 2 * g                             # w(X)^2=o(W w(D))
    if hess_mode == "alpha<2":
        out["grad"] = om + dl * (F(1, 2) - g) - F(1, 2)              # sqrt(XA)/W=o(A^{1/alpha}), A>=D/2
    return out


def build(d, K, sg, mu):
    h = F(1, d - 1)
    om = 1 - 2 * h - sg
    xs, rhos = [F(1)], []
    for _ in range(K):
        rhos.append(om + h * xs[-1] + mu)
        xs.append(rhos[-1] + mu)
    return xs, rhos, om


def find_cert(d, g):
    mode = "alpha>=2" if g >= F(1, 2) else "alpha<2"
    for k in range(1, 7):
        for K in range(1, 10):
            for c in (1, 2, 5):
                sg, mu = F(c, 10 ** k), F(1, 10 ** (k + 1))
                xs, rhos, om = build(d, K, sg, mu)
                sl = family_slacks(d, g, xs, rhos, om, mode)
                if all(v > 0 for v in sl.values()):
                    return K, sg, mu, sl
    return None


def g_star(d):
    return F((d - 2) * (d - 3), (d - 1) ** 2)


def a_star(d):
    return F((d - 1) ** 2, 3 * d - 5)


def section_family():
    say("[3] K-scale family: explicit rational certificates (all slacks > 0)")
    targets = []
    for d in range(5, 13):
        targets.append((d, a_star(d) - F(1, 100)))
    targets += [(4, F(119, 100)), (7, F(2)), (8, F(5, 2)), (11, F(7, 2)), (10, F(16, 5))]
    for d, al in targets:
        g = 1 - 1 / al
        c = find_cert(d, g)
        check(c is not None, "certificate d=%d alpha=%s" % (d, al))
        K, sg, mu, sl = c
        name = min(sorted(sl), key=lambda z: sl[z])
        say("    d=%2d alpha=%-9s K=%d sigma=%s mu=%s  (paper exponent %s, sup of family %s)  min slack %s at %s"
            % (d, al, K, sg, mu, F(d - 1, 3) if d >= 7 else "none", a_star(d) if d > 4 else F(6, 5), sl[name].limit_denominator(10 ** 6), name))
    for d in range(4, 400):
        h = F(1, d - 1)
        check(alpha_of(g_star(d)) == a_star(d), "alpha* formula")
        check(g_star(d) == (1 - h) * (1 - 2 * h), "g* formula")
        check(a_star(d) - F(d - 1, 3) == F(2 * (d - 1), 3 * (3 * d - 5)) > F(2, 9), "gain over (d-1)/3 exceeds 2/9")
        dl, om, g = (1 - 2 * h) / (1 - h), 1 - 2 * h, g_star(d)
        check(om + dl * g == 2 * g, "Hessian constraint is exactly tight at the limit point")
        check(dl * (1 + (d - 1) * g) < (d - 1) * om, "waiting constraint slack at limit")
    say("    alpha*(d) - (d-1)/3 = 2(d-1)/(3(3d-5)) > 2/9 for 4<=d<400; Hessian constraint tight at the same limit point")


def section_farkas():
    # variables: g, rho0, om, nu, dl, rl, omP, xlP, rlP ; x0 = 1 ; rows a.v <= c
    V = ["g", "rho0", "om", "nu", "dl", "rl", "omP", "xlP", "rlP"]
    for d in range(4, 200):
        D1, D2 = d - 1, d - 2
        rows = [
            ("connection", {"g": D1, "dl": 1, "rl": -1, "nu": -D2}, 0, F(1, D1)),
            ("gap", {"rl": 1, "dl": -1}, 0, F(1, D1)),
            ("plateau", {"nu": 1, "om": -1}, 0, F(D2, D1)),
            ("stage type 0", {"om": D1, "rho0": -D1}, -1, F(D2, D1 ** 2)),
            ("plateau, parent", {"rho0": 1, "omP": -1}, 0, F(D2, D1)),
            ("last stage, parent", {"xlP": 1, "omP": D1, "rlP": -D1}, 0, F(D2, D1 ** 2)),
            ("nesting, parent", {"xlP": -1}, -1, F(D2, D1 ** 2)),
            ("gap, parent", {"rlP": 1}, 1, F(D2, D1)),
        ]
        comb = {v: F(0) for v in V}
        rhs = F(0)
        for _, a, c, y in rows:
            check(y >= 0, "dual sign")
            rhs += y * c
            for v, k in a.items():
                comb[v] += y * k
        check(comb == {v: F(1 if v == "g" else 0) for v in V}, "dual combination equals objective d=%d" % d)
        check(rhs == g_star(d), "dual value = g*")
        h = F(1, D1)
        p = (1 - 2 * h) / (1 - h)
        pt = {"g": g_star(d), "rho0": 1 - h, "om": 1 - 2 * h, "nu": 1 - 2 * h, "dl": p, "rl": p,
              "omP": 1 - h, "xlP": F(1), "rlP": F(1)}
        for nm, a, c, _ in rows:
            check(sum(k * pt[v] for v, k in a.items()) == c, "complementary slackness " + nm)
        # negative control: dropping one multiplier breaks the certificate
        bad = dict(comb)
        for v, k in rows[3][1].items():
            bad[v] -= rows[3][3] * k
        check(bad != {v: F(1 if v == "g" else 0) for v in V}, "mutated dual rejected")
    say("[4] Farkas/LP duality: for 4<=d<200 dual multipliers prove g <= (d-2)(d-3)/(d-1)^2 and a primal point attains it")
    d = 6
    say("    d=6: g* = %s < 1/2, alpha* = %s < 2, so this family cannot reach eps^-2 at d=6" % (g_star(6), a_star(6)))


def section_one_scale():
    """K=1 (the paper's own architecture, exponents re-optimised): sup alpha = (2-l)/(2-2l+h), l^2-l+h=0."""
    out = []
    for d in range(6, 41):
        h = F(1, d - 1)
        lo, hi = F(1, 2), F(1)
        for _ in range(60):
            mid = (lo + hi) / 2
            if mid * mid - mid + h < 0:
                lo = mid
            else:
                hi = mid
        al = (2 - lo) / (2 - 2 * lo + h)
        check(al > F(d - 1, 3), "one-scale optimum exceeds (d-1)/3")
        check(al < a_star(d), "one-scale optimum below K-scale optimum")
        # feasible rational witness slightly inside
        ok = False
        for k in range(3, 9):
            e = F(1, 10 ** k)
            rho = lo - 3 * e
            dl = rho + e
            g = 1 - 1 / (al - F(1, 200))
            sl = family_slacks(d, g, [F(1), dl], [rho], rho * dl, "alpha>=2" if g >= F(1, 2) else "alpha<2")
            if all(v > 0 for v in sl.values()):
                ok = True
                break
        check(ok, "one-scale witness d=%d" % d)
        if d <= 9:
            out.append("d=%d: %d/1000" % (d, (al * 1000).__floor__()))
    check(all(rho * (1 - dl) * 4 <= 1 for rho, dl in [(F(i, 40), F(j, 40)) for j in range(1, 40) for i in range(1, j + 1)]),
          "rho(1-dl) <= 1/4 so K=1 needs d-1 > 4")
    say("[5] K=1 (paper architecture) re-optimised, floor of 1000*sup alpha: " + ", ".join(out) + "; K=1 is infeasible for d<=5")


def section_negative():
    n = 0
    b, eta, al = paper_params(7, F(1))
    for bb, ee, aa in [(b, eta, al + F(1, 10)), (b, eta * 200, al), (b + F(1, 20), eta, al), (b - F(1, 10), eta, al), (b, -eta, al)]:
        check(not paper_ok(7, bb, ee, aa), "mutated paper parameters must be rejected")
        n += 1
    for d in range(4, 30):
        check(find_cert(d, g_star(d)) is None, "limit exponent itself has no strict certificate")
        n += 1
    check(find_cert(6, F(1, 2)) is None, "alpha=2 at d=6 rejected")
    xs, rhos, om = build(6, 4, F(1, 100), F(1, 1000))
    good = 1 - 1 / F(19, 10)
    base = find_cert(6, good)
    check(base is not None, "d=6 alpha=19/10")
    K, sg, mu, _ = base
    xs, rhos, om = build(6, K, sg, mu)
    muts = [
        (xs, rhos, om + F(1, 20)),
        (xs, [rhos[0] - F(1, 20)] + rhos[1:], om),
        (xs[:-1] + [xs[-1] - F(1, 20)], rhos, om),
        (xs[:-1] + [xs[-1] + F(1, 5)], rhos, om),
    ]
    for a, r, o in muts:
        check(not all(v > 0 for v in family_slacks(6, good, a, r, o, "alpha<2").values()), "mutated certificate rejected")
        n += 1
    say("[6] negative controls: %d mutated or boundary parameter sets rejected" % (n + 1))


# ------------------------------------------------------- 3. tree combinatorics
def leaves_of(br):
    n = 1
    for b in br:
        n *= b
    return n


def scan(br, ptr, stop, rule):
    """0-based pointer; returns (new pointer, skipped)."""
    N = leaves_of(br)
    if rule == 3:
        return ptr + 1, 0
    size = N
    for r in range(stop):
        size //= br[r]
    start = (ptr // size) * size
    if rule == 1:
        end = start + size
    else:
        cs = size // br[stop]
        end = (ptr // cs) * cs + cs
    return end, end - ptr


def section_tree():
    tot = 0
    for br in [(2,), (3,), (2, 2), (3, 2), (2, 3), (2, 2, 2)]:
        N, H = leaves_of(br), len(br)
        moves = [(0, 3)] + [(s, r) for s in range(H) for r in (1, 2)]
        for L in range(1, 5):
            for seq in product(moves, repeat=L):
                ptr = sk = 0
                used = 0
                for (s, r) in seq:
                    if ptr >= N:
                        break
                    used += 1
                    ptr, a = scan(br, ptr, s, r)
                    sk += a
                if ptr >= N:
                    check(sk >= N - used, "skipped >= N - #scans")
                tot += 1
        for leaf in range(N):
            for s in range(H):
                size = N
                for r in range(s):
                    size //= br[r]
                cs = size // br[s]
                c1 = sum(1 for p in range(leaf + 1) if scan(br, p, s, 1)[0] > leaf)
                c2 = sum(1 for p in range(leaf + 1) if scan(br, p, s, 2)[0] > leaf)
                check(c1 == leaf % size + 1 <= size, "rule 1 pointer positions")
                check(c2 == leaf % cs + 1 <= cs, "rule 2 pointer positions")
    say("[7] progress measure: %d scan sequences on 6 trees satisfy skipped >= N - #scans; pointer counts <= X (rule 1), <= D (rule 2)" % tot)


def section_partition():
    """Exact integer partitions with several displacement scales: gaps, leaf fraction."""
    n_ok = 0
    for X in (10 ** 9, 10 ** 12, 7 * 10 ** 14):
        for plan in ([(10 ** 3, 10)], [(10 ** 5, 10 ** 3), (10 ** 3, 10)], [(10 ** 6, 10 ** 4), (10 ** 4, 10 ** 2), (400, 3)]):
            dur = F(X)
            frac = F(1)
            bound = F(1)
            for D, R in plan:
                nn = dur.__floor__() // (D + 16 * R)
                check(nn >= 1, "n >= 1")
                G = (dur - nn * D) / (nn + 1)
                check(8 * R <= G < 16 * R + F(D, nn + 1) and G < 2 * D, "Fact 1")
                lost = 1 - F(nn * D) / dur
                check(lost <= F(16 * R, D + 16 * R) + F(D) / dur, "Fact 2 gap fraction")
                frac *= 1 - lost
                bound -= lost
                dur = F(D)
                n_ok += 1
            check(frac >= bound, "union bound on lost time")
    say("[8] Facts 1-2 verified exactly at %d nodes of one-, two- and three-scale partitions" % n_ok)


def ball_count(k, r2):
    c = 0
    R = 0
    while (R + 1) ** 2 <= r2:
        R += 1
    for p in product(range(-R, R + 1), repeat=k):
        if sum(q * q for q in p) <= r2:
            c += 1
    return c


def section_oneq():
    n = 0
    for k in (1, 2, 3, 4):
        for r in (1, 2, 3):
            c = ball_count(k, r * r)
            check(c <= (2 * r + 1) ** k <= (3 * r) ** k, "lattice ball bound")
            n += 1
    # hierarchical entrance: U = u + v, u uniform on box [R,2R]xB_inf(R), v independent of any law:
    # sup_x P(|U-x|_inf <= r) <= sup_x P(|u-x|_inf <= r)  (the step used for stage hits at type m)
    for R, V, r in [(12, 3, 1), (12, 5, 2), (20, 4, 3)]:
        law = {}
        for a in range(R, 2 * R + 1):
            for b in range(V, 2 * V + 1):
                law[a + b] = law.get(a + b, 0) + 1
        tot = (R + 1) * (V + 1)
        best = max(sum(law.get(y, 0) for y in range(x - r, x + r + 1)) for x in range(0, 3 * R + 3 * V))
        check(F(best, tot) <= F(2 * r + 1, R + 1), "convolution does not increase concentration")
        n += 1
    # interpolation step of Fact 20: max(1-l,l) >= 1/2
    for i in range(0, 101):
        check(max(F(i, 100), 1 - F(i, 100)) >= F(1, 2), "interpolation coefficient")
    say("[9] one-query counting bounds: %d exact lattice/convolution cases" % n)


# ----------------------------------------------------------- 4. manifolds
def section_manifold():
    for be in (F(1), F(1, 2), F(1, 4)):
        for d in range(2, 60):
            up = cap(be) * F(d) / (d + 1 + be)
            check(up < cap(be), "compact upper exponent beats gradient descent")
            check(cap(be) / (1 + be) == 1 / be, "transferred capped lower exponent is 1/beta")
            check((1 / be <= up) == (d >= cap(be)), "1/beta <= upper exponent exactly when d >= 1+1/beta")
            if d >= 5:
                lo = min(a_star(d), cap(be)) / (1 + be)
                check(lo < up, "transferred lower exponent below compact upper exponent")
    check(F(2 * 7, 7 + 2) == F(14, 9), "S^7, beta=1 upper exponent 14/9")
    # (sin x/x)^2 >= 1-x^2/3 and (sinh x/x)^2 <= 1+2x^2/5 on [0,1], via alternating / positive series
    for i in range(1, 101):
        y = F(i * i, 10 ** 4)
        check((1 - y / 6) ** 2 >= 1 - y / 3, "lower metric distortion")
        sh = 1 + y / 6 + y * y / 120 + y ** 3 / 5040 * F(11, 10)
        check(sh * sh <= 1 + 2 * y / 5, "upper metric distortion")
    say("[10] manifold: fixed closed M upper exponent (1+1/beta)d/(d+1+beta) < 1+1/beta (S^7, beta=1: 14/9 < 2); normal-chart distortion bounds exact")


def section_threshold():
    rows = []
    for be in (F(1), F(4, 5), F(2, 3), F(3, 5), F(1, 2), F(2, 5), F(1, 3), F(1, 4)):
        old = 7
        while F(old - 1, 3) < cap(be):
            old += 1
        new = 7
        while a_star(new) <= cap(be):
            new += 1
        check(new <= old, "threshold never worse")
        rows.append("beta=%s: %d->%d" % (be, old, new))
    check("beta=2/3: 9->8" in rows, "beta=2/3 improves 9 to 8")
    say("[11] least dimension where gradient descent is certified optimal (paper -> here): " + ", ".join(rows))


def section_alpha_below_two():
    # Hoelder interpolation used for alpha<2: H^beta G^(1-beta) with H=S^(2/a-1), G=S^(1/a) equals S/w(S)^(1+beta)
    for a in (F(6, 5), F(8, 5), F(19, 10), F(25, 13)):
        for be in (F(1), F(1, 2), F(1, 7)):
            check(be * (2 / a - 1) + (1 - be) / a == 1 - (1 + be) * (1 - 1 / a), "Hoelder exponent identity")
    # limit value of the gradient slack om + dl(1/2-g) - 1/2 at the optimum
    for d, sign in ((4, -1), (5, 1), (6, 1), (7, 1)):
        h = F(1, d - 1)
        v = (1 - 2 * h) + (1 - 2 * h) / (1 - h) * (F(1, 2) - g_star(d)) - F(1, 2)
        check(v * sign > 0, "gradient slack sign at d=%d" % d)
    h = F(1, 3)
    check((1 - 2 * h) + F(1, 2) * (F(1, 2) - F(1, 6)) == F(1, 2) and alpha_of(F(1, 6)) == F(6, 5), "d=4 limit 6/5")
    say("[12] alpha<2: Hoelder interpolation identity exact; gradient condition holds at the limit for d=5,6 and caps d=4 at 6/5")
    # arithmetic behind the UNPROVED remark on depth-dependent widths at beta=1
    for d, x, g, a in ((6, F(25, 33), F(16, 33), F(33, 17)), (5, F(8, 11), F(9, 22), F(22, 13))):
        h = F(1, d - 1)
        check(g == (1 - h) ** 2 * x and g - (1 - x) / 2 == g_star(d) * x and alpha_of(g) == a, "remark arithmetic")
    say("[13] remark only (not a theorem): two-width exponent arithmetic would give 33/17 at d=6 and 22/13 at d=5")


def main():
    section_paper()
    section_constants()
    section_family()
    section_farkas()
    section_one_scale()
    section_negative()
    section_tree()
    section_partition()
    section_oneq()
    section_manifold()
    section_threshold()
    section_alpha_below_two()
    say("ALL %d CHECKS PASSED" % COUNT)


main()
