#!/usr/bin/env python3
"""StructCert-Q certificate engine (Python stdlib only).

Exact linear solves and one fixed rational seed propose matrices. Check the
rounded candidates over the rationals and build flow tubes with dyadic balls.
"""
import hashlib
import json
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(HERE, "certificates")
PREC = 300
ONE = 1 << PREC


def need(cond, msg):
    if not cond:
        raise ValueError(msg)


# --------------------------------------------------------------------------
# dyadic balls: (m, r) means [m - r, m + r] / 2**PREC
# --------------------------------------------------------------------------
def ball(lo, hi=None):
    lo = F(lo)
    hi = lo if hi is None else F(hi)
    need(lo <= hi, "invalid ball endpoints")
    a = lo.numerator * ONE // lo.denominator
    b = -((-hi.numerator * ONE) // hi.denominator)
    m = (a + b) // 2
    return (m, max(m - a, b - m))


ZERO = (0, 0)


def add(*xs):
    return (sum(x[0] for x in xs), sum(x[1] for x in xs))


def neg(a):
    return (-a[0], a[1])


def mul(a, b):
    r = abs(a[0]) * b[1] + abs(b[0]) * a[1] + a[1] * b[1]
    return ((a[0] * b[0]) >> PREC, (r >> PREC) + 2)


def scale(a, q):
    n, d = q.numerator, q.denominator
    return (a[0] * n // d, a[1] * abs(n) // d + 2)


def conv(a, b, k, start=0):
    m = r = 0
    for j in range(start, k + 1):
        am, ar = a[j]
        bm, br = b[k - j]
        m += am * bm
        r += abs(am) * br + abs(bm) * ar + ar * br
    return (m >> PREC, (r >> PREC) + 2)


def inv(a):
    lo, hi = a[0] - a[1], a[0] + a[1]
    need(lo > 0, "ball inverse needs a positive ball")
    p, q = ONE * ONE // hi, ONE * ONE // lo + 1
    m = (p + q) // 2
    return (m, max(m - p, q - m) + 1)


def sincos(a):
    """Certified sine and cosine ball: Taylor at the midpoint, radius by Lipschitz 1."""
    need(abs(a[0]) + a[1] <= ONE, "trig range")
    x = (a[0], 0)
    out = []
    for first in (0, 1):
        term = (ONE, 0) if first == 0 else x
        tot, k = term, first
        while abs(term[0]) + term[1] > 4 and k < 200:
            term = neg(scale(mul(mul(term, x), x), F(1, (k + 1) * (k + 2))))
            tot = add(tot, term)
            k += 2
        out.append((tot[0], tot[1] + abs(term[0]) + term[1] + a[1] + 8))
    return out[1], out[0]


# --------------------------------------------------------------------------
# vector fields as Taylor recursions; coefficient k is already scaled by h**k
# --------------------------------------------------------------------------
def seismic_field(p, variant):
    mu, kb, cb, ks, cs = (F(p[k]) for k in ("mass_ratio", "kb", "cb", "ks", "cs"))
    beta, alpha = F(p["beta"]), F(p["alpha"])
    pd = F(p["g"]) / F(p["story_height"])
    if variant == "linear_first_order":
        pd = F(0)
    lin = variant != "nonlinear"
    kd = ks - pd

    def series(X, h, N, forcing):
        u, v, d, w = ([x] for x in X)
        W, q, D2 = [], [], []
        for k in range(N):
            if lin:
                qk, pk = u[k], scale(d[k], kd)
            else:
                c = scale(conv(u, u, k), beta)
                W.append(add(c, (ONE, 0)) if k == 0 else c)
                if k == 0:
                    iw = inv(W[0])
                    qk = mul(u[0], iw)
                else:
                    s = conv(W, q + [ZERO], k, 1)
                    qk = mul(add(u[k], neg(s)), iw)
                q.append(qk)
                D2.append(conv(d, d, k))
                pk = add(scale(d[k], kd), scale(conv(D2, d, k), -alpha))
            sup = add(scale(w[k], cs), pk)
            iso = add(scale(v[k], cb), scale(qk, kb))
            hk = h / (k + 1)
            fv = add(neg(iso), scale(sup, mu))
            if k < 3:
                fv = add(fv, neg(forcing[k]))
            fw = add(iso, scale(sup, -(1 + mu)))
            u.append(scale(v[k], hk))
            d.append(scale(w[k], hk))
            v.append(scale(fv, hk))
            w.append(scale(fw, hk))
        return [u, v, d, w]
    return series


def fall_field(p, ecc, push, acc):
    """Comparison system for (theta, omega, y, ydot):
       J omega' = g L sin(theta) + g ecc + push - K (1 - y/H) theta - C omega,  y'' = acc."""
    g, L, J, K, C, H = (F(p[k]) for k in ("g", "L", "J", "K", "C", "H"))

    def series(X, h, N, forcing):
        t, w, y, v = ([x] for x in X)
        s0, c0 = sincos(X[0])
        S, Co, G = [s0], [c0], []
        for k in range(N):
            c = scale(y[k], -1 / H)
            G.append(add(c, (ONE, 0)) if k == 0 else c)
            fw = add(scale(S[k], g * L), scale(conv(G, t, k), -K), scale(w[k], -C))
            if k == 0:
                fw = add(fw, ball(g * ecc + push))
            hk = h / (k + 1)
            t.append(scale(w[k], hk))
            w.append(scale(fw, hk / J))
            y.append(scale(v[k], hk))
            v.append(scale(ball(acc), hk) if k == 0 else ZERO)
            # s' = c th', c' = -s th'
            a = b_ = ZERO
            for j_ in range(k + 1):
                td = scale(t[j_ + 1], F(j_ + 1, k + 1))
                a = add(a, mul(Co[k - j_], td))
                b_ = add(b_, mul(S[k - j_], td))
            S.append(a)
            Co.append(neg(b_))
        return [t, w, y, v]
    return series


def bridge_field(p, U):
    wh, ch, l1, l2, wa, ca, m1, m2, m3, c3 = (F(p[k]) for k in (
        "kh", "ch", "l1", "l2", "ka", "ca", "m1", "m2", "m3", "c3"))

    def series(X, h, N, forcing):
        y, v, a, w = ([x] for x in X)
        W2 = []
        for k in range(N):
            W2.append(conv(w, w, k))
            fv = add(scale(y[k], -wh), scale(v[k], -(ch + l1 * U)), scale(a[k], -l2 * U * U))
            fw = add(scale(a[k], m2 * U * U - wa), scale(w[k], m1 * U - ca),
                     scale(conv(W2, w, k), c3), scale(v[k], m3 * U))
            hk = h / (k + 1)
            y.append(scale(v[k], hk))
            a.append(scale(w[k], hk))
            v.append(scale(fv, hk))
            w.append(scale(fw, hk))
        return [y, v, a, w]
    return series


# --------------------------------------------------------------------------
# validated flow tube
# --------------------------------------------------------------------------
def inside(a, b):
    return b[0] - b[1] <= a[0] - a[1] and a[0] + a[1] <= b[0] + b[1]


def pulse_series(pulse, t, h, whole):
    """Taylor coefficients (times h**k) of the ground acceleration on [t, t+h]."""
    for lobe in pulse:
        t0, t1, A = F(lobe["t0"]), F(lobe["t1"]), F(lobe["amp"])
        if t0 <= t and t + h <= t1:
            D = t1 - t0
            s0, s1 = (t - t0) / D, (t - t0 + (h if whole else 0)) / D
            vals = [4 * s0 * (1 - s0), 4 * s1 * (1 - s1)]
            top = F(1) if s0 <= F(1, 2) <= s1 else max(vals)
            c0 = sorted((A * min(vals), A * top))
            c1 = sorted((4 * A * (1 - 2 * s0) * h / D, 4 * A * (1 - 2 * s1) * h / D))
            return [ball(*c0), ball(*c1), ball(-4 * A * h * h / (D * D))]
        need(t + h <= t0 or t1 <= t, "time grid straddles a pulse lobe")
    return [ZERO] * 3


def out_dec(a, E, slack=0):
    T = 10 ** E
    lo, hi = a[0] - a[1], a[0] + a[1]
    return (lo * T >> PREC) - slack, -((-hi * T) >> PREC) + slack


def from_dec(pair, E):
    return ball(F(pair[0], 10 ** E), F(pair[1], 10 ** E))


def tube(series, X0, h, steps, N, E, pulse=(), t0=F(0), stop=None):
    """Returns dict(h, order, exp10, steps=[[B..., X...], ...]) as decimal integers."""
    X, t, rows = list(X0), t0, []
    unit = ONE // 10 ** min(E - 2, 40) + 1
    for _ in range(steps):
        fb = pulse_series(pulse, t, h, True)
        fp = pulse_series(pulse, t, h, False)

        def image(B):
            c = series(B, h, 1, fb)
            # X + [0,1] * h f(B)
            res = []
            for x, cc in zip(X, c):
                lo = min(0, cc[1][0] - cc[1][1])
                hi = max(0, cc[1][0] + cc[1][1])
                m = (lo + hi) // 2
                res.append((x[0] + m, x[1] + max(m - lo, hi - m) + 1))
            return res
        B = [(x[0], x[1] + unit) for x in X]
        for _try in range(40):
            need(all(b[1] < 1000 * ONE for b in B), "Picard box exploded")
            I = image(B)
            if all(inside(i, b) for i, b in zip(I, B)) and _try > 1:
                break
            B = [(i[0], i[1] + i[1] // 12 + unit) for i in I]
        else:
            raise ValueError("Picard box not found")
        Bd = [out_dec(b, E) for b in B]
        B = [from_dec(b, E) for b in Bd]
        need(all(inside(i, b) for i, b in zip(image(B), B)), "Picard inclusion")
        c = series(X, h, N - 1, fp)
        rem = series(B, h, N, fb)
        nxt = []
        for ci, ri in zip(c, rem):
            s = add(*ci)
            nxt.append((s[0] + ri[N][0], s[1] + 2 * ri[N][1]))
        Xd = [out_dec(x, E, 2) for x in nxt]
        X = [from_dec(x, E) for x in Xd]
        need(all(x[1] < ONE for x in X), "tube width exploded at t=%s" % t)
        rows.append([z for pr in Bd + Xd for z in pr])
        t += h
        if stop is not None and stop(Xd, 10 ** E):
            break
    return {"h": str(h), "order": N, "exp10": E, "steps": rows}, X, t


# --------------------------------------------------------------------------
# exact matrices (LDL over Fractions) and rational proposals
# --------------------------------------------------------------------------
def is_pd(M):
    n = len(M)
    need(n and all(len(row) == n for row in M), "matrix shape")
    need(all(M[i][j] == M[j][i] for i in range(n) for j in range(i)), "asymmetric form")
    M = [list(map(F, r)) for r in M]
    for k in range(n):
        if M[k][k] <= 0:
            return False
        for i in range(k + 1, n):
            f = M[i][k] / M[k][k]
            if f:
                for j in range(k, n):
                    M[i][j] -= f * M[k][j]
    return True


def lyap_op(A, P, lam):
    """A^T P + P A + 2 lam P"""
    n = len(A)
    PA = [[sum(P[i][k] * A[k][j] for k in range(n) if A[k][j]) for j in range(n)] for i in range(n)]
    return [[PA[i][j] + PA[j][i] + 2 * lam * P[i][j] for j in range(n)] for i in range(n)]


def solve(M, b):
    n = len(M)
    M = [list(map(F, r)) + [F(x)] for r, x in zip(M, b)]
    for k in range(n):
        p = max(range(k, n), key=lambda i: abs(M[i][k]))
        M[k], M[p] = M[p], M[k]
        for i in range(k + 1, n):
            f = M[i][k] / M[k][k]
            if f:
                for j in range(k, n + 1):
                    M[i][j] -= f * M[k][j]
    x = [F(0)] * n
    for k in reversed(range(n)):
        x[k] = (M[k][n] - sum(M[k][j] * x[j] for j in range(k + 1, n))) / M[k][k]
    return x


def lyap(A, Q, lam=F(0)):
    """Solve for symmetric P with A^T P + P A + 2 lam P = -Q."""
    n = len(A)
    idx = {}
    for i in range(n):
        for j in range(i, n):
            idx[i, j] = len(idx)
    M, b = [], []
    for i in range(n):
        for j in range(i, n):
            row = [F(0)] * len(idx)
            for k in range(n):
                row[idx[min(k, j), max(k, j)]] += A[k][i]
                row[idx[min(i, k), max(i, k)]] += A[k][j]
            row[idx[i, j]] += 2 * lam
            M.append(row)
            b.append(-Q[i][j])
    x = solve(M, b)
    return [[x[idx[min(i, j), max(i, j)]] for j in range(n)] for i in range(n)]


def rat(P, digits=8):
    m = max(abs(x) for r in P for x in r)
    need(m > 0, "zero candidate")
    exponent = len(str(m.numerator)) - len(str(m.denominator))
    if m < F(10) ** exponent:
        exponent -= 1
    s = 10 ** max(0, digits - exponent)
    return [[F(round(x * s), s) for x in r] for r in P]


def inv_entry(P, i):
    n = len(P)
    return solve(P, [int(k == i) for k in range(n)])[i]


# --------------------------------------------------------------------------
# certificates
# --------------------------------------------------------------------------
def canon(o):
    return json.dumps(o, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def emit(name, statement, witness):
    sha = hashlib.sha256(canon(statement).encode()).hexdigest()
    cert = {"schema": "structcert-q/1", "statement": statement,
            "statement_sha256": sha, "witness": witness}
    with open(os.path.join(CERT_DIR, name + ".json"), "w") as fh:
        fh.write(canon(cert) + "\n")
    print("%-28s %s" % (name, sha))
    return sha


def mats(P):
    return [[str(x) for x in r] for r in P]


SURVIVAL = {
    "model": "seismic_base_iso", "claim": "survival_all_time",
    "params": {"g": "981/100", "mass_ratio": "2", "beta": "1", "alpha": "10900",
               "story_height": "10", "kb": ["361/20", "399/20"], "cb": ["9/2", "5"],
               "ks": ["155", "161"], "cs": ["6/5", "7/5"]},
    "a_bar": "189/250", "u_max": "1/2", "drift_cert": "1/20", "drift_collapse": "1/10"}


def seismic_corners(st):
    p = st["params"]
    pr = lambda k: [F(z) for z in p[k]]
    um, dc = F(st["u_max"]), F(st["drift_cert"])
    mu, pd = F(p["mass_ratio"]), F(p["g"]) / F(p["story_height"])
    kb = [pr("kb")[0] / (1 + F(p["beta"]) * um * um), pr("kb")[1]]
    ks = [pr("ks")[0] - pd - F(p["alpha"]) * dc * dc, pr("ks")[1] - pd]
    out = []
    for k in kb:
        for c in pr("cb"):
            for s in ks:
                for z in pr("cs"):
                    A = [[0, 1, 0, 0], [-k, -c, mu * s, mu * z],
                         [0, 0, 0, 1], [k, c, -(1 + mu) * s, -(1 + mu) * z]]
                    out.append([[F(x) for x in r] for r in A])
    return out


def survival_checks(st, P, tau):
    """All matrices that must be positive definite."""
    a = F(st["a_bar"])
    n = 4
    ms = [P]
    for A in seismic_corners(st):
        L = lyap_op(A, P, tau / 2)
        # b = (0,-1,0,0): P b = -column 1
        M = [[-L[i][j] for j in range(n)] + [a * P[i][1]] for i in range(n)]
        M.append([a * P[1][j] for j in range(n)] + [tau])
        ms.append(M)
    for i, lim in ((0, F(st["u_max"])), (2, F(st["drift_cert"]))):
        M = [list(P[r]) + [F(int(r == i))] for r in range(n)]
        M.append([F(int(j == i)) for j in range(n)] + [lim * lim])
        ms.append(M)
    return ms


def make_survival():
    # A feasible search result, in millionths. No optimisation assumption.
    seed = [[4835722, 591239, -16041558, 447251],
            [591239, 807758, -4165882, 502114],
            [-16041558, -4165882, 461618157, -1768238],
            [447251, 502114, -1768238, 1435242]]
    P = [[F(x, 10 ** 6) for x in row] for row in seed]
    tau = F(11521, 25000)
    need(all(is_pd(M) for M in survival_checks(SURVIVAL, P, tau)), "survival LMI")
    return emit("seismic_survival", SURVIVAL, {"P": mats(P), "tau": str(tau)})


BLIND = {
    "model": "seismic_base_iso", "claim": "linear_modal_blindness",
    "params": {"g": "981/100", "mass_ratio": "2", "beta": "1", "alpha": "1075",
               "story_height": "7/2", "kb": "19", "cb": "3", "ks": "27", "cs": "1/2"},
    "pulse": [{"t0": "0", "t1": "4/5", "amp": "2"}, {"t0": "4/5", "t1": "8/5", "amp": "-2"}],
    "drift_collapse": "3/20", "linear_drift_bound": "3/25", "nonlinear_drift_exceeds": "3/10"}


def linear_matrix(p, variant):
    mu, kb, cb, ks, cs = (F(p[k]) for k in ("mass_ratio", "kb", "cb", "ks", "cs"))
    s = ks - (F(p["g"]) / F(p["story_height"]) if variant == "linear_tangent_pdelta" else 0)
    return [[F(0), F(1), F(0), F(0)], [-kb, -cb, mu * s, mu * cs],
            [F(0), F(0), F(0), F(1)], [kb, cb, -(1 + mu) * s, -(1 + mu) * cs]]


def make_blind():
    st = BLIND
    p = st["params"]
    X0 = [ZERO] * 4
    lim = F(st["nonlinear_drift_exceeds"])
    h = F(1, 50)

    def stop(Xd, T):
        return Xd[2][0] > lim * T or Xd[2][1] < -lim * T
    nl, X, t = tube(seismic_field(p, "nonlinear"), X0, h, 80, 24, 50, st["pulse"], stop=stop)
    need(len(nl["steps"]) < 80, "nonlinear collapse not reached")
    print("  nonlinear drift passes %s m at t=%s" % (lim, t))
    wit = {"nonlinear": nl}
    dl = F(st["linear_drift_bound"])
    for var in ("linear_first_order", "linear_tangent_pdelta"):
        A = linear_matrix(p, var)
        Q = [[int(i == j) * (1, 1, 1, F(1, 10))[i] for j in range(4)] for i in range(4)]
        P = rat(lyap(A, Q))
        need(is_pd(P) and is_pd([[-x for x in r] for r in lyap_op(A, P, F(0))]), "linear tail P")
        tb, X, t = tube(seismic_field(p, var), X0, h, 300, 20, 70, st["pulse"])
        T = 10 ** 70
        peak = max(max(-r[4], r[5]) for r in tb["steps"])
        need(peak < dl * T, "linear peak %s" % F(peak, T))
        # Bound the actual exported decimal box, including rounding slack.
        end = tb["steps"][-1][8:]
        r = [F(max(abs(a), abs(b)), T) for a, b in zip(end[::2], end[1::2])]
        def bound(M):
            return sum(abs(M[i][j]) * r[i] * r[j] for i in range(4) for j in range(4))
        level = bound(P) * F(1001, 1000)
        P = rat([[x / level for x in row] for row in P])
        need(is_pd(P) and is_pd([[-x for x in row] for row in lyap_op(A, P, F(0))])
             and bound(P) <= 1, "rounded tail certificate")
        need(inv_entry(P, 2) < F(peak, T) ** 2, "tail exceeds tube peak")
        print("  %s peak drift <= %s m" % (var, F(peak, T)))
        wit[var] = {"tube": tb, "P_tail": mats(P)}
    return emit("seismic_modal_blindness", st, wit)


VERT = {
    "model": "vertical_collapse_pdelta", "claim": "two_sided_imperfection_bracket",
    "params": {"g": "981/100", "L": "15", "J": "300", "K": "60", "C": "15", "H": "30",
               "held_fraction": "3/10", "held_arm": "8", "resistance": ["39/200", "41/200"]},
    "safe": {"tau": "7/40", "ecc": "11/40"}, "unsafe": {"tau": "93/500", "ecc": "73/250"},
    "unsafe_max": {"tau": "99/500", "ecc": "31/100"}, "comparison_cap": "11/100",
    "theta_safe": "1/10", "theta_topple": "1/10", "roof_clearance": "3"}


def fall_setup(st, side):
    """Constants of the upper (safe) or lower (unsafe) comparison system."""
    p = st["params"]
    g, H, q, b = (F(p[k]) for k in ("g", "H", "held_fraction", "held_arm"))
    rlo, rhi = (F(z) for z in p["resistance"])
    tau, e = F(st[side]["tau"]), F(st[side]["ecc"])
    tm = F(st["theta_safe" if side == "safe" else "comparison_cap"])
    cos_lo = 1 - tm * tm / 2
    fast = g * (1 - rlo * cos_lo)
    if side == "safe":
        return tau, e, q * g * b, fast, fast, None
    delayed = q * F(st["unsafe_max"]["tau"]) / tau
    need(1 - rhi > delayed, "negative comparison acceleration")
    return tau, e * cos_lo, q * g * b, g * (1 - rhi - delayed), g * (1 - rhi), fast


def make_vertical():
    st = VERT
    p = st["params"]
    wit = {}
    E = 24
    T = 10 ** E
    g, L, K, H = (F(p[k]) for k in ("g", "L", "K", "H"))
    cap = F(st["comparison_cap"])
    need(g * L * min(F(5, 6), 1 - cap ** 2 / 2) > K, "comparison hypothesis")
    for side in ("safe", "unsafe"):
        tau, e, push, acc_held, acc, fast = fall_setup(st, side)
        a, X, t = tube(fall_field(p, e, push, acc_held), [ZERO] * 4, tau / 8, 8, 10, E)
        f = fall_field(p, e, F(0), acc)
        h = F(1, 50)
        slow = g * (1 - F(p["resistance"][1]))
        slow_held = slow - g * F(p["held_fraction"])
        if side == "safe":
            n = 0
            while slow_held * tau * (tau + 2 * n * h) + slow * (n * h) ** 2 < 2 * H:
                n += 1
            b, X, t = tube(f, X, h, n, 10, E, t0=t)
            top = max(max(-r[0], r[1]) for r in a["steps"] + b["steps"])
            print("  safe T=%s |theta| <= %s" % (t, F(top, T)))
            need(top < F(st["theta_safe"]) * T, "safe tilt")
        else:
            n = 0
            def fast_distance(s):
                return (fast * (tau + s) ** 2 - g * F(p["held_fraction"]) * tau * (tau + 2 * s)) / 2
            while fast_distance((n + 1) * h) < H:
                n += 1
            b, X, t = tube(f, X, h, n, 10, E, t0=t)
            last = b["steps"][-1]
            need(max(max(-r[0], r[1]) for r in a["steps"] + b["steps"]) < cap * T,
                 "lower comparison outside cap")
            print("  unsafe T=%s theta >= %s" % (t, F(last[8], T)))
            need(last[8] > F(st["theta_topple"]) * T, "topple witness")
            need(all(r[10] > 0 for r in a["steps"] + b["steps"]), "tilt rate sign")
        wit[side] = {"held": a, "fall": b}
    return emit("vertical_collapse_bracket", st, wit)


BRIDGE = {
    "model": "bridge_flutter_barrier", "claim": "flutter_bracket_and_tmd_gain",
    "params": {"kh": "16/25", "ch": "1/50", "l1": "1/500", "l2": "1/5000", "ka": "29/10",
               "ca": "4/25", "m1": "1/250", "m2": "1/5000", "m3": "1/2000", "c3": "3/2"},
    "tmd": {"mu": "1/200", "kt": "13/5", "ct": "1/5"},
    "rate_limit": "1/25", "decay_rate": "1/2000",
    "initial_box": {"h": "1/1000", "hdot": "1/1000", "alpha": "1/200", "alphadot": "1/200",
                    "z": "1/1000", "zdot": "1/1000"},
    "U_safe_bare": "38", "U_flutter_bare": "40", "U_safe_tmd": "95/2",
    "gust": {"U": "70", "alphadot_exceeds": "1/20"},
    "gain_over_safe": "1/4", "gain_over_flutter": "3/16"}


def bridge_matrix(st, U, W, s, tmd):
    p = {k: F(v) for k, v in st["params"].items()}
    A = [[0, 1, 0, 0], [-p["kh"], -(p["ch"] + p["l1"] * U), -p["l2"] * W, 0],
         [0, 0, 0, 1], [0, p["m3"] * U, p["m2"] * W - p["ka"], p["m1"] * U - p["ca"] + s]]
    if tmd:
        m, k, c = (F(st["tmd"][z]) for z in ("mu", "kt", "ct"))
        A = [r + [0, 0] for r in A]
        A[3] = [A[3][0], A[3][1], A[3][2] - m * k, A[3][3] - m * c, m * k, m * c]
        A += [[0, 0, 0, 0, 0, 1], [0, 0, k, c, -k, -c]]
    return [[F(x) for x in r] for r in A]


def bridge_cell(st, lo, hi, tmd):
    R, lam = F(st["rate_limit"]), F(st["decay_rate"])
    smax = F(st["params"]["c3"]) * R * R
    mid = (lo + hi) / 2
    A = bridge_matrix(st, mid, mid * mid, smax * F(9, 10), tmd)
    n = len(A)
    wt = [1, 1, 2, 1, F(1, 50), F(1, 50)]
    P = lyap(A, [[int(i == j) * wt[i] for j in range(n)] for i in range(n)], lam * F(21, 20))
    if not is_pd(P):
        return None
    s = inv_entry(P, 3) / R ** 2 * F(10001, 10000)
    P = rat([[x * s for x in r] for r in P])
    M = [list(P[r]) + [F(int(r == 3))] for r in range(n)] + [[F(int(j == 3)) for j in range(n)] + [R * R]]
    if not (is_pd(P) and is_pd(M)):
        return None
    for U in (lo, hi):
        for W in (lo * lo, hi * hi):
            for sg in (F(0), smax):
                L = lyap_op(bridge_matrix(st, U, W, sg, tmd), P, lam)
                if not is_pd([[-x for x in r] for r in L]):
                    return None
    ib = [F(st["initial_box"][k]) for k in ("h", "hdot", "alpha", "alphadot", "z", "zdot")][:n]
    worst = 0
    for mask in range(1 << (n - 1)):
        x = [ib[i] * (-1 if mask >> i & 1 else 1) for i in range(n)]
        worst = max(worst, sum(P[i][j] * x[i] * x[j] for i in range(n) for j in range(n)))
    need(worst <= 1, "initial box leaves ellipsoid at U=%s: %s" % (mid, worst))
    return P


def bridge_cover(st, Us, tmd):
    out, stack = [], [(F(0), Us)]
    while stack:
        lo, hi = stack.pop()
        P = bridge_cell(st, lo, hi, tmd)
        if P is None:
            need(hi - lo > F(1, 20), "no Lyapunov cell at U=%s" % lo)
            m = (lo + hi) / 2
            stack += [(m, hi), (lo, m)]
        else:
            out.append({"U_lo": str(lo), "U_hi": str(hi), "P": mats(P)})
    return out


def make_bridge():
    st = BRIDGE
    wit = {}
    for key, tmd in (("cover_bare", False), ("cover_tmd", True)):
        wit[key] = bridge_cover(st, F(st["U_safe_tmd" if tmd else "U_safe_bare"]), tmd)
        print("  %s: %d wind-speed cells" % (key, len(wit[key])))
    # Chetaev instability certificate at U_flutter
    Uf, R = F(st["U_flutter_bare"]), F(st["rate_limit"])
    smax = F(st["params"]["c3"]) * R * R
    A = bridge_matrix(st, Uf, Uf * Uf, smax / 2, False)
    S = rat(lyap(A, [[-int(i == j) for j in range(4)] for i in range(4)]))
    x0 = [F(0), F(0), F(0), F(st["initial_box"]["alphadot"])]
    V0 = S[3][3] * x0[3] ** 2
    need(V0 > 0, "Chetaev start")
    nu = F(round(500000 / max(sum(abs(x) for x in r) for r in S)), 10 ** 6)
    for s in (F(0), smax):
        L = lyap_op(bridge_matrix(st, Uf, Uf * Uf, s, False), S, -nu / 2)
        need(is_pd(L), "Chetaev growth")
    wit["chetaev"] = {"S": mats(S), "nu": str(nu), "x0": [str(x) for x in x0]}
    print("  Chetaev growth rate nu = %s per s" % nu)
    lim = F(st["gust"]["alphadot_exceeds"])

    def stop(Xd, T):
        return Xd[3][0] > lim * T or Xd[3][1] < -lim * T
    tb, X, t = tube(bridge_field(st["params"], F(st["gust"]["U"])), [ball(x) for x in x0],
                    F(1, 8), 400, 32, 70, stop=stop)
    need(stop([tb["steps"][-1][8 + 2 * i:10 + 2 * i] for i in range(4)], 10 ** 70), "gust escape not reached")
    print("  gust tube escapes at t=%s s" % t)
    wit["gust_tube"] = tb
    return emit("bridge_flutter", st, wit)


def main():
    os.makedirs(CERT_DIR, exist_ok=True)
    jobs = {"survival": make_survival, "blind": make_blind, "vertical": make_vertical, "bridge": make_bridge}
    for name in (sys.argv[1:] or list(jobs)):
        jobs[name]()
    return 0


if __name__ == "__main__":
    sys.exit(main())
