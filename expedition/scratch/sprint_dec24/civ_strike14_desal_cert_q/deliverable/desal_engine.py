#!/usr/bin/env python3
"""DesalCert-Q generator: exact rational SWRO + pressure-exchanger certificates.

Every number is an int or a fractions.Fraction.  The solver only proposes
witnesses; verify_desal_certs.py proves them with separate code.

Units: flow m3/h per vessel, salt g/L, salt flow kg/h, pressure bar,
flux L/m2/h, SEC kWh/m3.  Witness integers are numerators over 2^24.

Usage:  python3 -I -B desal_engine.py [OUTPUT_DIR]
"""
import hashlib
import json
import multiprocessing
import os
import sys
from fractions import Fraction as Fr

D = 1 << 24
N = 8
AREA = Fr(40)            # m2 per element
QF = Fr(10)              # vessel feed flow
KREF = Fr(160)           # mass transfer coefficient at 8 m3/h, 25 C
QREF = Fr(8)
KT = Fr(3, 100)          # relative increase of k per kelvin
KAPPA = Fr(7, 2000)      # bar/(m3/h)^2 per element
OSM = Fr(37, 50)         # bar/(g/L) at 298.15 K
BRATIO = Fr(11, 200)     # salt permeability B / water permeability A (bar)
E_LOW, E_HIGH = Fr(3020), Fr(2640)   # K, below / above 25 C
T0 = Fr(5963, 20)        # 298.15 K
CEL = Fr(5463, 20)       # 273.15 K
C40 = Fr(82)             # assumed TDS proxy for a scaling threshold at 40 C
JMAX = Fr(28)
NDPMIN = Fr(1)
DPMAX = Fr(1)
CPMAX = Fr(1, 2)
ETA_P, ETA_B, ETA_S, ETA_I = Fr(22, 25), Fr(17, 20), Fr(17, 20), Fr(17, 20)
ETA_PX = Fr(24, 25)
LEAK = Fr(1, 100)        # PX lubrication flow / brine flow
PINT, PLP = Fr(2), Fr(1)
PSLACK = Fr(1, 1 << 16)

CONSTANTS = {
    "N": 8, "area": "40", "feed_flow": "10", "k_ref": "160", "q_ref": "8", "k_temp": "3/100",
    "kappa": "7/2000", "osmotic": "37/50", "B_over_A": "11/200", "E_below_25C": "3020", "E_above_25C": "2640",
    "T_ref_K": "5963/20", "T_zero_K": "5463/20", "c_scale_40C": "82", "J_max": "28", "ndp_min": "1", "dp_max": "1",
    "permeate_tds_max": "1/2", "eta_pump": "22/25", "eta_booster": "17/20", "eta_interstage": "17/20",
    "eta_intake": "17/20", "eta_px": "24/25", "px_lubrication": "1/100", "p_intake": "2", "p_lp_out": "1",
    "grid": D, "loss_box_max": "3", "comparison_min_flow": "4",
}

R45, R48 = Fr(9, 20), Fr(12, 25)
BOX = ((Fr(361, 10), Fr(399, 10)), (Fr(22), Fr(28)), (Fr(1, 50), Fr(3, 50)))
NOMINAL = (Fr(38), Fr(25), Fr(1, 25))
COLD = (Fr(399, 10), Fr(22), Fr(3, 50))
HOT = (Fr(399, 10), Fr(28), Fr(3, 50))


def flat(a, b=()):
    boost = [Fr(0)] * N
    for k, v in b:
        boost[k] = Fr(v)
    return [Fr(x) for x in a], boost


UNIFORM = flat([Fr(21, 20)] * 8)
UNIFORM_NEXT = flat([Fr(11, 10)] * 8)
STAGED = flat([1, 1] + [Fr(9, 5)] * 6)
STAGED_BOOST = flat([1, 1] + [Fr(9, 5)] * 6, ((4, 2),))
UNIFORM_BOOST = flat([Fr(21, 20)] * 8, ((4, 2),))
OVERBOOST = flat([1, 1, 1] + [Fr(9, 5)] * 5, ((3, 8),))
EXIT_CASE = flat([Fr(6, 5)] * 8)
BEST_NOM = flat([Fr(3, 2)] + [Fr(9, 5)] * 7, ((4, 2),))
BEST_COLD = BEST_NOM


class Infeasible(Exception):
    """No witness on this cell (too wide, or no positive flux)."""


# ---------- directed rounding and transcendental enclosures ----------
def down(x, g=D):
    return Fr(x.numerator * g // x.denominator, g)


def up(x, g=D):
    return Fr(-(-x.numerator * g // x.denominator), g)


def exp_pair(x):
    """Taylor polynomial with remainder on [0, 3/2]; returns (lower, upper)."""
    if x < 0:
        a, b = exp_pair(-x)
        return Fr(b.denominator, b.numerator), Fr(a.denominator, a.numerator)
    if x > Fr(3, 2):
        raise Infeasible("exp argument")
    s = 1 << 64
    lo_x = x.numerator * s // x.denominator
    hi_x = -(-x.numerator * s // x.denominator)
    lo_t = hi_t = lo = hi = s
    n = 1
    while hi_t > 1 and n < 40:
        lo_t = lo_t * lo_x // (n * s)
        hi_t = -(-hi_t * hi_x // (n * s))
        lo += lo_t
        hi += hi_t
        n += 1
    # Successive terms from here shrink by at least a factor of two.
    if 2 * hi_x > n * s:
        raise Infeasible("Taylor tail")
    return Fr(lo, s), Fr(hi + hi_t, s)


def root8(n, x):
    """floor(n^(1/8)) by integer Newton iteration from x >= the root."""
    if n <= 0 or x <= 0:
        raise Infeasible("root domain")
    while True:
        y = (7 * x + n // x ** 7) // 8
        if y >= x:
            return x
        x = y


def power78(q):
    """Enclosure of (q/QREF)^(7/8)."""
    s = 1 << 44
    y = Fr(q, QREF)
    # the tangent at y = 1 lies above the concave eighth root
    start = (s * (y.numerator + 7 * y.denominator)) // (8 * y.denominator) + 1
    r = root8(y.numerator * s ** 8 // y.denominator, start)
    return Fr(r ** 7, s ** 7), Fr((r + 1) ** 7, s ** 7)


def temp_factor(t):
    e = E_LOW if t <= 25 else E_HIGH
    return exp_pair(e * (Fr(1, T0) - Fr(1, t + CEL)))


def osmotic(t):
    return OSM * Fr(t + CEL, T0)


def ceiling(t):
    return C40 * (1 - Fr((t - 40) ** 2, 10000))


def transfer(t):
    return KREF * (1 + KT * (t - 25))


# ---------- one element ----------
def residual(qi, qo, p, a, al, m, kf, low):
    """J - A(P - dP/2 - pi_w) with beta rounded down (low) or up."""
    j = (qi - qo) * Fr(1000, AREA)
    qa = (qi + qo) * Fr(1, 2)
    k = power78(qa)
    x = Fr(j, kf * (k[1] if low else k[0]))
    if x < 0:
        raise Infeasible("negative flux")
    beta = exp_pair(x)[0 if low else 1]
    pw = al * m * beta * Fr(1, qa)
    r = j - a * (p - KAPPA * qa * qa * Fr(1, 2) - pw)
    return r


W = 64


def fix(x):
    return (x.numerator << W) // x.denominator


def flow_guess(qi, p, a, al, m, kf, q):
    """Quasi-Newton proposal with 64 fractional bits. Only residual tests count."""
    qi, p, a, am, kf, q = fix(qi), fix(p), fix(a), fix(al * m), fix(kf), fix(q)
    one, slope, kap, qref = 1 << W, fix(Fr(1000, AREA)), fix(KAPPA), fix(QREF)
    for _ in range(12):
        j = slope * (qi - q) >> W
        qa = (qi + q) >> 1
        y = (qa << W) // qref
        r = root8(y << (7 * W), (y + 7 * one) // 8 + 1)
        k = kf * y // r                          # y^(7/8) = y / y^(1/8)
        x = (j << W) // k
        if x > one or x < -one:
            raise Infeasible("flux range")
        beta = term = one
        n = 1
        while term > 1 or term < -1:
            term = term * x // (n << W)
            beta += term
            n += 1
        pw = (am * beta >> W << W) // qa
        res = j - (a * (p - ((kap * qa >> W) * qa >> (W + 1)) - pw) >> W)
        der = slope + (a * pw >> W) * ((slope << W) // k + (one << W) // (2 * qa)) // one
        dq = (res << W) // der
        q += dq
        if q <= one:
            raise Infeasible("dry element")
        q = min(q, qi)
        if -(1 << (W - 34)) < dq < (1 << (W - 34)):
            break
    return Fr(q >> (W - 30), 1 << 30)


def step(qi, p, a, al, m, kf, low, guess, exact=True):
    """One-sided comparison with the outlet, including zero extraction."""
    q = flow_guess(qi, p, a, al, m, kf, min(guess, qi))
    if not exact:
        return min(q, qi)
    q = down(q) if low else up(q)
    shift = Fr(-1, D) if low else Fr(1, D)
    eps = Fr(1, 1 << 30)
    for _ in range(6):
        q = q + shift
        if q >= qi and not low:
            return qi
        if q <= 4 or q >= qi:
            raise Infeasible("comparison domain")
        r = residual(qi, q, p, a, al, m, kf, low)
        if (r >= eps if low else r <= -eps):
            return q
    raise Infeasible("rounding")


class Env:
    """Index 0 favours extraction. Index 1 opposes it."""

    def __init__(self, box, design, rec):
        self.s, (t0, t1), mix = box
        self.e = tuple(e * (1 - LEAK) for e in mix)
        lo, hi = temp_factor(t0)[0], temp_factor(t1)[1]
        self.A = [(up(a * hi, 1 << 40), down(a * lo, 1 << 40)) for a in design[0]]
        self.boost = design[1]
        self.al = osmotic(t0), osmotic(t1)
        self.kf = transfer(t1), transfer(t0)
        self.rec = rec
        self.qb = (1 - rec) * QF

    def masses(self, losses):
        # M = s (F-e Qb)/(1-e) - e sum(L)/(1-e). Increasing in e here.
        bounds = []
        for i, (s, e) in enumerate(zip(self.s, self.e)):
            l = [pair[1 - i] for pair in losses]
            if sum(l) >= self.rec * QF * s:
                raise Infeasible("PX derivative")
            m = (s * (QF - e * self.qb) - e * sum(l)) / (1 - e)
            row = []
            for loss in l:
                row.append((down if i == 0 else up)(m, 1 << 40))
                m -= loss
            bounds.append(row)
        return list(zip(*bounds))


def march(env, p1, salt, corner, low, guess, exact=True):
    """Whole-vessel trajectory; salt is a list of (lower, upper) per element."""
    q, p, out, press = QF, p1, [], []
    for k in range(N):
        p = p + env.boost[k]
        press.append(p)
        qn = step(q, p, env.A[k][corner], env.al[corner], salt[k][corner], env.kf[corner], low, guess[k], exact)
        p = p - KAPPA * ((q + qn) * Fr(1, 2)) ** 2
        p = up(p, 1 << 40) if low else down(p, 1 << 40)
        out.append(qn)
        q = qn
    return out, press


def root_pressure(miss, p0, tol):
    """Secant search for miss(p) = 0; miss falls about 1/4 m3/h per bar."""
    pa, fa = p0, miss(p0)
    if abs(fa) < tol:
        return pa
    pb = down(pa + 4 * fa, 1 << 30)
    for _ in range(14):
        fb = miss(pb)
        if abs(fb) < tol or fa == fb:
            break
        pa, fa, pb = pb, fb, down(pb - fb * Fr(pb - pa, fb - fa), 1 << 30)
    return pb


def feed_pressure(env, salt, corner, low, p0, guess):
    """Propose a pressure and prove the sign of its recovery error."""
    last = [guess]

    def miss(p):
        last[0] = march(env, p, salt, corner, low, last[0], False)[0]
        return last[0][-1] - env.qb
    p = root_pressure(miss, p0, Fr(1, 1 << 20))
    p = down(p - PSLACK) if low else up(p + PSLACK)
    path, press = march(env, p, salt, corner, low, last[0])
    if (path[-1] <= env.qb if low else path[-1] >= env.qb):
        raise Infeasible("pressure bracket")
    return p, path, press


def sec_value(env, p1, drop, stage_flow):
    """(true, uncapped) kWh/m3; the PX surplus is throttled, never credited."""
    qp, qb = env.rec * QF, env.qb
    qx = (1 - LEAK) * qb
    lift = sum(env.boost[1:])
    x = qx * p1 - ETA_PX * (qb * (p1 + lift - drop) + qx * PINT) + qb * PLP
    w = PINT * QF * Fr(1, ETA_I) + (qp + LEAK * qb) * (p1 - PINT) * Fr(1, ETA_P)
    w += sum(b * q for b, q in zip(env.boost, stage_flow)) * Fr(1, ETA_S)
    u = Fr(1, 36 * qp)
    return (w + max(x, Fr(0)) * Fr(1, ETA_B)) * u, (w + x * Fr(1, ETA_B)) * u


def ints(xs):
    if any((x * D).denominator != 1 for x in xs):
        raise Infeasible("off grid")
    return [int(x * D) for x in xs]


def certify(box, design, rec=R45):
    """Start from unconditional loss bounds, then intersect successive images."""
    env = Env(box, design, rec)
    upper_mass = env.s[1] * (QF - env.e[1] * env.qb) / (1 - env.e[1])
    peak_a = max(x for x, y in env.A)
    upper_beta = exp_pair(25 * (QF - env.qb) / (env.kf[1] * power78(env.qb)[0]))[1]
    if upper_mass * peak_a * BRATIO * upper_beta / (25 * env.qb) >= 3:
        raise Infeasible("initial salt loss box")
    pl = ph = Fr(55)
    qa = qb = [QF - (QF - env.qb) * Fr(k + 1, N) for k in range(N)]
    losses = [(Fr(0), Fr(3))] * N
    layers = []
    passes = 4 if box[0][1] - box[0][0] < Fr(1, 16) else 2
    for turn in range(passes):
        salt = env.masses(losses)
        pl, qa, _ = feed_pressure(env, salt, 0, True, pl, qa)
        ph, qb, _ = feed_pressure(env, salt, 1, False, max(pl, ph), qb)
        if ph < pl or pl <= 40:
            raise Infeasible("pressure order")
        qc, prc = march(env, ph, salt, 0, True, qa)
        qd, prd = march(env, pl, salt, 1, False, qb)
        ql, qh = [QF] + qc[:-1] + [env.qb], [QF] + qd[:-1] + [env.qb]
        out = {"P": ints([pl, ph]), "qa": ints(qa), "qb": ints(qb),
               "qc": ints(qc[:-1]), "qd": ints(qd[:-1])}
        for key in ("J", "beta", "cw", "ndp", "loss"):
            out[key] = [[], []]
        out["dp"] = []
        new = []
        for k, ((ml, mh), (ah, al)) in enumerate(zip(salt, env.A)):
            u, v = (ql[k] + ql[k+1]) / 2, (qh[k] + qh[k+1]) / 2
            hi = min((qh[k] - ql[k+1]) * 25,
                     (qh[k] - step(qh[k], prc[k], ah, env.al[0], ml, env.kf[0], True, qc[k])) * 25)
            lo = max((ql[k] - qh[k+1]) * 25,
                     (ql[k] - step(ql[k], prd[k], al, env.al[1], mh, env.kf[1], False, qd[k])) * 25)
            if lo < 0 or hi < lo or (turn == passes-1 and not lo):
                raise Infeasible("flux range")
            bl = max(Fr(1), down(exp_pair(lo / (env.kf[0] * power78(v)[1]))[0] - Fr(1, 1 << 30)))
            bh = up(exp_pair(hi / (env.kf[1] * power78(u)[0]))[1] + Fr(1, 1 << 30))
            wl, wh = down(bl * ml / v), up(bh * mh / u)
            nl, nh = down(lo / ah), up(hi / al)
            # Salt diffusion with permeate concentration retained in the gradient.
            ll = down(AREA * BRATIO * al * wl * lo / (lo + BRATIO * al) / 1000)
            lh = up(AREA * BRATIO * ah * wh * hi / (hi + BRATIO * ah) / 1000)
            new.append((max(ll, losses[k][0]), min(lh, losses[k][1])))
            for key, l, h in (("J", lo, hi), ("beta", bl, bh), ("cw", wl, wh),
                              ("ndp", nl, nh), ("loss", ll, lh)):
                a, b = ints([l, h])
                out[key][0].append(a)
                out[key][1].append(b)
            out["dp"].append(int(up(KAPPA * v * v) * D))
        if any(l > h for l,h in new):
            raise Infeasible("empty salt intersection")
        losses = new
        layers.append(out)
    drop_lo, drop_hi = [sum(KAPPA * ((x + y) / 2) ** 2 for x, y in zip(q, q[1:])) for q in (ql, qh)]
    low = sec_value(env, pl, drop_lo, ql)
    high = sec_value(env, ph, drop_hi, qh)
    out["cp"] = int(up(sum(h for l, h in losses) / (rec * QF)) * D)
    out["sec"] = ints([down(low[0]), up(high[0])])
    out["prior"] = layers[:-1]
    return out, (low[1], high[1])


def is_safe(rec, box):
    return (max(rec["J"][1]) <= JMAX * D and max(rec["cw"][1]) <= ceiling(box[1][0]) * D
            and min(rec["ndp"][0]) >= NDPMIN * D and max(rec["dp"]) <= DPMAX * D and rec["cp"] <= CPMAX * D)


def violations(rec, box):
    """Invariants violated everywhere in the cell, as [name, element]."""
    out = []
    for k in range(N):
        if rec["J"][0][k] > JMAX * D:
            out.append(["flux", k + 1])
        if rec["cw"][0][k] > ceiling(box[1][1]) * D:
            out.append(["scaling", k + 1])
        if rec["ndp"][1][k] < NDPMIN * D:
            out.append(["pinch", k + 1])
    return out


def point(p):
    return tuple((x, x) for x in p)


def split(box, axis):
    lo, hi = box[axis]
    mid = (lo + hi) * Fr(1, 2)
    return (box[:axis] + ((lo, mid),) + box[axis + 1:], box[:axis] + ((mid, hi),) + box[axis + 1:])


# ---------- parallel refinement ----------
def refine(pool, root, job, choose, limit=20000):
    """Bisect until job() accepts every cell. Returns (tree, leaf records)."""
    nodes = {(): None}
    boxes, todo = {(): root}, [()]
    done, count = {}, 0
    while todo:
        res = pool.map(job, [boxes[i] for i in todo], chunksize=2)
        nxt = []
        for i, r in zip(todo, res):
            if r[0]:
                done[i] = r[1]
                count += 1
                continue
            ax = choose(boxes[i], r[1])
            nodes[i] = ax
            for s, b in enumerate(split(boxes[i], ax)):
                boxes[i + (s,)] = b
                nxt.append(i + (s,))
        todo = nxt
        if count + len(todo) > limit:
            raise Infeasible("cell limit")
    leaves = []

    def build(i):
        if i in done:
            leaves.append(done[i])
            return len(leaves) - 1
        return [nodes[i], build(i + (0,)), build(i + (1,))]
    return build(()), leaves


def widest(weights):
    def choose(box, _):
        w = [(hi - lo) * c for (lo, hi), c in zip(box, weights)]
        return w.index(max(w))
    return choose


AXIS_WEIGHT = widest((Fr(33, 20), Fr(3, 4), Fr(65)))
WIDTH_CAP = Fr(6, 5)      # bar, widest feed-pressure bracket allowed in a cell
SEC_CAP = Fr(2066, 1000)    # target for the staged design with booster


def box_job(box):
    recs = []
    try:
        for d in (UNIFORM, STAGED_BOOST):
            r = certify(box, d)[0]
            if not is_safe(r, box) or r["P"][1] - r["P"][0] > WIDTH_CAP * D:
                return False, None
            recs.append(r)
    except Infeasible:
        return False, None
    if recs[1]["sec"][1] > SEC_CAP * D:
        return False, None
    return True, recs


# ---------- certificate 2: rays ----------
RAYS = {
    "salinity": (COLD, (Fr(42), Fr(22), Fr(3, 50))),
    "temperature": ((Fr(399, 10), Fr(25), Fr(3, 50)), (Fr(399, 10), Fr(31), Fr(3, 50))),
    "combined": (NOMINAL, (Fr(42), Fr(19), Fr(1, 10))),
    "px_mixing": ((Fr(399, 10), Fr(22), Fr(1, 50)), (Fr(399, 10), Fr(22), Fr(4, 25))),
}


def ray_box(name, t):
    a, b = RAYS[name]
    out = []
    for x, y in zip(a, b):
        u, v = x + (y - x) * t[0], x + (y - x) * t[1]
        out.append((min(u, v), max(u, v)))
    return tuple(out)


def ray_job(arg):
    name, want, t = arg
    box = ray_box(name, t)
    try:
        r = certify(box, UNIFORM)[0]
    except Infeasible:
        return False, None
    if want == "safe":
        return is_safe(r, box), r
    v = violations(r, box)
    if v:
        r["violation"] = v[-1]
    return bool(v), r


class RayJob:
    def __init__(self, name, want):
        self.name, self.want = name, want

    def __call__(self, box):
        return ray_job((self.name, self.want, box[0]))


def cliff(name):
    """Bracket of the verdict change on the grid i/8192, three ticks off each side."""
    lo, hi = 0, 8192
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ray_job((name, "safe", (Fr(mid, 8192),) * 2))[0]:
            lo = mid
        else:
            hi = mid
    return Fr(lo - 3, 8192), Fr(hi + 3, 8192)


# ---------- certificate 1: the average-element calculator ----------
def textbook(p, design, rec):
    s, t, e = p
    e = e * (1 - LEAK)
    qb = (1 - rec) * QF
    m = Fr(s * (QF - e * qb), 1 - e)          # upper bound: no salt passage
    j = rec * QF * Fr(1000, N * AREA)
    qa = (QF + qb) * Fr(1, 2)
    beta = up(1 + Fr(j, transfer(t) * power78(qa)[0]) + Fr(1, 1 << 30))
    cw = up(beta * m * Fr(1, qa))
    ndp = down(Fr(j, sum(design[0]) * Fr(1, N) * temp_factor(t)[1]) - Fr(1, 1 << 30))
    exit_cw = up(beta * m / qb)
    peak_drop = up(KAPPA * QF ** 2)
    cp = up(BRATIO * cw / (ndp + BRATIO))
    return {"J": str(j), "beta": str(beta), "cw": str(cw), "ndp": str(ndp),
            "cw_exit": str(exit_cw), "dp": str(peak_drop), "cp": str(cp), "verdict": "safe"}


# ---------- certificate 4: floors ----------
AMAX = Fr(9, 5)
GROUPS = ((2, 3), (4, 5), (6, 8))    # elements preceded by the boosts of a group
CAP = Fr(16)


class Floor:
    def __init__(self, p, rec=R45):
        s, t, e = p
        self.e = e * (1 - LEAK)
        self.s = s
        self.qb = (1 - rec) * QF
        self.qp = rec * QF
        self.a = up(AMAX * temp_factor(t)[1], 1 << 40)
        self.al, self.kf = osmotic(t), transfer(t)
        self.loss = up(AREA * BRATIO * self.a * ceiling(t) * Fr(1, 1000), 1 << 40)
        self.m1 = down(Fr(s * (QF - self.e * self.qb) - self.e * N * self.loss, 1 - self.e), 1 << 40)
        self.qmax = AREA * JMAX * Fr(1, 1000)
        self.qmin = [max(self.qb, QF - k * self.qmax) for k in range(N + 1)]
        self.qx = (1 - LEAK) * self.qb
        self.hp = (self.qp + LEAK * self.qb) * Fr(1, ETA_P)
        self.fixed = PINT * QF * Fr(1, ETA_I) - self.hp * PINT
        self.xc = self.qb * PLP - ETA_PX * self.qx * PINT

    def path(self, p1, lift, guess=None, exact=True):
        q, p, out = QF, p1, []
        for k in range(N):
            for (first, _), b in zip(GROUPS, lift):
                if first == k + 1:
                    p = p + b
            m = self.m1 - k * self.loss
            g = guess[k] if guess else q - Fr(1, 2)
            try:
                qn = step(q, p, self.a, self.al, m, self.kf, True, g, exact)
            except Infeasible:
                qn = q - Fr(1, D)
                if residual(q, qn, p, self.a, self.al, m, self.kf, True) < 0:
                    raise
            qn = max(qn, down(q - self.qmax))
            if qn <= 4:
                raise Infeasible("floor trajectory")
            p = up(p - KAPPA * ((q + qn) * Fr(1, 2)) ** 2, 1 << 40)
            out.append(qn)
            q = qn
        return out

    def pressure(self, lift, p0=Fr(55)):
        """A grid pressure proved insufficient for the recovery."""
        last = [None]

        def miss(p):
            last[0] = self.path(p, lift, last[0], False)
            return last[0][-1] - self.qb
        p = down(root_pressure(miss, p0, Fr(1, 1 << 16)) - Fr(1, 1 << 12))
        g = self.path(p, lift, last[0])
        if g[-1] <= self.qb:
            raise Infeasible("floor pressure")
        return p, g

    def cost(self, p1, lo, hi, path=None):
        """Lower bound on SEC for pressure >= p1 and flows no smaller than path."""
        q = self.qmin
        if path is not None:
            q = [QF] + [max(x, y) for x, y in zip(path[:-1], q[1:])] + [self.qb]
        drop = sum(KAPPA * ((x + y) * Fr(1, 2)) ** 2 for x, y in zip(q, q[1:]))
        x = (self.qx - ETA_PX * self.qb) * p1 - ETA_PX * self.qb * (sum(hi) - drop) + self.xc
        w = self.fixed + self.hp * p1 + max(x, Fr(0)) * Fr(1, ETA_B)
        w += sum(b * q[last - 1] for b, (_, last) in zip(lo, GROUPS)) * Fr(1, ETA_S)
        return w * Fr(1, 36 * self.qp)

    def linear_cost(self, pbar, lo):
        w = self.fixed + self.hp * pbar
        for b, (_, last) in zip(lo, GROUPS):
            w += b * (self.qmin[last - 1] * Fr(1, ETA_S) - self.hp)
        return w * Fr(1, 36 * self.qp)

    def analytic(self):
        """Osmotic work integral + polarization + resistance + friction + LP dual."""
        ln = down(-ln_lower(self.qb * Fr(1, QF)))
        while exp_pair(ln)[1] > Fr(QF, self.qb):
            ln -= Fr(1, D)
        y2 = Fr(self.qmax, self.qb + self.qmax * Fr(1, 2)) ** 2
        ysum = Fr(ln, 1 + Fr(y2, 12 * (1 - y2 * Fr(1, 4))))
        k = power78(self.qb)[1]
        # x_k = J_k/k(Qa_k) >= y_k * g because Qa/k(Qa) increases with Qa
        g = Fr(1000 * self.qb, AREA * self.kf * k)
        beta = down(exp_pair(g * ysum * Fr(1, N))[0] - Fr(1, 1 << 30))
        mlow = self.m1 - N * self.loss
        osm = self.al * mlow * ysum
        res = Fr(1000 * self.qp ** 2, N * AREA * self.a)
        fric = sum(KAPPA * ((x + y) * Fr(1, 2)) ** 3 for x, y in zip(self.qmin, self.qmin[1:]))
        h = osm * beta + res + fric
        qa = self.qb + self.qmax * Fr(1, 2)
        pb = self.al * mlow * Fr(1, qa) + NDPMIN - KAPPA * qa * qa * Fr(1, 2)
        best = None
        for i in range(65):
            nu = Fr(i, 64 * ETA_B)
            mu = min((self.hp + nu * self.qx) * Fr(1, QF), Fr(1, ETA_S))
            if mu < nu * ETA_PX:
                continue
            w = (self.fixed + mu * h + nu * self.xc + (mu - nu * ETA_PX) * self.qb * pb) * Fr(1, 36 * self.qp)
            if best is None or w > best[0]:
                best = (w, mu, nu)
        gibbs = self.al * self.s * ln * Fr(1, self.qp * Fr(1, QF) * 36)
        return {"ln": str(ln), "beta": str(beta), "mu": str(best[1]), "nu": str(best[2]),
                "gibbs": str(down(gibbs)), "sec": str(down(best[0]))}


def ln_lower(x):
    """Lower estimate for ln x on the fixed brine fraction used here."""
    lo, hi = Fr(-3, 2), Fr(0)
    for _ in range(30):
        mid = (lo + hi) * Fr(1, 2)
        if exp_pair(mid)[1] < x:
            lo = mid
        else:
            hi = mid
    return lo


class FloorJob:
    def __init__(self, p, target, pbar):
        self.f, self.target, self.pbar = Floor(p), target, pbar

    def __call__(self, box):
        lo, hi = [b[0] for b in box], [b[1] for b in box]
        if self.f.linear_cost(self.pbar, lo) >= self.target:
            return True, 0
        try:
            p, g = self.f.pressure(hi, self.pbar - sum(hi) * Fr(3, 4))
        except Infeasible:
            return False, None
        # above p2 the crude flow bound suffices; between p and p2 flows follow g2
        miss = self.target - self.f.cost(p, lo, hi)
        p2 = up(p + max(miss, Fr(0)) * 36 * self.f.qp * Fr(1, self.f.hp) + Fr(1, 1024))
        try:
            g2 = self.f.path(p2, hi, g)
        except Infeasible:
            return False, None
        if self.f.cost(p2, lo, hi) >= self.target and self.f.cost(p, lo, hi, g2) >= self.target:
            return True, {"P": [int(p * D), int(p2 * D)], "q": ints(g), "q2": ints(g2)}
        return False, None


FLOOR_TARGET = {"nominal": Fr(377, 200), "cold_saline": Fr(1993, 1000)}


# ---------- certificate files ----------
def seal(name, body):
    doc = {"certificate": name, "constants": CONSTANTS, "body": body}
    blob = json.dumps(doc, sort_keys=True, separators=(",", ":")).encode("ascii")
    doc["sha256"] = hashlib.sha256(blob).hexdigest()
    return doc


def design_json(d):
    return {"A": [str(x) for x in d[0]], "boost": [str(x) for x in d[1]]}


def point_json(p, d, rec=R45):
    r = certify(point(p), d, rec)[0]
    return {"at": [str(x) for x in p], "design": design_json(d), "recovery": str(rec), "cell": r}


def cert1():
    cases = {}
    for label, p, design, recovery in (
            ("average", (Fr(42), Fr(31), Fr(3, 50)), UNIFORM, R48),
            ("exit_check", (Fr(38), Fr(28), Fr(1, 25)), EXIT_CASE, R45)):
        body = point_json(p, design, recovery)
        body["textbook"] = textbook(p, design, recovery)
        body["violations"] = violations(body["cell"], point(p))
        cases[label] = body
    return cases


def cert2(pool):
    rays = {}
    names = sorted(RAYS)
    for name, (ts, tu) in zip(names, pool.map(cliff, names)):
        ray = {"from": [str(x) for x in RAYS[name][0]], "to": [str(x) for x in RAYS[name][1]],
               "safe_to": str(ts), "unsafe_from": str(tu), "relative_width": str((tu-ts)/ts)}
        for want, rng in (("safe", (Fr(0), ts)), ("unsafe", (tu, Fr(1)))):
            tree, leaves = refine(pool, (rng,), RayJob(name, want), lambda b, _: 0, 3000)
            ray[want] = {"tree": tree, "cells": leaves}
        rays[name] = ray
    return {"design": design_json(UNIFORM), "recovery": str(R45), "rays": rays}


POINTS3 = {
    "uniform_nominal": (NOMINAL, UNIFORM), "uniform_cold": (COLD, UNIFORM), "uniform_hot": (HOT, UNIFORM),
    "uniform_next_grade_hot": (HOT, UNIFORM_NEXT), "uniform_booster_nominal": (NOMINAL, UNIFORM_BOOST),
    "staged_nominal": (NOMINAL, STAGED), "staged_booster_nominal": (NOMINAL, STAGED_BOOST),
    "staged_cold": (COLD, STAGED), "staged_booster_cold": (COLD, STAGED_BOOST),
    "overboost_nominal": (NOMINAL, OVERBOOST),
}


def cert3(pool):
    tree, leaves = refine(pool, BOX, box_job, AXIS_WEIGHT)
    cells = {n: [r[i] for r in leaves] for i, n in enumerate(("uniform", "staged_booster"))}
    pts = {n: point_json(p, d) for n, (p, d) in POINTS3.items()}
    raw = certify(point(NOMINAL), OVERBOOST)[1]
    pts["overboost_nominal"]["uncapped_sec"] = ints([down(raw[0]), up(raw[1])])
    ub, b = cells["uniform"], cells["staged_booster"]
    wc, wn = pts["uniform_cold"]["cell"]["sec"][0], pts["uniform_nominal"]["cell"]["sec"][0]
    hot = pts["uniform_hot"]["cell"]["J"][0][0]

    def cut(x, y):
        return str(down(1 - Fr(x, y)))
    claims = {
        "booster_worst_sec": max(r["sec"][1] for r in b),
        "uniform_worst_sec_at_least": wc,
        "worst_case_cut_booster": cut(max(r["sec"][1] for r in b), wc),
        "nominal_cut_staged": cut(pts["staged_nominal"]["cell"]["sec"][1], wn),
        "nominal_cut_booster": cut(pts["staged_booster_nominal"]["cell"]["sec"][1], wn),
        "everywhere_cut_booster": str(min(down(1 - Fr(y["sec"][1], x["sec"][0])) for x, y in zip(ub, b))),
        "uniform_lead_flux_at_least": hot,
        "booster_lead_flux_at_most": max(r["J"][1][0] for r in b),
        "booster_any_flux_at_most": max(max(r["J"][1]) for r in b),
        "lead_improvement_everywhere": min(x["J"][0][0] - y["J"][1][0] for x, y in zip(ub, b)),
    }
    return {"box": [[str(x) for x in b] for b in BOX], "recovery": str(R45), "tree": tree,
            "designs": {"uniform": design_json(UNIFORM), "staged_booster": design_json(STAGED_BOOST)},
            "cells": cells, "points": pts, "claims": claims}


def cert4(pool):
    out = {}
    for name, p, best in (("nominal", NOMINAL, BEST_NOM), ("cold_saline", COLD, BEST_COLD)):
        f = Floor(p)
        pbar, q = f.pressure([Fr(0)] * 3)
        target = FLOOR_TARGET[name]
        for j in range(3):
            if f.linear_cost(pbar, [CAP if i == j else Fr(0) for i in range(3)]) < target:
                raise Infeasible("unbounded lift tail")
        tree, leaves = refine(pool, ((Fr(0), CAP),) * 3, FloorJob(p, target, pbar), widest((1, 1, 1)), 30000)
        w = point_json(p, best)
        d = point_json(p, STAGED_BOOST)
        out[name] = {
            "at": [str(x) for x in p], "analytic": f.analytic(), "floor": str(target),
            "head": {"P": int(pbar * D), "q": ints(q)}, "tree": tree, "leaves": leaves, "best_found": w, "design": d,
            "gap_design": [str(Fr(z, D) - target) for z in d["cell"]["sec"]],
            "gap_best_found": [str(Fr(z, D) - target) for z in w["cell"]["sec"]],
            "relative_gap_design": str(Fr(d["cell"]["sec"][1], D) / target - 1),
            "relative_gap_best_found": str(Fr(w["cell"]["sec"][1], D) / target - 1),
        }
    return {"recovery": str(R45), "A_max": str(AMAX), "boost_cap": str(CAP), "groups": [list(g) for g in GROUPS], "points": out}


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    target = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "certs")
    os.makedirs(target, exist_ok=True)
    with multiprocessing.Pool(min(12, os.cpu_count() or 1)) as pool:
        for name, make in (("cert1_average_flux_blindness", lambda _: cert1()),
                           ("cert2_disturbance_cliff", cert2), ("cert3_staged_energy", cert3),
                           ("cert4_energy_floor", cert4)):
            doc = seal(name, make(pool))
            with open(os.path.join(target, name + ".json"), "w", encoding="ascii") as fh:
                fh.write(json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n")
            print(name, doc["sha256"], flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
