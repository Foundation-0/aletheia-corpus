#!/usr/bin/env python3
"""AeroCert-Q generator: exact rational enclosures for motor-out hexacopter descents.

Everything is int / fractions.Fraction.  Model (all SI):

  kinematics   phases of constant (ax, asink); z, vx, sink are exact rationals, so
               the trajectory itself has zero truncation error.
  force        Fx = m ax + rho Sx vx^2 / 2,  Fz = m (g - asink) + rho Sz Vz|Vz| / 2
               with Vz = -sink + w (climb rate through the air), N = |F|.
  inflow       lam = Vn + vi solves (lam - Vn)^2 (Vt^2 + lam^2) = (T / (2 rho A))^2
               (Glauert).  For lam >= max(0, Vn) the left side is increasing, so a
               polynomial inequality certifies each bound on lam. If it is already
               above the target at zero, the non-regenerating model clamps lam to zero.
  power        P = sum_i T_i max(lam_i, 0) / (FM eta) + Paux  (no regeneration: a
               windmilling rotor returns nothing to the bus)
  bus          V (Voc(s) - V) = R P, upper root; ds/dt = -P / (V Q)
  allocation   rotor 0 dead, T3 = gam N, T1 = T5 = (1+gam)N/4, T2 = T4 = (1-3gam)N/4.
               gam = 0 is the symmetric yaw-locked split. Asymmetric trims also exist.
  gust         w = W min(1, z / zr)  ("profile"), or any w in [0, that] ("any").

SoC is enclosed by a trapping argument per step: on the safe side
s' <= s - h P_hi / (V_lo Q) with V_lo (Voc(s') - V_lo) >= R_hi P_hi forces
SoC(t) >= s' for the entire step.  The failure side uses the reversed bounds.
"""
import hashlib
import json
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))

SPEC = {
    "g": Fr(981, 100), "A": Fr(9, 20), "FM": Fr(7, 10), "eta": Fr(17, 20),
    "Paux": Fr(150), "Q": Fr(72000), "Sx": Fr(3, 10), "Sz": Fr(1, 2),
    "zr": Fr(30), "Vmin": Fr(34), "tau": Fr(31, 600), "z0": Fr(120),
    "vx0": Fr(12), "sink0": Fr(0), "vtouch": Fr(2), "vxtouch": Fr(1),
    "atouch": Fr(981, 2000), "alpha": Fr(1, 2), "beta": Fr(1),
    "socmin": Fr(1, 10), "kq": Fr(1, 50), "kr": Fr(1, 25), "rmax": Fr(8),
    "empty": Fr(21), "dcross": Fr(33, 16),
}
VOC = ((Fr(36), Fr(30)), (Fr(40), Fr(10)))   # Voc(s) = min(a + b s)
G = SPEC["g"]
TWO_A = 2 * SPEC["A"]
EFF = SPEC["FM"] * SPEC["eta"]
WB = 18      # witness grid bits
SB = 40      # SoC grid bits

class EngineError(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise EngineError(msg)


def dn(x, bits=WB):
    x = Fr(x)
    return Fr((x.numerator << bits) // x.denominator, 1 << bits)


def up(x, bits=WB):
    x = Fr(x)
    return Fr(-((-x.numerator << bits) // x.denominator), 1 << bits)


def isqrt(n):
    need(n >= 0, "isqrt domain")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def sqrt_dn(x, bits=WB):
    x = Fr(x)
    return Fr(isqrt((x.numerator << (2 * bits)) // x.denominator), 1 << bits)


def sqrt_up(x, bits=WB):
    lo = sqrt_dn(x, bits)
    return lo if lo * lo >= x else lo + Fr(1, 1 << bits)


def imul(a, b):
    c = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(c), max(c))


def iadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def voc(s):
    return min(a + b * s for a, b in VOC)


def lam_bound(vn, vt2, y, upper):
    """Grid bound on the inflow root; inputs already rounded in the sound direction."""
    k = 24
    r = up if upper else dn
    rv = dn if upper else up
    Vn = r(vn, k).numerator * ((1 << k) // r(vn, k).denominator)
    Vt = rv(vt2, k).numerator * ((1 << k) // rv(vt2, k).denominator)
    Y = r(y, k).numerator * ((1 << k) // r(y, k).denominator)
    sh = k - WB

    def ge(i):
        L = i << sh
        return (L - Vn) ** 2 * ((Vt << k) + L * L) >= Y << (3 * k)
    lo = max(0, -((-Vn) >> sh))
    if ge(lo):
        # root is at or below the start of the admissible ray
        return Fr(lo, 1 << WB) if upper else Fr(0)
    hi = lo + (64 << WB)
    need(ge(hi), "inflow bracket")
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ge(mid):
            hi = mid
        else:
            lo = mid
    return Fr(hi if upper else lo, 1 << WB)


def fractions_of(gam):
    if gam is None:  # healthy six, three pairs
        return (Fr(1, 6),) * 3
    return ((1 + gam) / 4, (1 - 3 * gam) / 4, gam)


# ---------------------------------------------------------------- schedules
def sched_escape(gs, fine):
    """Keep forward speed, sink at 21/4 m/s, flare at speed, decelerate to touchdown."""
    n = (24, 12, 124, 128, 128, 128) if fine else (12, 12, 31, 16, 16, 8)
    vg, s0, sb, sf = Fr(21, 4), Fr(13, 16), Fr(9, 8), Fr(31, 16)
    t1, t3, t4, t5 = Fr(3), Fr(31, 4), Fr(4), Fr(3)
    used = vg * t1 / 2 + (vg + s0) / 2 * t3 + (s0 + sb) / 2 * t4 + (sb + sf) / 2 * t5
    glide = (SPEC["z0"] - used) / vg
    ax, ak = Fr(-13, 12), (sf - sb) / t5
    return [
        (t1, Fr(0), vg / t1, gs[0], n[0]),
        (glide, Fr(0), Fr(0), gs[0], n[1]),
        (t3, Fr(0), (s0 - vg) / t3, gs[1], n[2]),
        (t4, Fr(-2), (sb - s0) / t4, gs[2], n[3]),
        (Fr(2), ax, ak, gs[2], n[4]),
        (Fr(1), ax, ak, gs[2], n[5]),
    ]


def sched_baseline(fine):
    """Standard failsafe: brake to a vertical yaw-locked descent, then flare."""
    n = (96, 64, 128, 68, 128, 16) if fine else (12, 2, 29, 16, 8, 4)
    # Brake 9 m, trim in 13/4 m, flare from 7/2 to 31/16, then descend the last 3 m.
    tf = Fr(25, 8)
    zf = (Fr(7, 2) + Fr(31, 16)) / 2 * tf
    tc = (SPEC["z0"] - 9 - Fr(13, 4) - zf - 3) / Fr(7, 2)
    return [
        (Fr(6), Fr(-2), Fr(1, 2), Fr(0), n[0]),
        (Fr(1), Fr(0), Fr(1, 2), Fr(0), n[1]),
        (tc, Fr(0), Fr(0), Fr(0), n[2]),
        (tf - 1, Fr(0), Fr(-1, 2), Fr(0), n[3]),
        (Fr(1), Fr(0), Fr(-1, 2), Fr(0), n[4]),
        (Fr(48, 31), Fr(0), Fr(0), Fr(0), n[5]),
    ]


GAMS = (Fr(7, 100), Fr(1, 20), Fr(9, 100))


def make_sched(name, fine):
    if name == "baseline":
        return sched_baseline(fine)
    if name == "forward_locked":
        return sched_escape((Fr(0),) * 3, fine)
    if name == "forward_relaxed":
        return sched_escape(GAMS, fine)
    raise EngineError("schedule")


def steps(sched):
    z, vx, sk = SPEC["z0"], SPEC["vx0"], SPEC["sink0"]
    for (T, ax, ak, gam, n) in sched:
        h = T / n
        for _ in range(n):
            z1 = z - sk * h - ak * h * h / 2
            v1, k1 = vx + ax * h, sk + ak * h
            yield (h, ax, ak, gam, z, z1, min(vx, v1), max(vx, v1), min(sk, k1), max(sk, k1))
            z, vx, sk = z1, v1, k1


# ---------------------------------------------------------------- power enclosures
def power_step(st, box, upper):
    h, ax, ak, gam, z, z1, x0, x1, k0, k1 = st
    m, rho, W, mode = box["m"], box["rho"], box["W"], box["gust"]
    whi = W[1] * min(Fr(1), z / SPEC["zr"])
    wlo = Fr(0) if mode == "any" else W[0] * min(Fr(1), max(z1, Fr(0)) / SPEC["zr"])
    Vz = (wlo - k1, whi - k0)
    Vx = (x0, x1)
    dz = sorted(r * SPEC["Sz"] / 2 * v * abs(v) for r in rho for v in Vz)
    Fz = iadd(imul(m, (G - ak, G - ak)), (dz[0], dz[-1]))
    dx = (rho[0] * SPEC["Sx"] / 2 * x0 * x0, rho[1] * SPEC["Sx"] / 2 * x1 * x1)
    Fx = iadd(imul(m, (ax, ax)), dx)
    need(Fz[0] > 0, "thrust reversal")
    ax2 = Fr(0) if Fx[0] <= 0 <= Fx[1] else min(Fx[0] ** 2, Fx[1] ** 2)
    Nlo = sqrt_dn(ax2 + Fz[0] ** 2)
    Nhi = sqrt_up(max(Fx[0] ** 2, Fx[1] ** 2) + Fz[1] ** 2)
    dot = iadd(imul(Fx, Vx), imul(Fz, Vz))
    neg = imul(Fx, Vz)
    crs = iadd(imul(Fz, Vx), (-neg[1], -neg[0]))
    fr = fractions_of(gam)
    lams = []
    if upper:
        vn = dot[1] / (Nlo if dot[1] >= 0 else Nhi)
        cl = Fr(0) if crs[0] <= 0 <= crs[1] else min(abs(crs[0]), abs(crs[1]))
        vt2 = (cl / Nhi) ** 2
        N, r = Nhi, rho[0]
    else:
        vn = dot[0] / (Nhi if dot[0] >= 0 else Nlo)
        vt2 = (max(abs(crs[0]), abs(crs[1])) / Nlo) ** 2
        N, r = Nlo, rho[1]
    P = Fr(0)
    mult = (2, 2, 2 if gam is None else 1)
    for f, c in zip(fr, mult):
        if f == 0:
            lams.append(Fr(0))
            continue
        y = (f * N / (r * TWO_A)) ** 2
        lam = lam_bound(vn, vt2, y, upper)
        lams.append(lam)
        P += c * f * N * lam
    P = P / EFF + SPEC["Paux"]
    return {"h": h, "gam": gam, "Nlo": Nlo, "Nhi": Nhi, "lam": lams, "P": P, "st": st}


def vrs_ok(p, box):
    h, ax, ak, gam, z, z1, x0, x1, k0, k1 = p["st"]
    for f in fractions_of(gam):
        if f == 0:
            continue
        vh2lo = f * p["Nlo"] / (box["rho"][1] * TWO_A)
        vh2hi = f * p["Nhi"] / (box["rho"][0] * TWO_A)
        if not (k1 * k1 <= SPEC["alpha"] ** 2 * vh2lo or x0 * x0 >= SPEC["beta"] ** 2 * vh2hi):
            return False
    return True


def power_trace(name, fine, box, upper, refine=None):
    sch = make_sched(name, fine)
    if refine is not None:
        row = sch[refine]
        sch[refine] = (*row[:-1], 3 * row[-1])
    return [power_step(st, box, upper) for st in steps(sch)]


# ---------------------------------------------------------------- bus enclosures
def run_safe(tr, box, s0):
    """Certified-safe SoC lower track; None if any invariant cannot be certified."""
    R = box["R"][1]
    s, Vs, Ss = Fr(s0), [], []
    for p in tr:
        P, h = p["P"], p["h"]
        s1 = s
        for _ in range(60):
            o = voc(s1)
            d = o * o - 4 * R * P
            if d <= 0 or s1 < SPEC["socmin"]:
                return None
            V = dn((o + sqrt_dn(d, 28)) / 2)
            if 2 * V < o or V * (o - V) < R * P:
                return None
            t = dn(s - h * P / (V * SPEC["Q"]), SB)
            if s1 <= t:
                break
            s1 = t
        else:
            return None
        if V < SPEC["Vmin"] or s1 < SPEC["socmin"]:
            return None
        if max(fractions_of(p["gam"])) * p["Nhi"] >= SPEC["tau"] * box["rho"][0] * V * V:
            return None
        if p["gam"] is not None and 3 * p["gam"] * p["Nhi"] * SPEC["kq"] > SPEC["kr"] * SPEC["rmax"] ** 2:
            return None
        Vs.append(V)
        Ss.append(s1)
        s = s1
    return {"V": Vs, "s": Ss}


def cap(Vr, o):
    return Vr * (o - Vr) if 2 * Vr >= o else o * o / 4


def vreq_lo(T, rho_hi):
    return max(SPEC["Vmin"], sqrt_dn(T / (SPEC["tau"] * rho_hi)))


def run_upper(tr, box, s0, stop=None):
    """SoC upper track.  Stops at the first step certified infeasible."""
    R = box["R"][0]
    s, Vs, Ss = Fr(s0), [], []
    for i, p in enumerate(tr):
        o = voc(s)
        Vr = vreq_lo(fractions_of(p["gam"])[0] * p["Nlo"], box["rho"][1])
        if R * p["P"] > cap(Vr, o):
            return {"V": Vs, "s": Ss, "fail": i, "Vr": Vr}
        if stop is not None and i == stop:
            break
        d = o * o - 4 * R * p["P"]
        V = up((o + sqrt_up(max(d, Fr(0)), 28)) / 2)
        s = up(s - p["h"] * p["P"] / (V * SPEC["Q"]), SB)
        Vs.append(V)
        Ss.append(s)
    return {"V": Vs, "s": Ss, "fail": None, "Vr": None}


def crossing(box):
    """Cheapest state that any yaw-locked vertical soft landing must pass once sink > Dc."""
    D, rho = SPEC["dcross"], box["rho"][1]
    F = box["m"][0] * G - rho * SPEC["Sz"] / 2 * D * D
    lam = lam_bound(-D, Fr(0), (F / 4 / (rho * TWO_A)) ** 2, False)
    P = F * lam / EFF + SPEC["Paux"]
    return {"lam": lam, "P": P, "Vr": vreq_lo(F / 4, rho)}


def crossing_dead(cr, box, s):
    return box["R"][0] * cr["P"] > cap(cr["Vr"], voc(s))


# ---------------------------------------------------------------- JSON
def q(x):
    need(type(x) in (int, Fr), "inexact number reached a certificate")
    x = Fr(x)
    return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)


def qs(v):
    return [q(x) for x in v]


def digest(obj):
    body = {k: v for k, v in obj.items() if k != "sha256"}
    return hashlib.sha256(json.dumps(body, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def seal(obj):
    obj["sha256"] = digest(obj)
    return obj


def box_json(b):
    return {"m": qs(b["m"]), "R": qs(b["R"]), "rho": qs(b["rho"]), "W": qs(b["W"]), "gust": b["gust"]}


def sched_json(s):
    return [[q(T), q(ax), q(ak), q(gm), n] for T, ax, ak, gm, n in s]


def flat(tr):
    rows = []
    for p in tr:
        rows.append([q(p["Nlo"]), q(p["Nhi"])] + [q(x) for x in p["lam"]])
    return rows


def safe_json(tr, res):
    return {"w": flat(tr), "V": qs(res["V"]), "s": qs(res["s"])}


def fail_json(tr, res, hi):
    n = res["fail"] + 1
    return {"w": flat(tr[:n]), "upper": flat(hi[:n]), "V": qs(res["V"]), "s": qs(res["s"]),
            "Vr": q(res["Vr"])}


def spec_json():
    d = {k: q(v) for k, v in SPEC.items()}
    d["voc"] = [qs(p) for p in VOC]
    return d


def head(kind):
    return {"cert": kind, "spec": spec_json()}


def pt(m, R, W, rho=Fr(6, 5)):
    return {"m": (m, m), "R": (R, R), "rho": (rho, rho), "W": (W, W), "gust": "profile"}


NOM = {"m": Fr(25), "R": Fr(23, 200), "W": Fr(1), "s": Fr(1, 2)}
GUST_SOC = Fr(13, 25)     # the gust bracket starts here so that the gust, not the flare, binds


# ---------------------------------------------------------------- certificate 1
def cert1():
    s0 = Fr(3, 8)
    box = pt(NOM["m"], NOM["R"], NOM["W"])
    zero, z, vx = Fr(0), SPEC["z0"], SPEC["vx0"]
    level = power_step((zero, zero, zero, None, z, z, vx, vx, zero, zero), box, True)
    initial = run_safe([level], box, s0)
    need(initial is not None, "healthy incoming flight")
    # Separate stationary stress test at the same altitude and gust.
    hover = power_step((zero, zero, zero, zero, z, z, zero, zero, zero, zero), box, False)
    stress_R = Fr(3, 20)
    disc = voc(s0) ** 2 - 4 * stress_R * hover["P"]
    need(disc < 0, "negative discriminant")
    lo = power_trace("baseline", True, box, False)
    hi = power_trace("baseline", True, box, True)
    need(all(vrs_ok(p, box) for p in hi), "baseline VRS")
    up_run = run_upper(lo, box, s0)
    need(up_run["fail"] is not None, "cert1 needs a tracked failure")
    cr = crossing(box)
    pnr = None
    for i, s in enumerate(up_run["s"]):
        st = lo[i]["st"]
        if min(st[8], st[9]) >= SPEC["dcross"] and st[6] == 0 and crossing_dead(cr, box, s):
            pnr = i
            break
    need(pnr is not None, "no point of no return")
    # longest certified-safe prefix of the same tracked descent
    k = up_run["fail"]
    while k and run_safe(hi[:k], box, s0) is None:
        k -= 1
    need(k > pnr, "invariants should still hold at the point of no return")
    pre = run_safe(hi[:k], box, s0)
    # textbook calculation: no sag
    m, rho = NOM["m"], Fr(6, 5)
    W = m * G
    surplus = 4 * SPEC["tau"] * rho * voc(s0) ** 2 / W - 1
    vh = sqrt_up(W / 4 / (rho * TWO_A))
    Pst = W * vh / EFF + SPEC["Paux"]
    used = Pst / voc(s0) * (SPEC["z0"] / Fr(7, 2)) / SPEC["Q"]
    esc = power_trace("forward_relaxed", False, box, True)
    need(all(vrs_ok(p, box) for p in esc), "escape VRS")
    er = run_safe(esc, box, s0)
    need(er is not None, "escape must survive the cert1 mission")
    c = head("static_blindness")
    c.update({
        "s0": q(s0), "box": box_json(box),
        "healthy": {"allocation": ["1/6"] * 6, "w": flat([level])[0], "V": q(initial["V"][0])},
        "locked_hover": {"R": q(stress_R), "w": flat([hover])[0], "disc_upper": q(disc)},
        "sched_baseline": sched_json(make_sched("baseline", True)),
        "sched_escape": sched_json(make_sched("forward_relaxed", False)),
        "textbook": {"surplus": q(surplus), "vh": q(vh), "power": q(Pst), "soc_end": q(s0 - used)},
        "safe_prefix": safe_json(hi[:k], pre), "prefix_steps": k,
        "failure": fail_json(lo, up_run, hi),
        "pnr": {"step": pnr, "lam": q(cr["lam"]), "Vr": q(cr["Vr"]), "z": q(lo[pnr]["st"][5])},
        "z_fail": q(lo[up_run["fail"]]["st"][4]),
        "escape": safe_json(esc, er),
    })
    return seal(c)


# ---------------------------------------------------------------- certificate 2
def bisect_grid(lo, hi, grid, ok):
    """ok(lo) True, ok(hi) False on an integer grid; returns adjacent (safe, not safe)."""
    a, b = int(lo * grid), int(hi * grid)
    step = 1 if b > a else -1
    need(ok(Fr(a, grid)), "bisect safe end")
    while abs(b - a) > 1:
        mid = a + step * (abs(b - a) // 2)
        if ok(Fr(mid, grid)):
            a = mid
        else:
            b = mid
    return Fr(a, grid)


def bracket(name, par):
    base = dict(NOM)
    if par == "W":
        base["s"] = GUST_SOC

    def boxof(v):
        d = dict(base)
        d[par] = v
        return pt(d["m"], d["R"], d["W"]), d["s"]
    cache = {}

    def tr(v, upper):
        b, _ = boxof(v)
        key = (b["m"], b["W"], upper)
        if key not in cache:
            refine = {("forward_relaxed", "m"): 3, ("baseline", "W"): 2}.get((name, par))
            cache[key] = power_trace(name, True, b, upper, refine)
        return cache[key]

    def safe(v):
        b, s = boxof(v)
        t = tr(v, True)
        if not all(vrs_ok(p, b) for p in t):
            return None
        return run_safe(t, b, s)

    def fails(v):
        b, s = boxof(v)
        r = run_upper(tr(v, False), b, s)
        return r if r["fail"] is not None else None
    rng = {"R": (Fr(6, 100), Fr(20, 100), 1 << 15), "s": (Fr(9, 10), Fr(15, 100), 1 << 13),
           "m": (Fr(23), Fr(34), 1 << 10), "W": (Fr(0), Fr(14), 1 << 8)}[par]
    vs = bisect_grid(rng[0], rng[1], rng[2], lambda v: safe(v) is not None)
    vf = bisect_grid(rng[1], vs, rng[2], lambda v: fails(v) is not None)
    bs, s = boxof(vs)
    bf, sf = boxof(vf)
    rs, rf = safe(vs), fails(vf)
    ref = max(vs, vf)
    width = abs(vf - vs) / (ref - (SPEC["empty"] if par == "m" else 0))
    need(0 < width <= Fr(1, 256), "cliff width")
    return {"controller": name, "param": par, "safe_value": q(vs), "fail_value": q(vf),
            "rel_width": q(width), "z_fail": q(tr(vf, False)[rf["fail"]]["st"][4]), "safe": safe_json(tr(vs, True), rs),
            "fail": fail_json(tr(vf, False), rf, tr(vf, True))}


BRACKETS = [(n, p) for p in ("R", "s", "m") for n in ("baseline", "forward_locked", "forward_relaxed")] \
    + [("baseline", "W")]


def bracket_job(a):
    return bracket(*a)


def cert2(pool):
    c = head("survival_cliff")
    c["nominal"] = {k: q(v) for k, v in NOM.items()}
    c["schedules"] = {n: sched_json(make_sched(n, True)) for n in ("baseline", "forward_locked", "forward_relaxed")}
    c["brackets"] = pool.map(bracket_job, BRACKETS, 1)
    # yaw relaxation is barred from the vertical 7/2 m/s descent by the per-rotor VRS guard
    N = up(NOM["m"] * G)
    c["vrs_exclusion"] = {"gam": q(GAMS[2]), "sink": "7/2", "Nhi": q(N),
                          "vh2_opposite": q(GAMS[2] * N / (Fr(6, 5) * TWO_A))}
    return seal(c)


# ---------------------------------------------------------------- certificate 3
M_EDGES = [Fr(24) + Fr(i, 4) for i in range(9)]
R_EDGES = [Fr(105, 1000) + Fr(i, 400) for i in range(9)]
D_EDGES = [Fr(117, 100), Fr(237, 200), Fr(6, 5)]
W_EDGES = [Fr(0), Fr(1), Fr(2)]
SG = 2048


def grid_search(good, bad, ok):
    """ok(good) True; returns the last grid SoC on the good side next to a non-ok one."""
    need(ok(Fr(good, SG)), "grid search start")
    while abs(good - bad) > 1:
        mid = (good + bad) // 2
        if ok(Fr(mid, SG)):
            good = mid
        else:
            bad = mid
    return Fr(good, SG)


def baseline_dead(lo, cr, box, s0):
    r = run_upper_forced(lo, box, s0)
    return r if crossing_dead(cr, box, r["s"][-1]) else None


def block_job(idx):
    i, d, k = idx
    box = {"m": (M_EDGES[i], M_EDGES[i + 1]), "R": None, "rho": (D_EDGES[d], D_EDGES[d + 1]),
           "W": (W_EDGES[k], W_EDGES[k + 1]), "gust": "any"}
    tr = power_trace("forward_relaxed", False, box, True)
    need(all(vrs_ok(p, box) for p in tr), "cell VRS")
    n = sum(s[4] for s in sched_baseline(False)[:3])
    lo = power_trace("baseline", False, box, False)[:n]
    cr = crossing(box)
    cells = []
    for j in range(len(R_EDGES) - 1):
        R = (R_EDGES[j], R_EDGES[j + 1])
        be = bn = dict(box, R=R)
        se = grid_search(SG, 200, lambda s: run_safe(tr, be, s) is not None)
        sb = grid_search(210, SG, lambda s: baseline_dead(lo, cr, bn, s) is not None)
        er, rb = run_safe(tr, be, se), baseline_dead(lo, cr, bn, sb)
        cells.append({"j": j, "soc_escape": q(se), "soc_baseline_fails": q(sb),
                      "eV": qs(er["V"]), "es": qs(er["s"]), "bV": qs(rb["V"]), "bs": qs(rb["s"])})
    return {"idx": [i, d, k], "escape_w": flat(tr), "baseline_w": flat(lo),
            "lam": q(cr["lam"]), "Vr": q(cr["Vr"]), "cells": cells}


def run_upper_forced(tr, box, s0):
    """Upper SoC track continued past a tracked saturation (hypothetical, sound either way)."""
    R, s, Vs, Ss = box["R"][0], Fr(s0), [], []
    for p in tr:
        o = voc(s)
        V = up((o + sqrt_up(max(o * o - 4 * R * p["P"], Fr(0)), 28)) / 2)
        s = up(s - p["h"] * p["P"] / (V * SPEC["Q"]), SB)
        Vs.append(V)
        Ss.append(s)
    return {"V": Vs, "s": Ss}


def cert3(pool):
    c = head("escape_envelope")
    ids = [(i, d, k) for i in range(len(M_EDGES) - 1) for d in range(2) for k in range(2)]
    blocks = pool.map(block_job, ids, 1)
    cells = [x for b in blocks for x in b["cells"]]
    red = [Fr(x["soc_baseline_fails"]) - Fr(x["soc_escape"]) for x in cells]
    rel = [r / Fr(x["soc_baseline_fails"]) for r, x in zip(red, cells)]
    c.update({
        "m_edges": qs(M_EDGES), "R_edges": qs(R_EDGES), "W_edges": qs(W_EDGES), "rho_edges": qs(D_EDGES),
        "sched_escape": sched_json(make_sched("forward_relaxed", False)),
        "sched_baseline": sched_json(make_sched("baseline", False)),
        "blocks": blocks, "cell_count": len(cells),
        "min_reduction": q(min(red)), "max_reduction": q(max(red)),
        "min_relative_reduction": q(min(rel)), "max_relative_reduction": q(max(rel)),
        "box_escape_soc": q(max(Fr(x["soc_escape"]) for x in cells)),
        "box_baseline_soc": q(max(Fr(x["soc_baseline_fails"]) for x in cells)),
    })
    need(min(red) > 0, "every cell must improve")
    return seal(c)


# ---------------------------------------------------------------- certificate 4
def tangent(x0, u):
    """Axial support to y L at L = x0 - u, y = L (L + 2u)."""
    s = (3 * x0 * x0 - u * u) / (2 * x0) - u
    b = -(x0 * x0 - u * u) ** 2 / (2 * x0)
    return s, b


def dual_floor(F, rho, u, xa, xb, xc):
    ta, tb, tc = tangent(xa, u), tangent(xb, u), tangent(xc, u)
    if min(ta[0], tb[0], tc[0]) < 23 * u / 4 or ta[0] - 3 * tb[0] + 2 * tc[0] < 0:
        return None
    return (ta[0] + tb[0]) * F / 2 + rho * TWO_A * (2 * ta[1] + 2 * tb[1] + tc[1])


def cert4(c2, c3):
    m, rho = NOM["m"], Fr(6, 5)
    u = Fr(161, 144)
    F = m * (G - SPEC["atouch"]) - rho * SPEC["Sz"] / 2 * SPEC["vtouch"] ** 2
    # multipliers from the primal optimum, then nudged into the dual cone
    best = None
    for i in range(60, 160, 4):
        gm = Fr(i, 1000)
        xs = []
        for f in fractions_of(gm):
            xs.append(up(sqrt_up(f * F / (rho * TWO_A) + u * u), 10))
        for bump in range(0, 200):
            v = dual_floor(F, rho, u, xs[0], xs[1], xs[2] + Fr(bump, 256))
            if v is not None:
                if best is None or v > best[0]:
                    best = (v, xs[0], xs[1], xs[2] + Fr(bump, 256))
                break
    need(best is not None, "dual")
    Paero, xa, xb, xc = best
    Pel = Paero / EFF + SPEC["Paux"]
    Vr = vreq_lo(F / 4, rho)
    o = voc(NOM["s"])
    Rmpt = o * o / (4 * Pel)
    Rceil = cap(Vr, o) / Pel
    Voc_floor = Vr + NOM["R"] * Pel / Vr
    need(2 * Vr >= o, "brownout branch")
    # invert the concave Voc curve: s >= max over pieces
    s_floor = max((Voc_floor - a) / b for a, b in VOC)
    br = {(b["controller"], b["param"]): b for b in c2["brackets"]}
    Rc = Fr(br[("forward_relaxed", "R")]["safe_value"])
    Sc = Fr(br[("forward_relaxed", "s")]["safe_value"])
    Rb = Fr(br[("baseline", "R")]["fail_value"])
    # hover allocation: normalised F = 4, locked power = 4 exactly
    sa, sb = Fr(272, 256), Fr(210, 256)
    sc = (3 * sb - sa) / 2
    hov_lo = 3 * (sa + sb) - (2 * sa ** 3 + 2 * sb ** 3 + sc ** 3) / 2
    gh = Fr(11, 100)
    fr = [4 * f for f in fractions_of(gh)]
    rt = [sqrt_up(f) for f in fr]
    hov_hi = 2 * fr[0] * rt[0] + 2 * fr[1] * rt[1] + fr[2] * rt[2]
    c = head("physical_obstruction")
    c.update({
        "m": q(m), "rho": q(rho), "s0": q(NOM["s"]), "R": q(NOM["R"]), "u": q(u), "F": q(F),
        "x": qs((xa, xb, xc)), "P_aero_floor": q(Paero), "P_elec_floor": q(Pel), "Vr": q(Vr),
        "R_max_power_transfer": q(Rmpt), "R_ceiling": q(Rceil),
        "Voc_floor": q(Voc_floor), "soc_floor": q(s_floor),
        "R_controller": q(Rc), "R_baseline_fails": q(Rb), "soc_controller": q(Sc),
        "R_ratio": q(Rc / Rceil), "R_ratio_baseline": q(Rb / Rceil), "soc_gap": q(Sc - s_floor),
        "cert2_sha256": c2["sha256"], "cert3_sha256": c3["sha256"],
        "R_ratio_box": q(R_EDGES[-1] / Rceil),
        "hover_dual": qs((sa, sb, sc)), "hover_lower": q(hov_lo),
        "hover_gam": q(gh), "hover_roots": qs(rt), "hover_upper": q(hov_hi),
        "allocation": {"locked": qs(alloc(Fr(0))), "relaxed": qs(alloc(gh))},
    })
    return seal(c)


def alloc(gam):
    a, b, c = fractions_of(gam)
    return [Fr(0), a, b, c, b, a]


NAMES = ("cert1_static_blindness", "cert2_survival_cliff", "cert3_escape_envelope", "cert4_obstruction")


def dump(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n"


def build_all():
    import multiprocessing
    with multiprocessing.get_context("fork").Pool(min(8, os.cpu_count() or 1)) as pool:
        r1 = pool.apply_async(cert1)
        c2 = cert2(pool)
        c3 = cert3(pool)
        c1 = r1.get()
    return dict(zip(NAMES, (c1, c2, c3, cert4(c2, c3))))


def main():
    out = os.path.join(HERE, "certs")
    if len(sys.argv) > 2 and sys.argv[1] == "--out":
        out = sys.argv[2]
    os.makedirs(out, exist_ok=True)
    for name, obj in build_all().items():
        with open(os.path.join(out, name + ".json"), "w", encoding="ascii") as fh:
            fh.write(dump(obj))
        print(name, obj["sha256"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
