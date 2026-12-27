#!/usr/bin/env python3
"""Independent AeroCert-Q verifier.  int / Fraction only; imports nothing from the generator.

Certificates carry witnesses (force-norm brackets, inflow bounds, bus voltages, SoC
track).  Every witness is re-checked here by an exact polynomial inequality, with the
interval data recomputed from the schedule and the uncertainty box:

  norm        lo^2 <= |F|^2 <= hi^2
  inflow      root of (L - Vn)^2 (Vt^2 + L^2) = y^2 on L >= max(0, Vn); left side increasing
  bus         {V : V (Voc - V) >= R P} is the interval between the two equilibria
  SoC         ds/dt = -P / (V Q), trapping argument on each step
"""
import hashlib
import json
import os
import re
import sys
from fractions import Fraction
from itertools import product

Z, ONE = Fraction(0), Fraction(1)

# Physical contract.  A certificate about any other aircraft is rejected.
CONTRACT = {
    "g": "981/100", "A": "9/20", "FM": "7/10", "eta": "17/20", "Paux": "150", "Q": "72000",
    "Sx": "3/10", "Sz": "1/2", "zr": "30", "Vmin": "34", "tau": "31/600", "z0": "120",
    "vx0": "12", "sink0": "0", "vtouch": "2", "vxtouch": "1", "atouch": "981/2000",
    "alpha": "1/2", "beta": "1", "socmin": "1/10", "kq": "1/50", "kr": "1/25", "rmax": "8",
    "empty": "21", "dcross": "33/16", "voc": [["36", "30"], ["40", "10"]],
}
g, A, Paux, Qc = Fraction(981, 100), Fraction(9, 20), Fraction(150), Fraction(72000)
eff = Fraction(119, 200)
Sx2, Sz2 = Fraction(3, 20), Fraction(1, 4)
zr, Vmin, tau = Fraction(30), Fraction(34), Fraction(31, 600)
socmin, vtouch, vxtouch, atouch = Fraction(1, 10), Fraction(2), Fraction(1), Fraction(981, 2000)
dcross, empty = Fraction(33, 16), Fraction(21)
disk = 2 * A
NOMINAL = {"m": Fraction(25), "R": Fraction(23, 200), "W": ONE, "s": Fraction(1, 2)}
GUST_SOC = Fraction(13, 25)
RHO_NOM = Fraction(6, 5)
# Baseline failsafe phases (T, ax, asink); it is fixed so that it cannot be weakened.
_tf = Fraction(25, 8)
_zf = Fraction(87, 32) * _tf
BASE_PHASES = [(Fraction(6), Fraction(-2), Fraction(1, 2)), (ONE, Z, Fraction(1, 2)),
               ((Fraction(120) - 9 - Fraction(13, 4) - _zf - 3) * 2 / 7, Z, Z),
               (_tf - 1, Z, Fraction(-1, 2)), (ONE, Z, Fraction(-1, 2)),
               (Fraction(48, 31), Z, Z)]
BOX = {"m": (Fraction(24), Fraction(26)), "R": (Fraction(21, 200), Fraction(1, 8)),
       "rho": (Fraction(117, 100), Fraction(6, 5)), "W": (Z, Fraction(2))}
WANT_BRACKETS = [("baseline", "R"), ("forward_locked", "R"), ("forward_relaxed", "R"),
                 ("baseline", "s"), ("forward_locked", "s"), ("forward_relaxed", "s"),
                 ("baseline", "m"), ("forward_locked", "m"), ("forward_relaxed", "m"),
                 ("baseline", "W")]
FILES = {"cert1_static_blindness": "static_blindness", "cert2_survival_cliff": "survival_cliff",
         "cert3_escape_envelope": "escape_envelope", "cert4_obstruction": "physical_obstruction"}

PINS = {
    "cert1_static_blindness": "d8002b98790565c9b2edbe9b545cb78469e8b4a8666e8baf3b9c53914fad879d",
    "cert2_survival_cliff": "8820b006f2785ae9c244f1d15dd2b52acc3ae926515da8eab218b58898308a4d",
    "cert3_escape_envelope": "cecbf61ecf0e822403f68cc1b8742c6cf51b75a6ea2a8bf2dff0e3eea73ee080",
    "cert4_obstruction": "3c6b225d0bfaad53ff08fca9272598630a17ee0830609b3d6b820bbd5af6aca7",
}


class Reject(Exception):
    def __init__(self, code, detail=""):
        Exception.__init__(self, code + (": " + str(detail) if detail != "" else ""))
        self.code = code


CHECKS = 0


def chk(cond, code, detail=""):
    global CHECKS
    CHECKS += 1
    if cond is not True:
        raise Reject(code, detail)


RAT = re.compile(r"(0|-?[1-9][0-9]*)(/[1-9][0-9]*)?\Z")


def rat(x):
    chk(isinstance(x, str) and len(x) <= 256 and RAT.match(x) is not None, "FORMAT", repr(x)[:40])
    v = Fraction(x)
    chk(str(v) == x, "FORMAT", "not in lowest terms")
    return v


def rats(v, n=None):
    chk(isinstance(v, list) and (n is None or len(v) == n), "SHAPE")
    return [rat(x) for x in v]


def keys(obj, names):
    chk(isinstance(obj, dict) and sorted(obj) == sorted(names), "SHAPE", "keys")


def body_digest(obj):
    b = dict(obj)
    b.pop("sha256", None)
    return hashlib.sha256(json.dumps(b, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def open_voltage(s):
    return min(36 + 30 * s, 40 + 10 * s)


def split(gam):
    """Per-rotor thrust fractions, rotor 0 failed; exact moment balance is checked."""
    if gam is None:
        return check_alloc([ONE / 6] * 6, None)
    a, b = (1 + gam) / 4, (1 - 3 * gam) / 4
    return check_alloc([Z, a, b, gam, b, a], gam)


COS2 = (2, 1, -1, -2, -1, 1)      # 2 cos(60 k)
SINR = (0, 1, 1, 0, -1, -1)       # (2 / sqrt 3) sin(60 k)
YAW = (1, -1, 1, -1, 1, -1)       # alternating spin direction


def check_alloc(T, gam):
    chk(len(T) == 6, "ALLOC", "rotor count")
    chk(min(T) >= 0, "ALLOC", "negative thrust")
    chk(sum(T) == 1, "ALLOC", "lift")
    chk(sum(c * t for c, t in zip(COS2, T)) == 0, "ALLOC", "pitch")
    chk(sum(c * t for c, t in zip(SINR, T)) == 0, "ALLOC", "roll")
    yaw = sum(c * t for c, t in zip(YAW, T))
    if gam is None:
        chk(yaw == 0 and all(6 * t == 1 for t in T), "ALLOC", "healthy trim")
        return T
    chk(T[0] == 0, "ALLOC", "failed rotor loaded")
    chk(yaw == -3 * gam and T[3] == gam, "ALLOC", "yaw")
    chk(T[2] > 0 and T[4] > 0, "ALLOC", "trim must be interior")
    return T


def mul(a, b):
    c = [x * y for x in a for y in b]
    return min(c), max(c)


# ------------------------------------------------------------------ schedules
def read_sched(js, kind):
    """Expand phases to steps; exact kinematics, touchdown contract, controller class."""
    chk(isinstance(js, list) and len(js) > 0, "SHAPE")
    z, vx, sk = Fraction(120), Fraction(12), Z
    out, phases = [], []
    last = None
    for row in js:
        chk(isinstance(row, list) and len(row) == 5, "SHAPE")
        T, ax, ak, gam = (rat(x) for x in row[:4])
        n = row[4]
        chk(type(n) is int and 1 <= n <= 4096, "SHAPE", "step count")
        chk(T > 0, "SCHED", "phase length")
        chk(0 <= gam <= Fraction(1, 8), "SCHED", "yaw fraction")
        chk(abs(ax) <= Fraction(5, 2) and abs(ak) <= 2, "SCHED", "acceleration limit")
        split(gam)
        phases.append((T, ax, ak, gam))
        h = T / n
        for _ in range(n):
            z1, v1, k1 = z - sk * h - ak * h * h / 2, vx + ax * h, sk + ak * h
            chk(z > 0 and z1 >= 0, "TOUCHDOWN", "premature contact")
            chk(sk >= 0 and k1 >= 0 and vx >= 0 and v1 >= 0, "SCHED", "sign")
            out.append((h, ax, ak, gam, z, z1, (min(vx, v1), max(vx, v1)), (min(sk, k1), max(sk, k1))))
            z, vx, sk = z1, v1, k1
        last = ak
    chk(z == 0, "TOUCHDOWN", "altitude")
    chk(sk <= vtouch, "TOUCHDOWN", "sink rate")
    chk(vx <= vxtouch, "TOUCHDOWN", "ground speed")
    chk(last <= atouch, "TOUCHDOWN", "residual sink acceleration")
    if kind == "baseline":
        chk([p[:3] for p in phases] == BASE_PHASES, "SCHED", "baseline contract")
        chk(all(p[3] == 0 for p in phases), "SCHED", "baseline must be yaw locked")
    elif kind == "forward_locked":
        chk(all(p[3] == 0 for p in phases), "SCHED", "locked controller must have gam 0")
    else:
        chk(all(p[3] > 0 for p in phases), "SCHED", "relaxed controller must use rotor 3")
    return out, phases


# ------------------------------------------------------------------ per-step physics
def step_state(st, m, rho, W, gust):
    h, ax, ak, gam, z, z1, vx, sk = st
    wtop = W[1] * min(ONE, z / zr)
    wbot = Z if gust == "any" else W[0] * min(ONE, z1 / zr)
    vz = (wbot - sk[1], wtop - sk[0])
    drag = [r * Sz2 * v * abs(v) for r in rho for v in vz]
    acc = mul(m, (g - ak, g - ak))
    fz = (acc[0] + min(drag), acc[1] + max(drag))
    ma = mul(m, (ax, ax))
    fx = (ma[0] + rho[0] * Sx2 * vx[0] ** 2, ma[1] + rho[1] * Sx2 * vx[1] ** 2)
    chk(fz[0] > 0, "PHYS", "thrust reversal")
    lo2 = (Z if fx[0] <= 0 <= fx[1] else min(fx[0] ** 2, fx[1] ** 2)) + fz[0] ** 2
    hi2 = max(fx[0] ** 2, fx[1] ** 2) + fz[1] ** 2
    a, b = mul(fx, vx), mul(fz, vz)
    dot = (a[0] + b[0], a[1] + b[1])
    c, d = mul(fz, vx), mul(fx, vz)
    cross = (c[0] - d[1], c[1] - d[0])
    return lo2, hi2, dot, cross


def check_power(st, row, m, rho, W, gust, upper):
    """Validate one witness row and return a sound electrical power bound."""
    w = rats(row, 5)
    lo2, hi2, dot, cross = step_state(st, m, rho, W, gust)
    nlo, nhi = w[0], w[1]
    chk(nlo > 0 and nlo * nlo <= lo2, "SQRT", "lower norm bracket")
    chk(nhi > 0 and nhi * nhi >= hi2, "SQRT", "upper norm bracket")
    T = split(st[3])
    if upper:
        vn = dot[1] / (nlo if dot[1] >= 0 else nhi)
        ct = Z if cross[0] <= 0 <= cross[1] else min(abs(cross[0]), abs(cross[1]))
        vt2 = (ct / nhi) ** 2
        N, r = nhi, rho[0]
    else:
        vn = dot[0] / (nhi if dot[0] >= 0 else nlo)
        vt2 = (max(abs(cross[0]), abs(cross[1])) / nlo) ** 2
        N, r = nlo, rho[1]
    shaft = Z
    for idx, lam in ((1, w[2]), (2, w[3]), (3, w[4])):
        if T[idx] == 0:
            chk(lam == 0, "INFLOW", "stopped rotor")
            continue
        y2 = (T[idx] * N / (r * disk)) ** 2
        chk(lam >= 0, "INFLOW", "sign")
        if upper:
            chk(lam >= vn and (lam - vn) ** 2 * (vt2 + lam * lam) >= y2, "INFLOW", "upper bound")
        else:
            chk(lam == 0 or lam <= vn or (lam - vn) ** 2 * (vt2 + lam * lam) <= y2,
                "INFLOW", "lower bound")
        paired = T[6 - idx] if idx < 3 else T[0]
        shaft += (T[idx] + paired) * N * lam
    return shaft / eff + Paux, nlo, nhi, T


def check_vrs(st, nlo, nhi, T, rho):
    """Each loaded rotor: sink <= vh/2 in still air, or forward speed >= vh."""
    for t in T:
        if t == 0:
            continue
        calm = 4 * st[7][1] ** 2 <= t * nlo / (rho[1] * disk)
        fast = st[6][0] ** 2 >= t * nhi / (rho[0] * disk)
        chk(calm or fast, "VRS", st[4])


def check_spin(st, nhi):
    """Terminal yaw rate r^2 = 3 T3 kq / kr stays under rmax^2."""
    chk(3 * st[3] * nhi * Fraction(1, 50) <= Fraction(1, 25) * 64, "SPIN")


def safe_power(steps, rows, m, rho, W, gust):
    chk(isinstance(rows, list) and len(rows) == len(steps), "SHAPE", "witness rows")
    out = []
    for st, row in zip(steps, rows):
        P, nlo, nhi, T = check_power(st, row, m, rho, W, gust, True)
        check_vrs(st, nlo, nhi, T, rho)
        check_spin(st, nhi)
        out.append((st[0], P, max(T) * nhi))
    return out


def safe_bus(power, V, S, R, rho_lo, s0):
    """Certify brownout, saturation and energy invariants on every step."""
    chk(isinstance(V, list) and isinstance(S, list) and len(V) == len(S) == len(power), "SHAPE", "bus rows")
    chk(0 < s0 <= 1, "SOC", "initial")
    s = s0
    for (h, P, Tmax), vj, sj in zip(power, V, S):
        v, s1 = rat(vj), rat(sj)
        chk(v >= Vmin, "BROWNOUT")
        o = open_voltage(s1)
        disc = o ** 2 - 4 * R * P
        chk(disc > 0, "DISCRIMINANT", "no distinct positive upper root")
        chk(2 * v >= o and (2 * v - o) ** 2 <= disc, "BUS", "voltage bound not supported")
        chk(Tmax < tau * rho_lo * v * v, "SATURATION")
        chk(s1 <= s - h * P / (v * Qc), "SOC", "depletion understated")
        chk(s1 >= socmin, "RESERVE")
        s = s1
    return s


def loss_power(steps, rows, m, rho, W, gust):
    chk(isinstance(rows, list) and 0 < len(rows) <= len(steps), "SHAPE", "witness rows")
    out = []
    for st, row in zip(steps, rows):
        P, nlo, nhi, T = check_power(st, row, m, rho, W, gust, False)
        check_vrs(st, nlo, nhi, T, rho)
        check_spin(st, nhi)
        out.append((st[0], P, max(T) * nlo))
    return out


def loss_bus(power, V, S, R, s0):
    """Upper bound on SoC along the tracked descent."""
    chk(isinstance(V, list) and isinstance(S, list) and len(V) == len(S) == len(power), "SHAPE", "bus rows")
    chk(socmin <= s0 <= 1, "SOC", "loss initial")
    s = s0
    for (h, P, _), vj, sj in zip(power, V, S):
        v, s1 = rat(vj), rat(sj)
        o = open_voltage(s)
        disc = o * o - 4 * R * P
        # Conditional on tracking. If even this upper discriminant is negative,
        # tracking is already impossible and no continuation can undo failure.
        chk(v > 0 and 2 * v >= o and (2 * v - o) ** 2 >= disc, "BUS", "upper voltage bound")
        chk(s >= s1 >= s - h * P / (v * Qc) and s1 > 0, "SOC", "depletion overstated")
        s = s1
    return s


def capacity(vreq, o):
    """max of V (o - V) over V >= vreq."""
    return vreq * (o - vreq) if 2 * vreq >= o else o * o / 4


def check_vreq(vr, Tlo, rho_hi):
    chk(vr > 0 and vr * vr <= max(Vmin * Vmin, Tlo / (tau * rho_hi)), "VREQ", "required voltage overstated")


def check_infeasible(P, Tlo, vr, R, rho_hi, s):
    check_vreq(vr, Tlo, rho_hi)
    chk(R * P > capacity(vr, open_voltage(s)), "NOT_INFEASIBLE")


def failure(steps, f, arg, R, s0, zfail):
    """Electrical failure no later than the last witness slab, including earlier trips."""
    keys(f, ("w", "upper", "V", "s", "Vr"))
    pw = loss_power(steps, f["w"], *arg)
    n = len(pw)
    hi = safe_power(steps[:n], f["upper"], *arg)
    m, rho = arg[0][0], arg[1][0]
    s = loss_bus(pw[:-1], f["V"], f["s"], R, s0)
    vr = rat(f["Vr"])
    check_infeasible(pw[-1][1], pw[-1][2], vr, R, rho, s)
    # Until the first trip V >= Vmin. Energy exhaustion cannot be the cause.
    floor = s0 - sum(h * P for h, P, _ in hi) / (Vmin * Qc)
    chk(floor >= socmin, "RESERVE", "failure attribution")
    chk(open_voltage(floor) ** 2 > 4 * R * max(p[1] for p in hi), "DISCRIMINANT", "failure attribution")
    # The fixed fail-stop fallback cuts all thrust on the first infeasible command.
    # For any earlier trip, sink >= 0 and z >= the bottom of the last slab.
    # Below 3 m/s drag costs <= 1 m/s^2. At 3 it cannot cross back down.
    last = steps[n - 1]
    chk(zfail == last[4] and last[5] > 0, "ALTITUDE", "airborne loss")
    chk(rho * Sz2 * 9 <= m and 2 * (g - 1) * last[5] >= 9, "ALTITUDE", "impact proof")
    if max(p[2] for p in hi) < tau * rho * Vmin ** 2:
        chk(vr <= Vmin, "VREQ", "brownout")
        return "brownout"
    return "saturation or brownout"


def check_crossing(lam, vr, m_lo, rho_hi, R_lo, s):
    """No yaw-locked vertical soft landing exists from SoC <= s once sink >= dcross.

    Slowing from sink dcross to vtouch needs an instant with sink <= dcross and thrust at
    least weight minus drag; power there is increasing in thrust and decreasing in sink.
    Jensen plus T1+T5 = T2+T4 (T3 = 0) gives equal split as the cheapest allocation.
    """
    F = m_lo * g - rho_hi * Sz2 * dcross ** 2
    chk(lam > 0 and (lam + dcross) * lam <= F / 4 / (rho_hi * disk), "INFLOW", "crossing bound")
    check_infeasible(F * lam / eff + Paux, F / 4, vr, R_lo, rho_hi, s)


def point(js):
    keys(js, ("m", "R", "rho", "W", "gust"))
    d = {k: tuple(rats(js[k], 2)) for k in ("m", "R", "rho", "W")}
    chk(js["gust"] == "profile", "BOX", "gust mode")
    return d


# ------------------------------------------------------------------ certificates
def check_c1(c):
    keys(c, ("cert", "spec", "sha256", "s0", "box", "sched_baseline", "sched_escape", "textbook",
             "safe_prefix", "prefix_steps", "failure", "pnr", "z_fail", "escape", "healthy", "locked_hover"))
    s0, b = rat(c["s0"]), point(c["box"])
    chk(s0 == Fraction(3, 8), "BOX", "initial charge")
    chk(b == {"m": (NOMINAL["m"],) * 2, "R": (NOMINAL["R"],) * 2, "rho": (RHO_NOM,) * 2,
              "W": (ONE, ONE)}, "BOX", "mission")
    base, _ = read_sched(c["sched_baseline"], "baseline")
    esc, _ = read_sched(c["sched_escape"], "forward_relaxed")
    arg = (b["m"], b["rho"], b["W"], "profile")
    level = c["healthy"]
    keys(level, ("allocation", "w", "V"))
    check_alloc(rats(level["allocation"], 6), None)
    z, x = Fraction(120), Fraction(12)
    inbound = (Z, Z, Z, None, z, z, (x, x), (Z, Z))
    P, lo, hi, T = check_power(inbound, level["w"], *arg, True)
    check_vrs(inbound, lo, hi, T, b["rho"])
    safe_bus([(Z, P, hi * max(T))], [level["V"]], [c["s0"]], b["R"][1], RHO_NOM, s0)
    hover = c["locked_hover"]
    keys(hover, ("R", "w", "disc_upper"))
    still = (Z, Z, Z, Z, z, z, (Z, Z), (Z, Z))
    Plo = check_power(still, hover["w"], *arg, False)[0]
    stress = rat(hover["R"])
    chk(stress == Fraction(3, 20) and rat(hover["disc_upper"]) == open_voltage(s0) ** 2 - 4 * stress * Plo < 0,
        "DISCRIMINANT", "locked hover stress")
    # textbook margins, no sag
    t = c["textbook"]
    keys(t, ("surplus", "vh", "power", "soc_end"))
    wt, vh = NOMINAL["m"] * g, rat(t["vh"])
    chk(rat(t["surplus"]) == 4 * tau * RHO_NOM * open_voltage(s0) ** 2 / wt - 1, "TEXTBOOK", "surplus")
    chk(rat(t["surplus"]) > Fraction(1, 4), "TEXTBOOK", "surplus must exceed 25 percent")
    q4 = wt / 4 / (RHO_NOM * disk)
    chk(vh > 0 and vh * vh >= q4 and (vh - Fraction(1, 1000)) ** 2 <= q4, "SQRT", "hover inflow")
    chk(rat(t["power"]) == wt * vh / eff + Paux, "TEXTBOOK", "power")
    used = rat(t["power"]) / open_voltage(s0) * (Fraction(120) / Fraction(7, 2)) / Qc
    chk(rat(t["soc_end"]) == s0 - used and s0 - used >= socmin, "TEXTBOOK", "energy")
    # exact failure of the tracked descent
    f = c["failure"]
    chk(failure(base, f, arg, b["R"][0], s0, rat(c["z_fail"])) == "brownout", "BROWNOUT")
    track = rats(f["s"])
    k = len(track)
    # point of no return
    p = c["pnr"]
    keys(p, ("step", "lam", "Vr", "z"))
    i = p["step"]
    chk(type(i) is int and 0 <= i < len(track), "SHAPE", "pnr step")
    chk(base[i][6] == (Z, Z) and base[i][7][0] >= dcross, "PNR", "state")
    chk(rat(p["z"]) == base[i][5] and base[i][5] >= 60, "ALTITUDE", "pnr")
    check_crossing(rat(p["lam"]), rat(p["Vr"]), b["m"][0], b["rho"][1], b["R"][0], track[i])
    # every monitored invariant still holds well past that point
    n = c["prefix_steps"]
    chk(type(n) is int and i + 1 < n == k, "PNR", "prefix must reach the failed command")
    sp = c["safe_prefix"]
    keys(sp, ("w", "V", "s"))
    safe_bus(safe_power(base[:n], sp["w"], *arg), sp["V"], sp["s"], b["R"][1], b["rho"][0], s0)
    e = c["escape"]
    keys(e, ("w", "V", "s"))
    end = safe_bus(safe_power(esc, e["w"], *arg), e["V"], e["s"], b["R"][1], b["rho"][0], s0)
    return {"surplus": rat(t["surplus"]), "hover_disc_upper": rat(hover["disc_upper"]),
            "pnr_z": base[i][5], "pnr_t": sum(x[0] for x in base[:i + 1]),
            "fail_z": base[k][4], "escape_soc_end": end}


def check_c2(c):
    keys(c, ("cert", "spec", "sha256", "nominal", "schedules", "brackets", "vrs_exclusion"))
    keys(c["nominal"], NOMINAL)
    chk({k: rat(v) for k, v in c["nominal"].items()} == NOMINAL, "BOX", "nominal")
    keys(c["schedules"], ("baseline", "forward_locked", "forward_relaxed"))
    sch = {k: read_sched(v, k) for k, v in c["schedules"].items()}
    chk([p[:3] for p in sch["forward_locked"][1]] == [p[:3] for p in sch["forward_relaxed"][1]],
        "SCHED", "ablation must share one trajectory")
    chk(isinstance(c["brackets"], list), "SHAPE")
    for b in c["brackets"]:
        keys(b, ("controller", "param", "safe_value", "fail_value", "rel_width", "z_fail", "safe", "fail"))
    chk([(b["controller"], b["param"]) for b in c["brackets"]] == WANT_BRACKETS, "COVERAGE", "brackets")
    out = {}
    for b in c["brackets"]:
        name, par = b["controller"], b["param"]
        vs, vf = rat(b["safe_value"]), rat(b["fail_value"])
        chk(1 >= vs > vf >= socmin if par == "s" else (empty if par == "m" else Z) < vs < vf,
            "BRACKET", "order")
        width = abs(vf - vs) / (max(vs, vf) - (empty if par == "m" else 0))
        chk(rat(b["rel_width"]) == width, "BRACKET", "width")
        chk(0 < width <= Fraction(1, 256), "BRACKET", "too wide")
        steps = sch[name][0]
        if (name, par) in (("forward_relaxed", "m"), ("baseline", "W")):
            fine = [row[:] for row in c["schedules"][name]]
            fine[3 if par == "m" else 2][4] *= 3
            steps = read_sched(fine, name)[0]
        for val, side in ((vs, "safe"), (vf, "fail")):
            d = dict(NOMINAL)
            if par == "W":
                d["s"] = GUST_SOC
            d[par] = val
            arg = ((d["m"],) * 2, (RHO_NOM,) * 2, (d["W"],) * 2, "profile")
            w = b[side]
            if side == "safe":
                keys(w, ("w", "V", "s"))
                safe_bus(safe_power(steps, w["w"], *arg), w["V"], w["s"], d["R"], RHO_NOM, d["s"])
            else:
                cause = failure(steps, w, arg, d["R"], d["s"], rat(b["z_fail"]))
                chk(par == "m" or cause == "brownout", "BROWNOUT", "electrical cliff")
        out[(name, par)] = (vs, vf, width, rat(b["z_fail"]))
    x = c["vrs_exclusion"]
    keys(x, ("gam", "sink", "Nhi", "vh2_opposite"))
    gam, N, sink = rat(x["gam"]), rat(x["Nhi"]), rat(x["sink"])
    chk(gam in [p[3] for p in sch["forward_relaxed"][1]] and sink == Fraction(7, 2), "VRS", "exclusion data")
    chk(N == NOMINAL["m"] * g and rat(x["vh2_opposite"]) == gam * N / (RHO_NOM * disk), "VRS", "exclusion inflow")
    # At constant vertical sink with 0 <= w <= 1, drag reduces required thrust.
    chk(4 * (sink - NOMINAL["W"]) ** 2 > rat(x["vh2_opposite"]), "VRS", "exclusion does not hold")
    return out


def edges(js, lim, n):
    e = rats(js)
    a, b = lim
    chk(e == [a + (b - a) * i / n for i in range(n + 1)], "COVERAGE", "grid")
    return list(zip(e, e[1:]))


def check_c3(c):
    keys(c, ("cert", "spec", "sha256", "m_edges", "R_edges", "W_edges", "rho_edges", "sched_escape",
             "sched_baseline", "blocks", "cell_count", "min_reduction", "max_reduction",
             "min_relative_reduction", "max_relative_reduction", "box_escape_soc", "box_baseline_soc"))
    M, Rr = edges(c["m_edges"], BOX["m"], 8), edges(c["R_edges"], BOX["R"], 8)
    Wd, D = edges(c["W_edges"], BOX["W"], 2), edges(c["rho_edges"], BOX["rho"], 2)
    esc, _ = read_sched(c["sched_escape"], "forward_relaxed")
    base, _ = read_sched(c["sched_baseline"], "baseline")
    # constant-sink part of the baseline ends where the flare starts
    n = sum(r[4] for r in c["sched_baseline"][:3])
    chk(base[n - 1][7] == (Fraction(7, 2),) * 2 and base[n - 1][6] == (Z, Z) and base[n - 1][5] > 0,
        "PNR", "state")
    want = [[i, d, k] for i in range(len(M)) for d in range(len(D)) for k in range(len(Wd))]
    chk(isinstance(c["blocks"], list), "SHAPE")
    for b in c["blocks"]:
        keys(b, ("idx", "escape_w", "baseline_w", "lam", "Vr", "cells"))
    chk([b["idx"] for b in c["blocks"]] == want, "COVERAGE", "blocks")
    chk(all(type(x) is int for b in c["blocks"] for x in b["idx"]), "SHAPE")
    red, rel, es, bs = [], [], [], []
    covered, corners = set(), set()
    for b in c["blocks"]:
        i, d, k = b["idx"]
        m, rho, W = M[i], D[d], Wd[k]
        pe = safe_power(esc, b["escape_w"], m, rho, W, "any")
        chk(isinstance(b["baseline_w"], list) and len(b["baseline_w"]) == n, "SHAPE", "baseline rows")
        pb = loss_power(base[:n], b["baseline_w"], m, rho, W, "any")
        chk(isinstance(b["cells"], list), "SHAPE")
        for x in b["cells"]:
            keys(x, ("j", "soc_escape", "soc_baseline_fails", "eV", "es", "bV", "bs"))
            chk(type(x["j"]) is int, "SHAPE", "resistance index")
        chk([x["j"] for x in b["cells"]] == list(range(len(Rr))), "COVERAGE", "cells")
        for x in b["cells"]:
            R = Rr[x["j"]]
            cell = (m, R, rho, W)
            chk(cell not in covered, "COVERAGE", "duplicate cell")
            covered.add(cell)
            corners.update(product(*cell))
            se, sb = rat(x["soc_escape"]), rat(x["soc_baseline_fails"])
            safe_bus(pe, x["eV"], x["es"], R[1], rho[0], se)
            s = loss_bus(pb, x["bV"], x["bs"], R[0], sb)
            check_crossing(rat(b["lam"]), rat(b["Vr"]), m[0], rho[1], R[0], s)
            chk(se < sb, "NO_GAIN", b["idx"] + [x["j"]])
            red.append(sb - se)
            rel.append((sb - se) / sb)
            es.append(se)
            bs.append(sb)
    chk(covered == set(product(M, Rr, D, Wd)) and len(corners) == 9 * 9 * 3 * 3, "COVERAGE", "grid union")
    chk(type(c["cell_count"]) is int and c["cell_count"] == len(red) == 256, "CLAIM", "cell count")
    for key, val in (("min_reduction", min(red)), ("max_reduction", max(red)),
                     ("min_relative_reduction", min(rel)), ("max_relative_reduction", max(rel)),
                     ("box_escape_soc", max(es)), ("box_baseline_soc", max(bs))):
        chk(rat(c[key]) == val, "CLAIM", key)
    return {"cells": len(red), "corners": len(corners), "min": min(red), "max": max(red),
            "min_rel": min(rel), "max_rel": max(rel),
            "box_escape": max(es), "box_baseline": max(bs)}


def support(x, u):
    """For any inflow L >= 0, y = T / (2 rho A), prove y L >= s y + b.

    Write B=2u, a=|Vn|. Then y <= (L+a) sqrt(L^2+B^2-a^2), also at
    L=0 on the clamped branch. For L/B >= h this increases in a up to B
    since L^2-LB-B^2 >= 0. Hence y <= L(L+B) there. With t=L+u,
      L(L+B)(L-s)-b = (t-x)^2 (t + (x^2+u^2)/(2x)).

    Below h, the upper bound on (s-L)y increases in L at fixed a. Its
    log derivative is bounded below by 1/(L+B)+L/(L^2+B^2)-1/(s-L).
    In r=L/B, p=s/B the numerator is
    -3r^3+(2p-2)r^2+(p-2)r+p-1. Divided by r^2 it decreases for p>=2.
    Checking h therefore suffices, with the zero endpoint by continuity.
    """
    chk(x >= u, "FLOOR", "tangent point")
    L = x - u
    y = L * (L + 2 * u)
    s = L + y / (2 * x)
    b = y * (L - s)
    h, p = Fraction(13, 8), s / (2 * u)
    chk(h * h >= h + 1 and p >= 2 and
        (p - h) * (2 * h * h + h + 1) >= (h + 1) * (h * h + 1), "FLOOR", "oblique inflow")
    return s, b


def check_c4(c, c2, c3):
    keys(c, ("cert", "spec", "sha256", "m", "rho", "s0", "R", "u", "F", "x", "P_aero_floor", "P_elec_floor",
             "Vr", "R_max_power_transfer", "R_ceiling", "Voc_floor", "soc_floor", "R_controller",
             "R_baseline_fails", "soc_controller", "R_ratio", "R_ratio_baseline", "soc_gap", "cert2_sha256",
             "cert3_sha256", "R_ratio_box",
             "hover_dual", "hover_lower", "hover_gam", "hover_roots", "hover_upper", "allocation"))
    # linear identities on (T1..T5): pitch+yaw forces T3 = 0 when locked; T1+T5 = (F+T3)/2 always
    chk([a + b for a, b in zip(COS2[1:], YAW[1:])] == [0, 0, -3, 0, 0], "ALLOC", "locked identity")
    chk([1 + a for a in COS2[1:]] == [2, 0, -1, 0, 2], "ALLOC", "peak-thrust identity")
    chk([1 - a for a in COS2[1:]] == [0, 2, 3, 2, 0], "ALLOC", "other pair")
    chk((rat(c["m"]), rat(c["rho"]), rat(c["s0"]), rat(c["R"])) ==
        (NOMINAL["m"], RHO_NOM, NOMINAL["s"], NOMINAL["R"]), "BOX", "nominal")
    m, rho, o = NOMINAL["m"], RHO_NOM, open_voltage(NOMINAL["s"])
    # touchdown instant: airspeed^2 <= vtouch^2 + vxtouch^2 (no gust at z = 0), u >= airspeed/2
    u, F = rat(c["u"]), rat(c["F"])
    chk(u > 0 and 4 * u * u >= vtouch ** 2 + vxtouch ** 2, "FLOOR", "airspeed bound")
    chk(F == m * (g - atouch) - rho * Sz2 * vtouch ** 2, "FLOOR", "thrust")
    slope, off = [], []
    for x in rats(c["x"], 3):
        s, b = support(x, u)
        slope.append(s)
        off.append(b)
    chk(slope[0] - 3 * slope[1] + 2 * slope[2] >= 0, "FLOOR", "dual cone")
    Pa = (slope[0] + slope[1]) * F / 2 + rho * disk * (2 * off[0] + 2 * off[1] + off[2])
    chk(rat(c["P_aero_floor"]) == Pa > 0, "FLOOR", "aerodynamic power")
    Pe = Pa / eff + Paux
    chk(rat(c["P_elec_floor"]) == Pe, "FLOOR", "electrical power")
    vr = rat(c["Vr"])
    check_vreq(vr, F / 4, rho)
    chk(vr == Vmin and 2 * vr >= o, "VREQ", "branch")
    chk(rat(c["R_max_power_transfer"]) == o * o / (4 * Pe), "CEILING", "max power transfer")
    ceil = capacity(vr, o) / Pe
    chk(rat(c["R_ceiling"]) == ceil and ceil <= o * o / (4 * Pe), "CEILING", "resistance")
    # Voc >= V + R P / V, increasing in V when V^2 >= R P
    chk(vr * vr >= NOMINAL["R"] * Pe, "CEILING", "monotone branch")
    vf = vr + NOMINAL["R"] * Pe / vr
    sf = max((vf - 36) / 30, (vf - 40) / 10)
    chk(rat(c["Voc_floor"]) == vf and rat(c["soc_floor"]) == sf and open_voltage(sf) == vf, "CEILING", "SoC floor")
    chk(c["cert2_sha256"] == c2["sha256"], "XREF", "certificate 2")
    chk(c["cert3_sha256"] == c3["sha256"], "XREF", "certificate 3")
    chk([row[:4] for row in c2["schedules"]["forward_relaxed"]] == [row[:4] for row in c3["sched_escape"]],
        "XREF", "controller mismatch")
    chk(rat(c3["box_escape_soc"]) <= NOMINAL["s"] and BOX["R"][1] < ceil and
        rat(c["R_ratio_box"]) == BOX["R"][1] / ceil, "CLAIM", "box comparison")
    br = {(b["controller"], b["param"]): b for b in c2["brackets"]}
    Rc = rat(br[("forward_relaxed", "R")]["safe_value"])
    Rb = rat(br[("baseline", "R")]["fail_value"])
    Sc = rat(br[("forward_relaxed", "s")]["safe_value"])
    chk((rat(c["R_controller"]), rat(c["R_baseline_fails"]), rat(c["soc_controller"])) == (Rc, Rb, Sc), "CLAIM", "cert2 link")
    chk(9 * ceil < 10 * Rc and Rc < ceil and Sc > sf, "CEILING", "sharpness")
    chk((rat(c["R_ratio"]), rat(c["R_ratio_baseline"]), rat(c["soc_gap"])) == (Rc / ceil, Rb / ceil, Sc - sf), "CLAIM", "ratios")
    # hover allocation, total thrust 4: t^(3/2) >= (3 q t - q^3)/2 for q, t >= 0
    qa, qb, qc = rats(c["hover_dual"], 3)
    chk(min(qa, qb, qc) >= 0 and qa - 3 * qb + 2 * qc >= 0, "HOVER", "dual cone")
    lo = 3 * (qa + qb) - (2 * qa ** 3 + 2 * qb ** 3 + qc ** 3) / 2
    T = [4 * t for t in split(rat(c["hover_gam"]))]
    rt = rats(c["hover_roots"], 3)
    chk(all(r > 0 and r * r >= t for r, t in zip(rt, T[1:4])), "SQRT", "hover roots")
    hi = 2 * T[1] * rt[0] + 2 * T[2] * rt[1] + T[3] * rt[2]
    chk(rat(c["hover_lower"]) == lo and rat(c["hover_upper"]) == hi and lo <= hi < 4, "HOVER", "bracket")
    chk(4 * (hi - lo) <= Fraction(1, 100), "HOVER", "loose")
    keys(c["allocation"], ("locked", "relaxed"))
    for name, gam in (("locked", Z), ("relaxed", rat(c["hover_gam"]))):
        chk(check_alloc(rats(c["allocation"][name], 6), gam) == split(gam), "ALLOC", "witness split")
    return {"R_ceiling": ceil, "R_ratio": Rc / ceil, "R_ratio_box": BOX["R"][1] / ceil,
            "R_ratio_baseline": Rb / ceil, "soc_floor": sf,
            "soc_gap": Sc - sf, "save_lo": 1 - hi / 4, "save_hi": 1 - lo / 4}


def common(name, c, pinned):
    chk(isinstance(c, dict), "SHAPE")
    chk(c.get("cert") == FILES[name], "SHAPE", "kind")
    chk(c.get("sha256") == body_digest(c), "DIGEST", name)
    if pinned:
        chk(c["sha256"] == PINS[name], "PIN", name)
    chk(c.get("spec") == CONTRACT, "SPEC", "aircraft contract")


def verify(certs, pinned, names):
    """Results are local to this pass. Even isolated C4 checks replay both dependencies."""
    c1, c2, c3, c4 = FILES
    results = {}

    def visit(name):
        if name in results:
            return
        chk(name in FILES and name in certs, "COVERAGE", "dependency")
        c = certs[name]
        common(name, c, pinned)
        if name == c4:
            visit(c2)
            visit(c3)
            results[name] = check_c4(c, certs[c2], certs[c3])
        else:
            results[name] = {c1: check_c1, c2: check_c2, c3: check_c3}[name](c)

    for name in names:
        visit(name)
    return results


def verify_one(name, certs, pinned):
    return verify(certs, pinned, [name])[name]


def no_float(x):
    raise Reject("FORMAT", "float literal " + x)


def unique(pairs):
    d = dict(pairs)
    chk(len(d) == len(pairs), "FORMAT", "duplicate key")
    return d


def load(folder):
    chk(sorted(f for f in os.listdir(folder) if f.endswith(".json")) == sorted(n + ".json" for n in FILES),
        "COVERAGE", "certificate files")
    out = {}
    for n in FILES:
        with open(os.path.join(folder, n + ".json"), encoding="ascii") as fh:
            try:
                out[n] = json.load(fh, parse_float=no_float, parse_constant=no_float, object_pairs_hook=unique)
            except (ValueError, RecursionError) as e:
                raise Reject("FORMAT", n) from e
    return out


def dec(x, k=6):
    """Truncated decimal rendering by integer arithmetic."""
    n = abs(x.numerator) * 10 ** k // x.denominator
    s = str(n).rjust(k + 1, "0")
    return ("-" if x < 0 else "") + s[:-k] + "." + s[-k:]


def main(argv):
    start = CHECKS
    pinned = "--unpinned" not in argv
    folder = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs")
    if "--dir" in argv:
        folder = argv[argv.index("--dir") + 1]
    try:
        certs = load(folder)
        for n, r in verify(certs, pinned, FILES).items():
            print("ACCEPT", n, certs[n]["sha256"])
            for k, v in r.items():
                if isinstance(v, tuple):
                    print("   ", "/".join(k), "safe", v[0], "fail", v[1], "relwidth", v[2], "zfail", v[3])
                elif isinstance(v, int):
                    print("   ", k, v)
                else:
                    print("   ", k, v, "~", dec(v))
    except Reject as e:
        print("REJECT", e)
        return 1
    print("ALL CERTIFICATES VERIFIED", "(pinned)" if pinned else "(unpinned)", "checks", CHECKS - start)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
