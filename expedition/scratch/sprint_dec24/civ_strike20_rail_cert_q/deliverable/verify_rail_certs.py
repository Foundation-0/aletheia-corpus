"""Independent SPACE-DOMAIN verifier. Imports nothing from the engine and shares no code with it.

Independent variable is distance x, unknowns are w = v**2 and arrival time t(x):

  dw/dx = 2 ( -rho(t) c(x) - D(sqrt(w)) + G ),     dt/dx = 1 / sqrt(w)

rho is nondecreasing in t and 1/sqrt(w) is decreasing in w, so (w, -t) is a cooperative system:
  * (upper w, lower t) and (lower w, upper t) are two decoupled scalar-style recursions;
  * the run at the corner (lowest patch friction, steepest grade, heaviest train) dominates w(x)
    for the whole parameter cell, hence dominates the stopping distance.
All numbers are Python ints scaled by 2**48 with outward rounding, or Fractions.
"""
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
import os
import sys

F = Fraction
BITS = 48
U = 1 << BITS


class Reject(Exception):
    pass


def check(cond, why):
    if not cond:
        raise Reject(why)


# The verifier's own copy of the corridor specification. Certificates must match it exactly.
SPEC = dict(g="981/100", v0="40/1", L="200/1", rot="27/25", c0="2500/1", c1="60/1", c2="6/1",
            mu_dry="13/100", t_react="1/1", t_build="1/1", tau_dead="3/2", tau_ramp="1/1",
            V0="3450/1", Vmax="3600/1", Vset="3590/1", Vmin="2000/1", eta="9/10", eta_tr="17/20",
            v_cut="5/1", r_per_m="1/50000", kappa="9/10", b="11/10", d_safe="10/1", x_cap="4000/1",
            X_acc="1000/1", a_nom="9/10")
P = {k: F(v) for k, v in SPEC.items()}
CORRIDOR = dict(m="200000/1", q="1/200", ps="300/1", pe="550/1", mu="3/50", R="1/2", P_load="0/1", b="1/1", lead_mu_dry="13/50")
C = {k: F(v) for k, v in CORRIDOR.items()}
BOX = {"mu": ["1/20", "9/100"], "q": ["0/1", "1/125"], "m": ["180000/1", "220000/1"]}
PATCH = ["300/1", "550/1"]
RBOX = ["2/5", "3/5"]
LOAD = "4000000/1"
TLOAD = "90/1"
CELL_COUNT = 128


def dn(z):
    return z.numerator * U // z.denominator


def up(z):
    return -(-z.numerator * U // z.denominator)


def root(n):
    """floor of the square root of a nonnegative int, by integer Newton descent"""
    if n < 2:
        return n
    y = 1 << ((n.bit_length() + 1) // 2)
    while True:
        z = (y + n // y) >> 1
        if z >= y:
            return y
        y = z


def v_dn(w):
    return root(w * U) if w > 0 else 0


def v_up(w):
    return root(w * U) + 1 if w > 0 else 0


def sin_t(q):
    return 2 * q / (1 + q * q)


def cos_t(q):
    return (1 - q * q) / (1 + q * q)


def overlap(x, a, b):
    return max(F(0), min(x, b) - max(x - P["L"], a))


def ceiling(x, a, b, mu, q):
    """specific adhesion ceiling (m/s^2, not divided by the rotary factor)"""
    share = overlap(x, a, b) / P["L"]
    return P["g"] * cos_t(q) * (P["mu_dry"] * (1 - share) + mu * share)


def at_max(R):
    return P["Vmax"] * (P["Vmax"] - P["V0"]) / R


def at_set(R):
    return P["Vset"] * (P["Vset"] - P["V0"]) / R


def rho(t, start, length):
    s = t - start
    return 0 if s <= 0 else (U if s >= length else s * U // length)


CACHE = {}


def run(q, m, a, b, mu, demand, kap, qc, nx, trip=None):
    """Enclose w(x), t(x). Returns node lists and the stop interval. Step is 1/nx metre."""
    key = (q, m, a, b, mu, demand, kap, qc, nx, trip)
    if key not in CACHE:
        CACHE[key] = _run(*key)
    return CACHE[key]


def _run(q, m, a, b, mu, demand, kap, qc, nx, trip):
    k = P["rot"]
    for node in (a, b, a + P["L"], b + P["L"]):
        check((node * nx).denominator == 1, "patch breakpoints off grid")
    check(0 < mu <= P["mu_dry"] and a < b, "patch data")
    G = P["g"] * sin_t(q) / k
    Gl, Gh = dn(G), up(G)
    dl = [dn(P[c] / (m * k)) for c in ("c0", "c1", "c2")]
    dh = [up(P[c] / (m * k)) for c in ("c0", "c1", "c2")]
    last = int((b + P["L"]) * nx)
    lim = demand / k
    # The uncapped ceiling is affine between these exact breakpoints.
    # Interpolate its numerator over a common denominator, then clip.
    knots = sorted({F(0), a, a + P["L"], b, b + P["L"]})
    cl, ch, capped = [], [], []
    for left, right in zip(knots, knots[1:]):
        count = int((right - left) * nx)
        y = kap * ceiling(left, a, b, mu, qc) / k
        dy = (kap * ceiling(right, a, b, mu, qc) / k - y) / count
        d = y.denominator * dy.denominator * lim.denominator
        base, slope, cap = int(y*d), int(dy*d), int(lim*d)
        for j in range(count + int(right == knots[-1])):
            raw = base + j * slope
            val = min(raw, cap) * U
            cl.append(val // d)
            ch.append(-(-val // d))
            capped.append(raw >= cap)
    check(len(cl) == last + 1, "adhesion grid")
    check(davis(F(61)) / (m*k) < F(1, 5), "drag allowance")
    check(0 <= q <= qc < 1 and 0 < kap <= 1 and demand > 0, "adhesion order")
    ts, tb = dn(P["t_react"]), dn(P["t_build"])
    td, tr = dn(P["tau_dead"]), dn(P["tau_ramp"])
    w0 = dn(P["v0"] ** 2)
    wh, wl, tl, th = [w0], [w0], [0], [0]
    stop_lo = stop_hi = None
    t1 = t2 = None
    step_lo, step_hi = [], []
    peak_ok = True
    if trip:
        R0, load = trip
        gain = P["eta"] * m * k
    i = 0
    while stop_hi is None:
        check(i < 6000 * nx, "no stop within 6 km")
        j = min(i, last)
        c0l, c0h = cl[j], ch[j]
        j2 = min(i + 1, last)
        c1l, c1h = cl[j2], ch[j2]
        # ---- upper w with lower t
        w, t = wh[-1], tl[-1]
        wm = w + 2 * Gh // nx + 1
        check(wm <= 61 ** 2 * U, "speed beyond drag allowance")
        dtl = U * U // (v_up(wm) * nx)
        if t1 is None:
            r0, r1 = rho(t, ts, tb), rho(t + dtl, ts, tb)
            rr = r0 if r0 == 0 else (r0 + r1) // 2
        elif t2 is None:
            r0 = r1 = rr = 0
        else:
            r0, r1 = rho(t, t2 + td, tr), rho(t + dtl, t2 + td, tr)
            rr = r0 if r0 == 0 else (r0 + r1) // 2
        cc = (c0l + c1l) // 2 if r0 >= U else min(c0l, c1l)
        # The path starting at the upper w can lose at most this much
        # w on the step. Round the loss up, including the drag allowance.
        loss = -(-2 * (max(c0h, c1h) + (U + 4) // 5) // nx)
        lowv = v_dn(w - loss)
        dr = dl[0] + ((dl[1] + (dl[2] * lowv >> BITS)) * lowv >> BITS)
        rate = 2 * (Gh - dr) - 2 * (cc * rr >> BITS)
        nw = w + (-((-rate) // nx))
        # ---- lower w with upper t
        if stop_lo is None:
            z, s = wl[-1], th[-1]
            topv = v_up(z + 2 * Gh // nx + 1)
            dq = dh[0] + ((dh[1] + (dh[2] * topv >> BITS) + 1) * topv >> BITS) + 1
            cm = (c0h + c1h + 1) // 2 if capped[j] == capped[j2] else max(c0h, c1h)
            worst = 2 * (Gl - dq - max(c0h, c1h)) - 2
            ze = min(z, z + worst // nx)
            if t1 is not None and t2 is not None:
                a0, ln = t1 + td, tr
            else:
                a0, ln = ts, tb
            if ze > 0:
                se = s + U * U // (v_dn(ze) * nx) + 1
                q0, q1 = rho(s, a0, ln), rho(se, a0, ln)
                q0, q1 = min(U, q0 + 1), min(U, q1 + 1)
                qq = (q0 + q1 + 1) // 2 if q1 < U else U
                if q0 >= U:
                    cuse = cm
                else:
                    cuse = max(c0h, c1h)
                nz = z + (2 * (Gl - dq) - 2 * ((cuse * qq >> BITS) + 1)) // nx
                nz = max(nz, 0)
            else:
                nz, se = 0, s
            if nz <= 0:
                # from z the lower envelope falls at most at speed -worst (rho <= 1), so it survives this far
                stop_lo = F(i, nx) + min(F(1, nx), F(z, -worst)) if worst < 0 else F(i, nx)
                nz = 0
        else:
            nz, se, ze = 0, th[-1], 0
        if trip and t2 is None:
            xs0, xs1 = F(i, nx), F(i + 1, nx)
            rmax = min(U, rho(se, ts, tb) + 1) if nz else U
            pmax = gain * F(max(c0h, c1h) * rmax * v_up(wm), U ** 3)
            if t1 is None and pmax > at_max(R0 + P["r_per_m"] * xs1) + load:
                t1 = tl[-1]
                peak_ok = False
                continue
            if t1 is not None:
                pmin = gain * F(c0l, U) * F(rho(tl[-1], ts, tb), U) * F(v_dn(wl[-1]), U)
                if pmin > at_max(R0 + P["r_per_m"] * xs0) + load:
                    t2 = th[-1]
                    check(t1 <= t2 <= t1 + td and wl[-1] > 0, "unresolved switch window")
                    continue
        # Below ze the lower comparison run may already have stopped.
        # Use a partial last step only for a constant full brake ceiling.
        step_lo.append(max(0, ze) if nz else 0)
        step_hi.append(wm)
        if nw <= 0:
            check(rate < 0 and i >= last and r0 == U, "nonuniform last step")
            stop_hi = F(i, nx) + F(w, -rate)
            nw = 0
        wh.append(nw)
        wl.append(nz)
        tl.append(t + dtl)
        th.append(se)
        i += 1
    check(stop_lo is not None and stop_lo <= stop_hi, "invalid stopping enclosure")
    check(t1 is None or t2 is not None, "unresolved trip")
    ct = (cl, ch, last)
    return {"step_lo": step_lo, "step_hi": step_hi, "wh": wh, "wl": wl, "tl": tl, "th": th, "lo": stop_lo, "hi": stop_hi, "c": ct, "nx": nx,
            "tripped": t2 is not None, "clear": peak_ok, "T1": None if t1 is None else F(t1, U),
            "T2": None if t2 is None else F(t2, U)}


def regen_bounds(top, bot, mlo, mhi, pmech, vcut):
    """Bound min(brake force, pmech/v) dx in kJ over every full or partial step."""
    nx = top["nx"]
    check(nx == bot["nx"] and top["c"] == bot["c"] and top["clear"] and bot["clear"],
          "different blend laws")
    ts, tb = dn(P["t_react"]), dn(P["t_build"])
    vc2 = dn(vcut ** 2)
    ml, mh = dn(mlo * P["rot"] / 1000), up(mhi * P["rot"] / 1000)
    pl, ph = dn(pmech / 1000), up(pmech / 1000)
    cl, ch, last = top["c"]
    lo = hi = 0
    for i, upper in enumerate(top["step_hi"]):
        j, j2 = min(i, last), min(i + 1, last)
        lower = bot["step_lo"][i] if i < len(bot["step_lo"]) else 0
        if lower and lower >= vc2:
            r = rho(top["tl"][i], ts, tb)
            f = min(cl[j], cl[j2]) * r * ml >> (2 * BITS)
            lo += min(f, pl * U // v_up(upper)) // nx
        if upper >= vc2:
            r = min(U, rho(bot["th"][i + 1], ts, tb) + 1) if lower else U
            f = -(-max(ch[j], ch[j2]) * r * mh >> (2 * BITS))
            cap = -(-ph * U // v_dn(lower)) if lower else f
            hi -= -min(f, cap) // nx
    return F(lo, U), F(hi, U)


def davis(v):
    return P["c0"] + P["c1"] * v + P["c2"] * v ** 2


def drag_bounds(r):
    sl = sh = 0
    c0, c1, c2 = (int(P[c]) for c in ("c0", "c1", "c2"))
    for b, a in zip(r["step_lo"], r["step_hi"]):
        sh += c0 * U + c1 * v_up(a) + c2 * a
        if b > 0:
            sl += c0 * U + c1 * v_dn(b) + c2 * b
    return F(sl, U * r["nx"] * 1000), F(sh, U * r["nx"] * 1000)


# ------------------------------------------------------------------------------ parsing
def num(s):
    check(isinstance(s, str) and s.count("/") == 1, "rational must be a p/q string")
    return _fraction(s)


@lru_cache(maxsize=8192)
def _fraction(s):
    a, b = s.split("/")
    check(len(s) <= 256 and s.isascii() and a.removeprefix("-").isdigit() and b.isdigit() and int(b) > 0, "malformed rational")
    z = F(int(a), int(b))
    check("%d/%d" % (z.numerator, z.denominator) == s, "rational not in lowest terms")
    return z


def keys(d, names, where):
    check(isinstance(d, dict) and set(d) == set(names.split()), "schema of " + where)


def eq(got, want, why):
    check(num(got) == want, why)


def enclose(lo_claim, hi_claim, lo, hi, tol, why):
    """claimed one-sided bounds must be implied by our enclosure and be tight to within tol"""
    check(lo <= hi, why + ": inverted replay")
    if hi_claim is not None:
        check(hi <= hi_claim, why + ": upper claim not proved")
        check(hi_claim - lo <= tol, why + ": upper claim slack")
    if lo_claim is not None:
        check(lo_claim <= lo, why + ": lower claim not proved")
        check(hi - lo_claim <= tol, why + ": lower claim slack")


def digest_of(cert):
    body = {k: v for k, v in cert.items() if k != "sha256"}
    return hashlib.sha256(json.dumps(body, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def lead_bound(m):
    """No follower can brake harder than this: dry ceiling (cos <= 1) plus drag at 41 m/s."""
    return (P["mu_dry"] * P["g"] + (P["c0"] + P["c1"] * 41 + P["c2"] * 41 ** 2) / m) / P["rot"]


def physics_common():
    check(P["V0"] / 2 <= P["Vmin"] < P["V0"] < P["Vset"] < P["Vmax"], "upper bus branch ordering")
    check(0 < P["kappa"] <= F(9, 10) and 0 < P["eta"] <= 1, "adhesion and conversion efficiency")
    check(all(P[c] > 0 for c in ("rot", "c0", "c1", "c2", "r_per_m", "L")), "positive coefficients")
    check(all(dn(P[k]) == up(P[k]) for k in
              ("t_react", "t_build", "tau_dead", "tau_ramp", "v0", "v_cut")), "fixed-point constants")
    lost = P["tau_dead"] + P["tau_ramp"]
    check(F(3, 2) <= lost <= F(5, 2), "pneumatic delay range")


def bus(R, load, cap=None):
    """On the high root, V(V-V0) is increasing. Test both ends of the power interval."""
    check(R > 0 and load >= 0, "feeder domain")
    rw = R + P["r_per_m"] * P["x_cap"]
    check(rw * load <= P["Vmin"] * (P["V0"] - P["Vmin"]), "undervoltage")
    if cap is not None:
        check(load <= cap and rw * (cap - load) <= P["Vset"] * (P["Vset"] - P["V0"]),
              "unsafe injection cap")
    return rw


def corridor_run(r, gap, mu):
    # Initial speeds coincide. While the lead moves, its deceleration is
    # at least the follower's. After that, only the follower advances.
    # The lead rear starts inside the patch and only moves forward.
    # Its pre-applied friction brake can realise the prescribed trajectory.
    q, m = C["q"], C["m"]
    check(gap >= C["ps"] and mu <= C["lead_mu_dry"], "leader geometry")
    wet = overlap(gap + P["L"], C["ps"], C["pe"]) / P["L"]
    available = P["g"] * cos_t(q) * (wet * mu + (1-wet) * C["lead_mu_dry"])
    required = P["rot"] * lead_bound(m) + P["g"] * sin_t(q)
    check(required >= davis(P["v0"]) / m and required - davis(F(0)) / m <= available,
          "leader adhesion")
    check(max(r["step_hi"]) <= 41 ** 2 * U, "lead comparison speed")
    check(r["hi"] <= P["x_cap"], "feeder length cap")
    check(C["q"] >= 0 and lead_bound(C["m"]) * P["rot"] >=
          P["mu_dry"] * P["g"] * cos_t(C["q"]) + davis(F(41)) / C["m"], "lead comparison")


def jump(bad, good, rb, reach):
    """Every trip inside this bracket misses the stationary rear, even the limiting trip."""
    q, m, b, k = C["q"], C["m"], C["b"], P["rot"]
    v, g = P["v0"], P["g"]
    build = P["t_react"] + P["t_build"]
    tg = g * sin_t(q)
    residual = tg - davis(F(41)) / m
    # Through build, the no-trip path is dry and common to all R.
    # After build even the constant-b power envelope falls: R' v^2 < R |dv/dt|.
    dry, wet = (g * cos_t(q) * u for u in (P["mu_dry"], C["mu"]))
    check(0 < wet < b < dry and 0 < good < bad and residual > 0, "jump regime")
    check(P["r_per_m"] * 41 ** 2 < good * (wet - tg) / k, "late peak not excluded")
    # Increasing R can only advance first crossing, since the pre-trip
    # trajectory is identical. Bound speed and position at the earliest
    # possible end of the air ramp for every tripping member.
    check(rb["T1"] <= build and build + P["tau_dead"] + P["tau_ramp"] < F(5), "trip window")
    end = rb["T1"] + P["tau_dead"] + P["tau_ramp"]
    check(end > build and v + 5*tg/k < 41 and 5*41 < C["ps"], "early dry interval")
    dv = b * (P["t_build"] + P["tau_ramp"]) / (2*k)
    # Bound each ramp by its entire impulse acting from the ramp start.
    x = v * end - b * (P["t_build"] * (end - P["t_react"]) + P["tau_ramp"] ** 2) / (2*k)
    # Exact missing brake work on the wet trapezoid: flat top and two triangles.
    plateau = C["pe"] - C["ps"] - P["L"]
    deficit = (b - wet) * (plateau + P["L"] * (b - wet) / (dry - wet))
    check(x < C["ps"] and plateau >= 0 and reach > C["pe"] + P["L"], "wet work geometry")
    check(k * (v - dv) ** 2 / 2 > (b - residual) * (reach - x) - deficit,
          "trip-side clearance discontinuity")


# ------------------------------------------------------------------------------ certificates
def verify1(c):
    keys(c, "cert title spec corridor lead_decel lead_stop gap atp_distance atp_margin over_demand "
            "bounded trap_penalty_lo sha256", "cert 1")
    check(c["cert"] == "1" and c["title"] == "constant-deceleration blindness and regen over-demand trap", "label")
    check(c["spec"] == SPEC, "spec mismatch")
    check(c["corridor"] == CORRIDOR, "corridor mismatch")
    al, gap = lead_bound(C["m"]), num(c["gap"])
    ls = P["v0"] ** 2 / (2 * al)
    eq(c["lead_decel"], al, "lead deceleration")
    eq(c["lead_stop"], ls, "lead stop")
    check(gap == 447, "corridor gap")
    atp = P["v0"] * (P["t_react"] + P["t_build"] / 2) + P["v0"] ** 2 / (2 * P["a_nom"])
    eq(c["atp_distance"], atp, "ATP distance")
    eq(c["atp_margin"], gap + ls - atp, "ATP margin")
    check(gap + ls - atp >= 80, "ATP margin below 80 m")
    o, b = c["over_demand"], c["bounded"]
    keys(o, "stop_lo stop_hi trip_t_lo trip_t_hi clearance_hi", "over_demand")
    keys(b, "p_cap stop_lo stop_hi clearance_lo min_separation_all_t regen_kj_lo regen_kj_hi kinetic_kj "
            "potential_kj_lo potential_kj_hi drag_kj_lo drag_kj_hi friction_kj_lo friction_kj_hi", "bounded")
    args = (C["q"], C["m"], C["ps"], C["pe"], C["mu"], C["b"], F(1), C["q"], 8)
    t = run(*args, trip=(C["R"], C["P_load"]))
    corridor_run(t, gap, C["mu"])
    check(t["tripped"], "trip not proved")
    enclose(num(o["stop_lo"]), num(o["stop_hi"]), t["lo"], t["hi"], F(3, 2), "over-demand stop")
    enclose(num(o["trip_t_lo"]), num(o["trip_t_hi"]), t["T1"], t["T2"], F(1, 24), "trip instant")
    eq(o["clearance_hi"], gap + ls - num(o["stop_lo"]), "over-demand clearance")
    check(num(o["clearance_hi"]) < 0, "collision not proved")
    s = run(*args)
    corridor_run(s, gap, C["mu"])
    enclose(num(b["stop_lo"]), num(b["stop_hi"]), s["lo"], s["hi"], F(3, 4), "bounded stop")
    eq(b["clearance_lo"], gap + ls - num(b["stop_hi"]), "bounded clearance")
    # monotone separation: equal initial speed and |a_follow| <= lead decel, so the minimum is final
    sep = num(b["min_separation_all_t"])
    enclose(sep, None, gap + ls - s["hi"], gap + ls - s["lo"], F(1, 2), "separation")
    check(sep >= P["d_safe"], "separation below safe minimum")
    cap = at_set(C["R"] + P["r_per_m"] * P["x_cap"]) + C["P_load"]
    eq(b["p_cap"], cap, "regen cap")
    bus(C["R"], C["P_load"], cap)
    check(num(b["stop_hi"]) <= P["x_cap"], "feeder length cap")
    check(C["b"] * P["rot"] * C["m"] > 0 and cap < at_max(C["R"] + P["r_per_m"] * P["x_cap"]) + C["P_load"],
          "bounded schedule trips")
    e = regen_bounds(s, s, C["m"], C["m"], cap / P["eta"], P["v_cut"])
    enclose(num(b["regen_kj_lo"]), num(b["regen_kj_hi"]), e[0], e[1], F(100), "regen energy")
    ke = C["m"] * P["rot"] * P["v0"] ** 2 / 2000
    eq(b["kinetic_kj"], ke, "kinetic energy")
    pe = C["m"] * P["g"] * sin_t(C["q"]) / 1000
    eq(b["potential_kj_lo"], pe * num(b["stop_lo"]), "potential lo")
    eq(b["potential_kj_hi"], pe * num(b["stop_hi"]), "potential hi")
    d = drag_bounds(s)
    enclose(num(b["drag_kj_lo"]), num(b["drag_kj_hi"]), d[0], d[1], F(20), "drag energy")
    # friction work follows from the exact energy identity
    fr = (ke + pe * s["lo"] - d[1] - e[1], ke + pe * s["hi"] - d[0] - e[0])
    enclose(num(b["friction_kj_lo"]), num(b["friction_kj_hi"]), fr[0], fr[1], F(250), "friction energy")
    eq(c["trap_penalty_lo"], num(o["stop_lo"]) - num(b["stop_hi"]), "trap penalty")
    check(num(c["trap_penalty_lo"]) > 0, "trap not proved")
    check(cap < at_max(C["R"] + P["r_per_m"] * t["hi"]) + C["P_load"],
          "higher power before trip not proved")


def verify2(c):
    keys(c, "cert title spec corridor gap lead_decel lead_stop P_load_feeder_axis brackets sha256", "cert 2")
    check(c["cert"] == "2" and c["title"] == "sharp survival cliffs", "label")
    check(c["spec"] == SPEC, "spec mismatch")
    check(c["corridor"] == CORRIDOR, "corridor mismatch")
    al = lead_bound(C["m"])
    ls = P["v0"] ** 2 / (2 * al)
    eq(c["lead_decel"], al, "lead deceleration")
    eq(c["lead_stop"], ls, "lead stop")
    gap = num(c["gap"])
    check(gap == 447, "corridor gap")
    check(c["P_load_feeder_axis"] == LOAD, "neighbour load")
    br = c["brackets"]
    check(isinstance(br, list) and all(isinstance(z, dict) for z in br) and [z.get("axis") for z in br] ==
          ["mu_patch", "initial_gap", "feeder_resistance"], "bracket axes")
    for z in br:
        keys(z, "axis fail safe rel_width fail_stop_lo fail_clearance_hi safe_stop_hi safe_clearance_lo "
                "fail_trips safe_trips", "bracket")
        bad, good, name = num(z["fail"]), num(z["safe"]), z["axis"]
        check(bad > 0 and good > 0 and bad != good, "bracket values")
        eq(z["rel_width"], abs(bad - good) / max(bad, good), "relative width")
        check(num(z["rel_width"]) <= F(1, 256), "bracket too wide")
        check((bad > good) == (name == "feeder_resistance"), "bracket orientation")
        res = []
        for val in (bad, good):
            mu = val if name == "mu_patch" else C["mu"]
            trip = {"mu_patch": None, "initial_gap": (C["R"], C["P_load"]),
                    "feeder_resistance": (val, F(LOAD))}[name]
            res.append(run(C["q"], C["m"], C["ps"], C["pe"], mu, C["b"], F(1), C["q"], 8, trip=trip))
        rb, rg = res
        for r, val in zip(res, (bad, good)):
            corridor_run(r, val if name == "initial_gap" else gap, val if name == "mu_patch" else C["mu"])
        if name == "mu_patch":
            bus(C["R"], F(0), at_set(C["R"] + P["r_per_m"] * P["x_cap"]))
            check(good < P["mu_dry"] and P["g"] * cos_t(C["q"]) * bad > P["g"] * sin_t(C["q"]),
                  "friction crossing not transverse at stop")
        elif name == "initial_gap":
            bus(C["R"], F(0))
            check(rb["tripped"] and rg["tripped"], "gap axis must use the trip schedule")
        else:
            bus(bad, F(LOAD))
        gb, gg = (bad, good) if name == "initial_gap" else (gap, gap)
        enclose(num(z["fail_stop_lo"]), None, rb["lo"], rb["hi"], F(3, 2), name + " fail stop")
        enclose(None, num(z["safe_stop_hi"]), rg["lo"], rg["hi"], F(3, 2), name + " safe stop")
        eq(z["fail_clearance_hi"], gb + ls - num(z["fail_stop_lo"]), "fail clearance")
        eq(z["safe_clearance_lo"], gg + ls - num(z["safe_stop_hi"]), "safe clearance")
        check(num(z["fail_clearance_hi"]) < P["d_safe"], "failure not proved")
        check(num(z["safe_clearance_lo"]) >= P["d_safe"], "safety not proved")
        check(z["fail_trips"] is rb["tripped"] and z["safe_trips"] is rg["tripped"], "trip flags")
        if name == "feeder_resistance":
            check(rb["tripped"] and rg["clear"], "trip bifurcation not proved")
            check(num(z["fail_clearance_hi"]) < 0, "collision side not proved")
            jump(bad, good, rb, gap + ls)


def partition(cells, box):
    """volume sum + containment + pairwise disjoint interiors => the cells cover the box"""
    ax = ("mu", "q", "m", "R")
    box = dict(box, R=RBOX)
    b = {k: (num(box[k][0]), num(box[k][1])) for k in ax}
    rows = []
    for c in cells:
        row = []
        for k in ax:
            check(isinstance(c[k], list) and len(c[k]) == 2, "cell interval")
            row.append((num(c[k][0]), num(c[k][1])))
        rows.append(tuple(row))
    return _grid(tuple(rows), tuple(b.items()))


@lru_cache(maxsize=8)
def _grid(iv, bounds):
    # Only immutable, canonical intervals enter the cache.
    b = dict(bounds)
    ax = tuple(b)
    vol = F(0)
    for row in iv:
        v = F(1)
        for k, (lo, hi) in zip(ax, row):
            check(b[k][0] <= lo < hi <= b[k][1], "cell outside box")
            v *= hi - lo
        vol += v
    whole = F(1)
    for low, high in b.values():
        whole *= high - low
    check(vol == whole == F(64, 25), "cell volumes do not sum to the box volume")
    check(len(iv) == len(set(iv)), "repeated cell")
    # Closed intervals cover every face. Verify each Cartesian product
    # explicitly as well, including the shared boundary planes.
    axes = []
    for key, n in zip(ax, (8, 4, 4, 1)):
        low, high = b[key]
        h = (high - low) / n
        axes.append([(low + i*h, low + (i+1)*h) for i in range(n)])
    expected = {(x, y, z, r) for x in axes[0] for y in axes[1] for z in axes[2] for r in axes[3]}
    check(set(iv) == expected, "unexpected cell grid")
    return tuple(row[:3] for row in iv)


def pick(cells, iv, shard):
    """dynamic replay order: shard (i, n) takes every n-th cell starting at i"""
    i, n = shard
    return list(zip(cells, iv))[i::n]


def verify3(c, shard=(0, 1)):
    keys(c, "cert title spec box patch R_box P_load T_load R_worst p_cap_coordinated p_cap_uncoordinated "
            "cells summary sha256", "cert 3")
    check(c["cert"] == "3" and c["title"] == "coordinated-receptivity adhesion-aware envelope", "label")
    check(c["spec"] == SPEC and c["box"] == BOX and c["patch"] == PATCH and c["R_box"] == RBOX, "scenario")
    check(c["P_load"] == LOAD and c["T_load"] == TLOAD, "neighbour load")
    rw = F(RBOX[1]) + P["r_per_m"] * P["x_cap"]
    load = F(LOAD)
    eq(c["R_worst"], rw, "worst feeder resistance")
    pn, pc = at_set(rw), at_set(rw) + load
    eq(c["p_cap_uncoordinated"], pn, "uncoordinated cap")
    eq(c["p_cap_coordinated"], pc, "coordinated cap")
    # V <= Vset < Vmax for all R <= rw while regen <= cap ; V >= Vmin when the neighbour draws alone
    check(rw * (pc - load) == P["Vset"] * (P["Vset"] - P["V0"]) and P["Vset"] < P["Vmax"], "overvoltage")
    check(rw * load <= P["Vmin"] * (P["V0"] - P["Vmin"]), "undervoltage")
    a, b = F(PATCH[0]), F(PATCH[1])
    bus(F(RBOX[1]), load, pc)
    bus(F(RBOX[1]), F(0), pn)
    # Subtract the two bus equations (with and without the braking
    # injection at the same R and load). Source savings per injected watt
    # = V0/(V+V_without-V0). With load this is >= V0/Vmax. Alone it is <= 1.
    check(2 * P["Vmin"] > P["V0"], "nonpositive incremental power denominator")
    # Even the lightest train on the most receptive unloaded feeder trips
    # by full build. Credit it all permissible injection up to that time.
    build = P["t_react"] + P["t_build"]
    mmin, qmax = F(BOX["m"][0]), F(BOX["q"][1])
    check(P["v0"] + build * P["g"] * sin_t(qmax) / P["rot"] <= 41 and
          build * 41 < a and P["b"] <= ceiling(F(0), a, b, F(BOX["mu"][0]), qmax), "dry build")
    vlow = P["v0"] - build * lead_bound(mmin)
    check(vlow > P["v_cut"] and P["eta"] * mmin * P["b"] * vlow > at_max(F(RBOX[0])),
          "all-cell trip deadline")
    et = at_max(F(RBOX[0])) * P["t_build"] / 1000
    # Rate of increase of total specific effort when leaving the patch.
    check(P["kappa"] * P["g"] * (P["mu_dry"] - F(BOX["mu"][0])) / P["L"] * 41 <= P["b"] / P["tau_ramp"], "blend rate")
    cells = c["cells"]
    check(isinstance(cells, list) and len(cells) == CELL_COUNT, "cell count")
    names = ("mu q m R stop_hi base_uniform_stop_lo base_trip_stop_lo trains_per_hour gain_vs_uniform "
             "gain_vs_trip regen_mech_kj_lo base_regen_mech_kj_hi traction_kj net_energy_cut net_energy_cut_vs_trip")
    for z in cells:
        keys(z, names, "cell")
    iv = partition(cells, c["box"])
    off = P["L"] + P["d_safe"]
    drag = P["c0"] + P["c1"] * P["v0"] + P["c2"] * P["v0"] ** 2
    # exact algebra first (cheap), dynamics second
    for z, (mu, q, m) in zip(cells, iv):
        x, xu, xt = num(z["stop_hi"]), num(z["base_uniform_stop_lo"]), num(z["base_trip_stop_lo"])
        check(0 < x <= P["x_cap"], "stop within feeder cap")
        eq(z["trains_per_hour"], 3600 * P["v0"] / (off + x), "throughput")
        eq(z["gain_vs_uniform"], (off + xu) / (off + x) - 1, "gain vs uniform")
        eq(z["gain_vs_trip"], (off + xt) / (off + x) - 1, "gain vs trip")
        check(num(z["gain_vs_uniform"]) > 0 and num(z["gain_vs_trip"]) > 0, "no throughput gain")
        tr = (m[1] * P["rot"] * P["v0"] ** 2 / 2 + drag * P["X_acc"]) / P["eta_tr"] / 1000
        eq(z["traction_kj"], tr, "traction energy")
        eo = num(z["regen_mech_kj_lo"]) * P["eta"] * P["V0"] / P["Vmax"]
        eb = num(z["base_regen_mech_kj_hi"]) * P["eta"]
        # For common traction T and source credits A > B, (A-B)/(T-B)
        # decreases with T and B provided T > A. Substitute the lower A
        # first. If actual T < that lower bound the cut is already >= 1.
        tr_min = m[0] * P["rot"] * P["v0"] ** 2 / (2000 * P["eta_tr"])
        check(tr_min > max(eb, et) and tr > eo > max(eb, et) and eb > 0, "no energy gain")
        eq(z["net_energy_cut"], (eo - eb) / (tr - eb), "net energy cut")
        eq(z["net_energy_cut_vs_trip"], (eo - et) / (tr - et), "trip energy cut")
    s = c["summary"]
    keys(s, "cells min_gain_vs_uniform min_gain_vs_trip min_net_energy_cut min_net_energy_cut_vs_trip min_trains_per_hour max_stop_hi", "summary")
    eq(s["cells"], len(cells), "summary cells")
    for k, f, src in (("min_gain_vs_uniform", min, "gain_vs_uniform"), ("min_gain_vs_trip", min, "gain_vs_trip"),
                      ("min_net_energy_cut", min, "net_energy_cut"),
                      ("min_net_energy_cut_vs_trip", min, "net_energy_cut_vs_trip"), ("min_trains_per_hour", min, "trains_per_hour"),
                      ("max_stop_hi", max, "stop_hi")):
        eq(s[k], f(num(z[src]) for z in cells), "summary " + k)
    for z, (mu, q, m) in pick(cells, iv, shard):
        kap = P["kappa"]
        top = run(q[1], m[1], a, b, mu[0], P["b"], kap, q[1], 1)
        bot = run(q[0], m[0], a, b, mu[0], P["b"], kap, q[1], 1)
        enclose(None, num(z["stop_hi"]), top["lo"], top["hi"], F(2), "controller stop")
        check(max(top["step_hi"]) <= 41 ** 2 * U, "blend speed")
        # Each law is affine in the fraction on the patch before clipping.
        # Check the two vertices, hence also every overlap in [0,L].
        for pos in (a, a + P["L"]):
            actual = ceiling(pos, a, b, mu[0], q[1])
            check(min(P["b"], kap * actual) <= F(9, 10) * actual and
                  actual <= ceiling(pos, a, b, mu[1], q[0]), "slide margin")
        dem = kap * mu[0] * P["g"] * cos_t(q[1])
        bu = run(q[1], m[1], a, b, P["mu_dry"], dem, F(1), q[1], 1)
        enclose(num(z["base_uniform_stop_lo"]), None, bu["lo"], bu["hi"], F(5), "uniform baseline stop")
        bt = run(q[1], m[1], a, b, mu[0], P["b"], F(1), q[1], 2, trip=(F(RBOX[1]), F(0)))
        check(bt["tripped"], "baseline trip not proved")
        enclose(num(z["base_trip_stop_lo"]), None, bt["lo"], bt["hi"], F(4), "tripping baseline stop")
        e = regen_bounds(top, bot, m[0], m[1], pc / P["eta"], P["v_cut"])
        claim = num(z["regen_mech_kj_lo"])
        check(claim <= e[0], "regen energy not proved")
        check(e[0] - claim <= e[0] / 75, "regen energy slack")
        # Uniform effort is independent of x. At equal time the scalar
        # speed ODE is ordered by grade and mass. Both m*v and the cutoff
        # indicator are largest at this corner, including after the slow
        # run stops. Corner energy therefore bounds every baseline run.
        check(dem <= ceiling(a + P["L"], a, b, mu[0], q[1]) and
              dem > P["g"] * sin_t(q[1]) and bu["hi"] <= P["x_cap"], "uniform regime")
        eb = regen_bounds(bu, bu, m[1], m[1], pn / P["eta"], P["v_cut"])
        enclose(None, num(z["base_regen_mech_kj_hi"]), eb[0], eb[1], eb[0] / 40, "baseline regen")
        # the neighbour load must outlast regeneration for every member of the cell:
        # t(x) <= t_bot(x) until the slow run reaches v_cut, then speed <= v_top with decel >= c_min - G
        n = max(i for i, w in enumerate(bot["wl"]) if w >= dn(P["v_cut"] ** 2))
        cl, _, last = top["c"]
        least = F(min(cl[min(n, last):]), U) - P["g"] * sin_t(q[1]) / P["rot"]
        check(least > 0 and F(top["tl"][n], U) >= P["t_react"] + P["t_build"], "terminal deceleration")
        check(F(bot["th"][n], U) + F(v_up(top["wh"][n]), U) / least <= F(TLOAD), "neighbour load window")


def speed_limit_for_stop(X, m, q, mu, a, b):
    """Passive braking and stopping by X imply v <= 41, even with arbitrary coasting."""
    k, g = P["rot"], P["g"]
    gravity = g * sin_t(q)
    # First bound speed by dropping all resistance and braking.
    check(P["v0"] ** 2 + 2 * gravity * X / k <= 44 ** 2, "coast ceiling")
    cut = F(260)
    check(cut <= a and b + P["L"] <= X and b - a >= P["L"], "remaining work geometry")
    check(P["v0"] ** 2 + 2 * gravity * cut / k <= 41 ** 2, "early speed")
    # From cut on, bound residual kinetic energy by the *remaining*
    # maximum net work. The overlap fraction integrates to b-a. Its
    # integrand is positive even on the plateau, so cut is conservative.
    dry = g * cos_t(q) * P["mu_dry"]
    missing = g * cos_t(q) * (P["mu_dry"] - mu) * (b - a)
    work = (dry + davis(F(44)) / m - gravity) * (X - cut) - missing
    check(g * cos_t(q) * mu > gravity and 2 * work / k <= 41 ** 2, "late speed")


def verify4(c, cert3, shard=(0, 1)):
    keys(c, "cert title spec box patch R_box cells dissipation summary sha256", "cert 4")
    check(c["cert"] == "4" and c["title"] == "universal headway and dissipation floor", "label")
    check(c["spec"] == SPEC and c["box"] == BOX and c["patch"] == PATCH and c["R_box"] == RBOX, "scenario")
    cells = c["cells"]
    check(isinstance(cells, list) and len(cells) == CELL_COUNT, "cell count")
    for z in cells:
        keys(z, "mu q m R floor_stop_lo floor_stop_hi headway_floor_s achieved_fraction", "cell")
    iv = partition(cells, c["box"])
    ours = {json.dumps([z["mu"], z["q"], z["m"]]): z for z in cert3["cells"]}
    off = P["L"] + P["d_safe"]
    a, b = F(PATCH[0]), F(PATCH[1])
    for z in cells:
        mate = ours.get(json.dumps([z["mu"], z["q"], z["m"]]))
        check(mate is not None, "no matching controller cell")
        lo = num(z["floor_stop_lo"])
        eq(z["headway_floor_s"], (off + lo) / P["v0"], "headway floor")
        eq(z["achieved_fraction"], (off + lo) / (off + num(mate["stop_hi"])), "achieved fraction")
        check(0 < num(z["achieved_fraction"]) < 1, "fraction range")
    s = c["summary"]
    keys(s, "cells min_achieved_fraction max_achieved_fraction min_headway_floor_s max_headway_floor_s", "summary")
    eq(s["cells"], len(cells), "summary cells")
    for k in ("achieved_fraction", "headway_floor_s"):
        vals = [num(z[k]) for z in cells]
        eq(s["min_" + k], min(vals), "summary min " + k)
        eq(s["max_" + k], max(vals), "summary max " + k)
    d = c["dissipation"]
    keys(d, "mu q m kinetic_kj uncoordinated coordinated controller_dissipation_kj_hi separation_kj", "dissipation")
    mu, q, m = F(BOX["mu"][0]), F(BOX["q"][1]), F(BOX["m"][1])
    eq(d["mu"], mu, "corner mu")
    eq(d["q"], q, "corner q")
    eq(d["m"], m, "corner m")
    ke = m * P["rot"] * P["v0"] ** 2 / 2000
    eq(d["kinetic_kj"], ke, "kinetic energy")
    hard = [z for z in cert3["cells"] if num(z["mu"][0]) == mu and num(z["q"][1]) == q and num(z["m"][1]) == m]
    check(len(hard) == 1, "corner cell")
    xh = num(hard[0]["stop_hi"])
    # A passive controller obeys 0 <= F/m <= rho(t)*adhesion(x).
    # Full adhesion minimises w and maximises arrival time at each x,
    # hence maximises BOTH bounds on recoverable force: rho*c and pm/v.
    check(P["g"] * P["mu_dry"] < F(10), "full adhesion envelope clipped")
    env = run(q, m, a, b, mu, F(10), F(1), q, 4)
    for name, R, load, within in (("uncoordinated", F(RBOX[0]), F(0), xh), ("coordinated", F(RBOX[1]), F(LOAD), None)):
        z = d[name]
        keys(z, "R P_load within p_mech_max floor_stop_lo floor_stop_hi recoverable_env_kj_hi tail_kj drag_kj floor_kj "
                "floor_share_of_kinetic", name)
        eq(z["R"], R, "floor R")
        eq(z["P_load"], load, "floor load")
        pm = (at_max(R) + load) / P["eta"]
        eq(z["p_mech_max"], pm, "mechanical regen ceiling")
        xl, X = num(z["floor_stop_lo"]), num(z["within"])
        xu = num(z["floor_stop_hi"])
        enclose(xl, xu, env["lo"], env["hi"], F(3, 2), "corner floor stop")
        check(X == (within if within is not None else xu * F(21, 20)), "distance class")
        check(X >= xu, "tail coverage")
        speed_limit_for_stop(X, m, q, mu, a, b)
        rec = num(z["recoverable_env_kj_hi"])
        e = regen_bounds(env, env, m, m, pm, F(0))
        enclose(None, rec, e[0], e[1], e[0] / 100, "recoverable energy")
        drag = (P["c0"] + P["c1"] * 41 + P["c2"] * 41 ** 2) * X / 1000
        tail = m * P["mu_dry"] * P["g"] * cos_t(q) * (X - xl) / 1000
        eq(z["drag_kj"], drag, "drag allowance")
        eq(z["tail_kj"], tail, "tail allowance")
        fk = ke + m * P["g"] * sin_t(q) * xl / 1000 - drag - rec - tail
        eq(z["floor_kj"], fk, "dissipation floor")
        eq(z["floor_share_of_kinetic"], fk / ke, "floor share")
        check(fk > 0, "vacuous dissipation floor")
    od = ke + m * P["g"] * sin_t(q) * xh / 1000 - num(hard[0]["regen_mech_kj_lo"])
    eq(d["controller_dissipation_kj_hi"], od, "controller dissipation")
    eq(d["separation_kj"], num(d["uncoordinated"]["floor_kj"]) - od, "separation")
    check(num(d["separation_kj"]) > 0, "coordination necessity not proved")
    for z, (mu, q, m) in pick(cells, iv, shard):
        r = run(q[1], m[1], a, b, mu[0], F(10), F(1), q[1], 1)
        enclose(num(z["floor_stop_lo"]), num(z["floor_stop_hi"]), r["lo"], r["hi"], F(5, 2), "floor stop")


NAMES = ("cert1_blindness_trap", "cert2_cliffs", "cert3_envelope", "cert4_floor")


def parse_json(text):
    def unique(pairs):
        obj = {}
        for key, value in pairs:
            check(key not in obj, "duplicate JSON key")
            obj[key] = value
        return obj

    def bad_number(_):
        raise Reject("JSON numbers forbidden")

    try:
        return json.loads(text, object_pairs_hook=unique, parse_float=bad_number,
                          parse_int=bad_number, parse_constant=bad_number)
    except (ValueError, RecursionError) as exc:
        raise Reject("malformed JSON") from exc


def load(folder):
    out = {}
    for n in NAMES + ("pins",):
        with open(os.path.join(folder, n + ".json"), encoding="utf-8") as fh:
            out[n] = parse_json(fh.read())
    keys(out["pins"], " ".join(NAMES), "pins")
    return out


def _verify_slice(certs, pins=None, only=NAMES, shard=(0, 1)):
    """Internal worker. A slice can reject but cannot certify the bundle."""
    physics_common()
    check(isinstance(certs, dict) and set(certs) in (set(NAMES), set(NAMES + ("pins",))), "bundle schema")
    if pins is not None:
        keys(pins, " ".join(NAMES), "pins")
    for n in NAMES:
        check(isinstance(certs[n], dict) and certs[n].get("sha256") == digest_of(certs[n]), "digest " + n)
        if pins is not None:
            check(pins[n] == certs[n]["sha256"], "pinned digest " + n)
    try:
        for n in only:
            {NAMES[0]: verify1, NAMES[1]: verify2, NAMES[2]: lambda c: verify3(c, shard),
             NAMES[3]: lambda c: verify4(c, certs[NAMES[2]], shard)}[n](certs[n])
    except (KeyError, TypeError, ValueError, IndexError, ArithmeticError) as exc:
        raise Reject("malformed certificate data") from exc


def verify_all(certs, pins=None):
    """Check every certificate and every cell. Cert 4 depends on verified Cert 3 bounds."""
    _verify_slice(certs, pins)


def _job(arg):
    d, n, shard = arg
    try:
        _verify_slice(d, d["pins"], only=(n,), shard=shard)
        return n, None
    except Reject as e:
        return n, str(e)


def main():
    import multiprocessing
    here = os.path.dirname(os.path.abspath(__file__))
    folder = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "certs")
    try:
        data = load(folder)
    except (Reject, OSError, UnicodeError) as e:
        print("REJECTED:", e)
        return 1
    # Workers share one input snapshot. Every residue occurs exactly once.
    jobs = [(data, n, (i, count)) for n, count in zip(NAMES, (1, 1, 16, 4)) for i in range(count)]
    workers = int(os.environ.get("RAILCERT_JOBS", "0")) or min(12, os.cpu_count() or 1)
    with multiprocessing.get_context("fork").Pool(workers) as p:
        res = p.map(_job, jobs, 1)
    bad = 0
    for n in NAMES:
        errs = sorted({e for a, e in res if a == n and e is not None})
        bad += len(errs)
        print("%-24s %s" % (n, "REJECTED: " + errs[0] if errs else "VERIFIED"))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
