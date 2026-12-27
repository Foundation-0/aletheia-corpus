"""Exact rational TIME-DOMAIN engine for coupled braking, adhesion and DC catenary dynamics.

All arithmetic is int / Fraction. State enclosures are kept as integers scaled by 2**SB and
every operation is rounded outward. Method (Mueller differential inequalities):

  x' = v,   v' = -rho(t) c(x) - D(v) + G        (all terms divided by the rotary inertia factor)

  * rho is piecewise linear in t with breakpoints on the time grid, so its step integral is exact;
  * c(x) = min(b, kappa g cos(theta) mu_eff(x)) where mu_eff averages the adhesion under the train
    (fraction of train length standing on the low-adhesion patch); it is bounded over the whole
    x-range reachable during the step;
  * D(v) is increasing in v, so it is bounded at the a-priori step end points.
Hence v_lo <= v <= v_hi and x_lo <= x <= x_hi hold at every real t, not only at grid nodes.
"""
from fractions import Fraction as Q
import hashlib
import json
import os
import sys

SB = 40
ONE = 1 << SB


class Fail(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Fail(msg)


def fl(q):
    return (q.numerator << SB) // q.denominator


def cl(q):
    return -((-q.numerator << SB) // q.denominator)


def unfx(n):
    return Q(n, ONE)


SPEC = {
    "g": Q(981, 100), "v0": Q(40), "L": Q(200), "rot": Q(27, 25),
    "c0": Q(2500), "c1": Q(60), "c2": Q(6),
    "mu_dry": Q(13, 100), "t_react": Q(1), "t_build": Q(1),
    "tau_dead": Q(3, 2), "tau_ramp": Q(1),
    "V0": Q(3450), "Vmax": Q(3600), "Vset": Q(3590), "Vmin": Q(2000),
    "eta": Q(9, 10), "eta_tr": Q(17, 20), "v_cut": Q(5), "r_per_m": Q(1, 50000),
    "kappa": Q(9, 10), "b": Q(11, 10), "d_safe": Q(10), "x_cap": Q(4000),
    "X_acc": Q(1000), "a_nom": Q(9, 10),
}


def trig(q):
    return 2 * q / (1 + q * q), (1 - q * q) / (1 + q * q)


def trip_power(R):
    """Net injected power at which the bus root of V(V-V0)/R = P equals Vmax."""
    return SPEC["Vmax"] * (SPEC["Vmax"] - SPEC["V0"]) / R


def set_power(R):
    return SPEC["Vset"] * (SPEC["Vset"] - SPEC["V0"]) / R


def simulate(q, m, patch, b, kappa, dtinv=64, regen_first=None, pmech=None, qcos=None, vcut=None,
             lead=None):
    """Enclose one braking run. q, m: (lo, hi) intervals. patch: (start, end, mu).

    regen_first: None, or (R, P_load): the whole brake effort is regenerative until the bus trips.
    pmech: mechanical regen power cap for the energy integral.
    qcos: half-angle tangent used in the commanded adhesion ceiling (defaults to q hi).
    lead: (initial clear gap, constant lead deceleration) to certify separation at every t.
    """
    S = SPEC
    k = S["rot"]
    qlo, qhi = q
    mlo, mhi = m
    ps, pe, mup = patch
    cosc = trig(qhi if qcos is None else qcos)[1]
    Glo, Ghi = fl(S["g"] * trig(qlo)[0] / k), cl(S["g"] * trig(qhi)[0] / k)
    blo, bhi = fl(b / k), cl(b / k)
    base = kappa * S["g"] * cosc / k
    k0lo, k0hi = fl(base * S["mu_dry"]), cl(base * S["mu_dry"])
    slope = base * (S["mu_dry"] - mup) / S["L"]
    k1lo, k1hi = fl(slope), cl(slope)
    dl = [fl(S[c] / (mhi * k)) for c in ("c0", "c1", "c2")]
    dh = [cl(S[c] / (mlo * k)) for c in ("c0", "c1", "c2")]
    PS, PE, LL = fl(ps), fl(pe), fl(S["L"])
    plateau = min(LL, PE - PS)
    p1, p2 = PS + plateau, PS + max(LL, PE - PS)

    def ov(x):
        o = min(x, PE) - max(x - LL, PS)
        return o if o > 0 else 0

    def crange(x1, x2):
        o1, o2 = ov(x1), ov(x2)
        omax = plateau if (x1 <= p2 and x2 >= p1) else max(o1, o2)
        omin = min(o1, o2)
        lo = min(blo, k0lo - ((k1hi * omax >> SB) + 1))
        hi = min(bhi, k0hi - (k1lo * omin >> SB))
        return lo, hi

    n_r, n_b = S["t_react"] * dtinv, S["t_build"] * dtinv
    n_d, n_p = S["tau_dead"] * dtinv, S["tau_ramp"] * dtinv
    need(all(z.denominator == 1 for z in (n_r, n_b, n_d, n_p)), "grid alignment")
    n_r, n_b, n_d, n_p = int(n_r), int(n_b), int(n_d), int(n_p)

    need(0 <= qlo <= qhi and 0 < mlo <= mhi and 0 < mup <= S["mu_dry"], "parameter box")
    need(all(unfx(fl(x)) == x for x in (ps, pe, S["L"], S["v0"])), "fixed-point geometry")
    need(n_b > 0 and n_p > 0 and Glo >= 0 and slope >= 0, "brake regime")

    xl = xh = 0
    vl = vh = fl(S["v0"])
    amax = min(bhi, k0hi) + dh[0] + (dh[1] + dh[2] * 50) * 50
    T1 = T2 = None
    elo = ehi = blo_w = bhi_w = dlo_w = dhi_w = 0
    vmaxseen = vh
    if pmech is not None:
        need(not regen_first, "energy integral requires uninterrupted blend")
        plo, phi = fl(pmech / 1000), cl(pmech / 1000)
        mlk, mhk = mlo * k / 1000, mhi * k / 1000
        mlkn, mlkd, mhkn, mhkd = mlk.numerator, mlk.denominator, mhk.numerator, mhk.denominator
        cut = S["v_cut"] if vcut is None else vcut
        vc = fl(cut)
        need(unfx(vc) == cut, "cutoff off grid")
    if regen_first:
        R0, pload = regen_first
        need(mlo == mhi and R0 > 0, "trip replay requires point mass and positive feeder")
        # Compare (eta*m*k*rho*c*v - load)*R(x) with Vmax*(Vmax-V0).
        # Clear the denominators once. Equality does not trip.
        gain = S["eta"] * mlo * k / (n_b * ONE ** 2)
        slope_R = S["r_per_m"] / ONE
        scale = gain.denominator * pload.denominator
        g1, g2 = int(gain * scale), int(pload * scale)
        rs = R0.denominator * slope_R.denominator
        r0, r1 = int(R0 * rs), int(slope_R * rs)
        limit = S["Vmax"] * (S["Vmax"] - S["V0"]) * rs * scale
        need(limit.denominator == 1, "trip scaling")
        limit = int(limit)
    if lead:
        gap, alead = lead
        lt = S["v0"] / alead
        ls = S["v0"] ** 2 / (2 * alead)
        minsep = None
    stop_lo = None
    i = 0
    while True:
        need(i < 400 * dtinv, "no stop")
        # Linear ramp endpoints on a time step. While the switch is uncertain
        # the full original ramp bounds effort above and zero bounds it below.
        if T2 is None:
            den = n_b
            h0, h1 = min(max(i - n_r, 0), den), min(max(i + 1 - n_r, 0), den)
            l0, l1 = (h0, h1) if T1 is None else (0, 0)
        else:
            den = n_p
            u, v = i - T2 - n_d, i - T1 - n_d
            l0, l1 = min(max(u, 0), den), min(max(u + 1, 0), den)
            h0, h1 = min(max(v, 0), den), min(max(v + 1, 0), den)
        gv = vh + Ghi // dtinv + 1
        need(gv <= 50 * ONE, "drag speed bound")
        xb = xh + gv // dtinv + 1
        clo, chi = crange(xl, xb)
        # Scalar comparison paths start at vh and vl. Their speeds lie
        # respectively above va and below vb until stopping.
        va, vb = max(vh - amax // dtinv - 1, 0), vl + Ghi // dtinv + 1
        dlow = dl[0] + ((dl[1] + (dl[2] * va >> SB)) * va >> SB)
        dhi = dh[0] + ((dh[1] + (dh[2] * vb >> SB) + 1) * vb >> SB) + 1
        upper, lower = Ghi - dlow, Glo - dhi
        bmin = clo * (l0 + l1) // (2 * den)
        bmax = -(-chi * (h0 + h1) // (2 * den))
        nvh = vh - ((bmin - upper) // dtinv)
        nvl = vl + (lower - bmax) // dtinv
        if regen_first and T2 is None:
            if T1 is None and (g1 * h1 * chi * gv - g2) * (r0 + r1 * xb) > limit:
                T1 = i
                continue
            if T1 is not None:
                need(i <= T1 + n_d or (T1 + n_d >= n_r and n_p >= n_b), "ambiguous restart")
                if (g1 * h0 * crange(xl, xh)[0] * vl - g2) * (r0 + r1 * xl) > limit:
                    T2 = i
                    continue
        if pmech is not None:
            # The lower speed parabola is concave, so its minimum is at an
            # endpoint. A cutoff straddled by the step contributes zero below.
            ge = max(0, min(vl, nvl))
            flo = clo * l0 // den
            blo_w += flo * ge // dtinv >> SB
            bhi_w += (bmax * gv // dtinv >> SB) + 1
            dlo_w += (dl[0] + ((dl[1] + (dl[2] * ge >> SB)) * ge >> SB)) * ge // dtinv >> SB
            gd = dh[0] + ((dh[1] + (dh[2] * gv >> SB) + 1) * gv >> SB) + 1
            dhi_w += (gd * gv // dtinv >> SB) + 1
            if ge >= vc and ge > 0:
                f = flo * mlkn // mlkd
                elo += min(f * ge >> SB, plo) // dtinv
            if gv >= vc:
                # Integral of min(force*v, cap) <= min(integral, cap*dt).
                f = -(-bmax * mhkn // mhkd)
                ehi += min((f * gv >> SB) + 1, phi) // dtinv + 1
        vmaxseen = max(vmaxseen, gv)
        # Integrate acceleration twice. Integral of (1-u)*rho(u) on [0,1]
        # is (2*rho_left + rho_right)/6. Use the whole-step reach at a stop.
        scale_x = 6 * den * dtinv ** 2
        dxh = (6 * den * dtinv * vh + 3 * den * upper - clo * (2 * l0 + l1))
        nxh = xh - (-dxh // scale_x) if nvh > 0 else xb
        if stop_lo is None:
            if nvl <= 0:
                stop_lo = xl
                nvl = 0
                nxl = xl
            else:
                dxl = 6 * den * dtinv * vl + 3 * den * lower - chi * (2 * h0 + h1)
                nxl = xl + dxl // scale_x
        else:
            nxl, nvl = xl, 0
        if lead:
            t = Q(i, dtinv)
            lp = gap + (ls if t >= lt else S["v0"] * t - alead * t * t / 2)
            sep = lp - unfx(nxh)
            minsep = sep if minsep is None else min(minsep, sep)
        xl, xh, vl, vh = nxl, nxh, nvl, nvh
        i += 1
        if vh <= 0:
            break
    if stop_lo is None:
        stop_lo = xl
    out = {"lo": unfx(stop_lo), "hi": unfx(xh), "t_hi": Q(i, dtinv), "tripped": T2 is not None,
           "maybe": T1 is not None, "vmax": unfx(vmaxseen)}
    if T2 is not None:
        out["trip"] = (Q(T1, dtinv), Q(T2, dtinv))
    if pmech is not None:
        out["elo"], out["ehi"] = unfx(elo), unfx(ehi)
        out["brake"] = (unfx(blo_w) * mlk, unfx(bhi_w) * mhk)
        out["drag"] = (unfx(dlo_w) * mlk, unfx(dhi_w) * mhk)
    if lead:
        out["minsep"] = minsep
    return out


# ---------------------------------------------------------------- helpers for certificates
def gdn(x, d=16):
    return Q((x * d).__floor__(), d)


def gup(x, d=16):
    return Q((x * d).__ceil__(), d)


def enc(o):
    if isinstance(o, bool) or o is None or isinstance(o, str):
        return o
    if type(o) in (Q, int):
        o = Q(o)
        return "%d/%d" % (o.numerator, o.denominator)
    if isinstance(o, dict):
        return {a: enc(b) for a, b in o.items()}
    need(isinstance(o, (list, tuple)), "inexact or unknown type %s" % type(o))
    return [enc(a) for a in o]


def digest(body):
    return hashlib.sha256(json.dumps(body, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def lead_decel(m, q):
    """Deceleration no follower can exceed: dry ceiling plus drag at 41 m/s, no grade help."""
    S = SPEC
    return (S["mu_dry"] * S["g"] + (S["c0"] + S["c1"] * 41 + S["c2"] * 41 * 41) / m) / S["rot"]


CORR = {"m": Q(200000), "q": Q(1, 200), "ps": Q(300), "pe": Q(550), "mu": Q(6, 100),
        "R": Q(1, 2), "P_load": Q(0), "b": Q(1), "lead_mu_dry": Q(13, 50)}


def pt(z):
    return (z, z)


def scenario_witness():
    S, C = SPEC, CORR
    al = lead_decel(C["m"], C["q"])
    ls = S["v0"] ** 2 / (2 * al)
    patch = (C["ps"], C["pe"], C["mu"])
    xm = S["x_cap"]
    pcap = set_power(C["R"] + S["r_per_m"] * xm) + C["P_load"]
    trip = simulate(pt(C["q"]), pt(C["m"]), patch, C["b"], Q(1), 128, regen_first=(C["R"], C["P_load"]))
    need(trip["tripped"], "trip expected")
    atp = S["v0"] * (S["t_react"] + S["t_build"] / 2) + S["v0"] ** 2 / (2 * S["a_nom"])
    bnd0 = simulate(pt(C["q"]), pt(C["m"]), patch, C["b"], Q(1), 128)
    # clear gap midway between the two exact requirements
    gap = Q(((bnd0["hi"] + S["d_safe"] + trip["lo"]) / 2 - ls).__floor__())
    bnd = simulate(pt(C["q"]), pt(C["m"]), patch, C["b"], Q(1), 128, pmech=pcap / S["eta"], lead=(gap, al))
    # Allow one 1/8 m strip at maximum force on either side of the
    # cutoff. The verifier still requires exact containment of its sums.
    strip = C["m"] * C["b"] / 8000
    body = {
        "cert": "1", "title": "constant-deceleration blindness and regen over-demand trap",
        "spec": S, "corridor": C, "lead_decel": al, "lead_stop": ls, "gap": gap,
        "atp_distance": atp, "atp_margin": gap + ls - atp,
        "over_demand": {"stop_lo": gdn(trip["lo"]), "stop_hi": gup(trip["hi"]),
                        "trip_t_lo": trip["trip"][0] - Q(1, 128), "trip_t_hi": trip["trip"][1] + Q(1, 128),
                        "clearance_hi": gap + ls - gdn(trip["lo"])},
        "bounded": {"p_cap": pcap, "stop_lo": gdn(bnd["lo"]), "stop_hi": gup(bnd["hi"]),
                    "clearance_lo": gap + ls - gup(bnd["hi"]),
                    "min_separation_all_t": gdn(bnd["minsep"]),
                    "regen_kj_lo": gdn(bnd["elo"] - strip, 1),
                    "regen_kj_hi": gup(bnd["ehi"] + strip, 1),
                    "kinetic_kj": C["m"] * S["rot"] * S["v0"] ** 2 / 2000,
                    "potential_kj_lo": C["m"] * S["g"] * trig(C["q"])[0] * gdn(bnd["lo"]) / 1000,
                    "potential_kj_hi": C["m"] * S["g"] * trig(C["q"])[0] * gup(bnd["hi"]) / 1000,
                    "drag_kj_lo": gdn(bnd["drag"][0], 1),
                    "drag_kj_hi": gup(bnd["drag"][1], 1),
                    "friction_kj_lo": gdn(bnd["brake"][0] - bnd["ehi"], 1),
                    "friction_kj_hi": gup(bnd["brake"][1] - bnd["elo"], 1)},
        "trap_penalty_lo": gdn(trip["lo"]) - gup(bnd["hi"]),
    }
    return body


def cert1():
    body = scenario_witness()
    S = SPEC
    z = body["bounded"]
    need(z["regen_kj_lo"] + z["friction_kj_lo"] + z["drag_kj_lo"] <= z["kinetic_kj"] + z["potential_kj_hi"]
         and z["regen_kj_hi"] + z["friction_kj_hi"] + z["drag_kj_hi"] >= z["kinetic_kj"] + z["potential_kj_lo"],
         "energy ledger does not close")
    need(body["atp_margin"] >= 80, "ATP margin %s" % body["atp_margin"])
    need(body["over_demand"]["clearance_hi"] < 0, "no collision")
    need(body["bounded"]["min_separation_all_t"] >= S["d_safe"], "bounded unsafe")
    return body


def bracket(safe, fail, lo, hi, n, guard=0):
    """grid lo + (hi-lo) j/n ; j=0 is certified fail, j=n certified safe; shrink to a certified pair."""
    f = lambda j: lo + (hi - lo) * Q(j, n)
    need(fail(f(0)) and safe(f(n)), "bracket ends")
    a, b = 0, n
    while b - a > 1:                       # largest certified-fail index
        c = (a + b) // 2
        if fail(f(c)):
            a = c
        else:
            b = c
    p, r = a, n
    while r - p > 1:                       # smallest certified-safe index
        c = (p + r) // 2
        if safe(f(c)):
            r = c
        else:
            p = c
    a, r = a - guard, r + guard            # step outward so a coarser replay can confirm both sides
    need(fail(f(a)) and safe(f(r)), "guarded bracket ends")
    return f(a), f(r)


def cert2(c1):
    S, C = SPEC, CORR
    al = c1["lead_decel"]
    reach = c1["gap"] + c1["lead_stop"]
    D = 256

    def run(mu=C["mu"], R=C["R"], pl=C["P_load"], rf=True):
        return simulate(pt(C["q"]), pt(C["m"]), (C["ps"], C["pe"], mu), C["b"], Q(1), D,
                        regen_first=(R, pl) if rf else None)
    memo = {}

    def ex(**kw):
        key = tuple(sorted(kw.items()))
        if key not in memo:
            memo[key] = run(**kw)
        return memo[key]
    pad = Q(1, 16)
    ds = S["d_safe"]
    out = []

    def pack(name, bad, good, rbad, rgood, reachb, reachg):
        w = abs(good - bad) / max(good, bad)
        need(w <= Q(1, 256), "%s bracket %s" % (name, w))
        out.append({"axis": name, "fail": bad, "safe": good, "rel_width": w,
                    "fail_stop_lo": gdn(rbad["lo"]), "fail_clearance_hi": reachb - gdn(rbad["lo"]),
                    "safe_stop_hi": gup(rgood["hi"]), "safe_clearance_lo": reachg - gup(rgood["hi"]),
                    "fail_trips": rbad["tripped"], "safe_trips": rgood["tripped"]})
    # patch friction cliff for the bounded-regen (never tripping) schedule
    b, g = bracket(lambda u: reach - ex(mu=u, rf=False)["hi"] >= ds + pad,
                   lambda u: reach - ex(mu=u, rf=False)["lo"] < ds - pad, Q(3, 100), Q(8, 100), 2048)
    pack("mu_patch", b, g, ex(mu=b, rf=False), ex(mu=g, rf=False), reach, reach)
    # initial gap cliff for the over-demanding schedule
    r = ex()
    ls = c1["lead_stop"]
    b, g = bracket(lambda h: h + ls - r["hi"] >= ds + pad, lambda h: h + ls - r["lo"] < ds - pad,
                   Q(200), Q(1224), 4096)
    pack("initial_gap", b, g, r, r, b + ls, g + ls)
    # feeder resistance cliff: full regen with a 4 MW neighbour; below: no trip; above: trip
    pl = Q(4000000)
    b, g = bracket(lambda R: (lambda z: not z["maybe"] and reach - z["hi"] >= ds)(ex(R=R, pl=pl)),
                   lambda R: (lambda z: z["tripped"] and reach - z["lo"] < 0)(ex(R=R, pl=pl)),
                   Q(3, 10), Q(1, 10), 2048, guard=2)
    pack("feeder_resistance", b, g, ex(R=b, pl=pl), ex(R=g, pl=pl), reach, reach)
    return {"cert": "2", "title": "sharp survival cliffs", "spec": S, "corridor": C,
            "gap": c1["gap"], "lead_decel": al, "lead_stop": ls, "P_load_feeder_axis": pl, "brackets": out}


BOX = {"mu": (Q(5, 100), Q(9, 100), 8), "q": (Q(0), Q(1, 125), 4), "m": (Q(180000), Q(220000), 4)}
BPATCH = (Q(300), Q(550))
RBOX = (Q(2, 5), Q(3, 5))
PLOAD = Q(4000000)
TLOAD = Q(90)


def split(ax):
    lo, hi, n = ax
    return [(lo + (hi - lo) * Q(i, n), lo + (hi - lo) * Q(i + 1, n)) for i in range(n)]


def cell3(args):
    mu, q, m = args
    S = SPEC
    patch = BPATCH + (mu[0],)
    rmax = RBOX[1] + S["r_per_m"] * S["x_cap"]
    pc, pn = set_power(rmax) + PLOAD, set_power(rmax)
    qh, mh = pt(q[1]), pt(m[1])
    ours = simulate(qh, mh, patch, S["b"], S["kappa"], 64)
    box = simulate(q, m, patch, S["b"], S["kappa"], 32, pmech=pc / S["eta"])
    ba = S["kappa"] * S["g"] * trig(q[1])[1] * mu[0]
    basea = simulate(qh, mh, BPATCH + (S["mu_dry"],), ba, Q(1), 32, pmech=pn / S["eta"])
    baseb = simulate(qh, mh, patch, S["b"], Q(1), 64, regen_first=(RBOX[1], Q(0)))
    need(baseb["tripped"], "baseline B must trip")
    ceil = simulate(qh, mh, patch, Q(10), Q(1), 64)
    off = S["L"] + S["d_safe"]
    xo, xa, xb, xc = gup(ours["hi"]), gdn(basea["lo"]), gdn(baseb["lo"]), gdn(ceil["lo"])
    # Outward allowances for the independent 1 m baseline quadrature.
    xa -= Q(1, 16)
    reg, breg = gdn(box["elo"] - m[1] * S["b"] / 1000, 1), gup(basea["ehi"] * Q(129, 128), 1)
    eo = reg * S["eta"] * S["V0"] / S["Vmax"]
    ea = breg * S["eta"]
    # Full regen on this feeder must trip by the end of the build.
    # Give it a full second at the maximum permissible electrical power.
    et = trip_power(RBOX[0]) * S["t_build"] / 1000
    drag = S["c0"] + S["c1"] * S["v0"] + S["c2"] * S["v0"] ** 2
    tr = (m[1] * S["rot"] * S["v0"] ** 2 / 2 + drag * S["X_acc"]) / S["eta_tr"] / 1000
    need(eo > max(ea, et), "energy %s %s" % (eo, ea))
    c3 = {"mu": mu, "q": q, "m": m, "R": RBOX, "stop_hi": xo, "base_uniform_stop_lo": xa, "base_trip_stop_lo": xb,
          "trains_per_hour": 3600 * S["v0"] / (off + xo),
          "gain_vs_uniform": (off + xa) / (off + xo) - 1, "gain_vs_trip": (off + xb) / (off + xo) - 1,
          "regen_mech_kj_lo": reg, "base_regen_mech_kj_hi": breg,
          "traction_kj": tr, "net_energy_cut": 1 - (tr - eo) / (tr - ea),
          "net_energy_cut_vs_trip": (eo - et) / (tr - et)}
    c4 = {"mu": mu, "q": q, "m": m, "R": RBOX, "floor_stop_lo": xc, "floor_stop_hi": gup(ceil["hi"]),
          "headway_floor_s": (off + xc) / S["v0"], "achieved_fraction": (off + xc) / (off + xo)}
    return c3, c4


def pmap(fn, items):
    import multiprocessing
    ctx = multiprocessing.get_context("fork")
    with ctx.Pool(int(os.environ.get("RAILCERT_JOBS", "0")) or min(12, os.cpu_count() or 1)) as p:
        return p.map(fn, items, 1)


def cert34():
    S = SPEC
    cells = [(a, b, c) for a in split(BOX["mu"]) for b in split(BOX["q"]) for c in split(BOX["m"])]
    res = pmap(cell3, cells)
    r3, r4 = [r[0] for r in res], [r[1] for r in res]
    rmax = RBOX[1] + S["r_per_m"] * S["x_cap"]
    box = {k: v[:2] for k, v in BOX.items()}
    c3 = {"cert": "3", "title": "coordinated-receptivity adhesion-aware envelope", "spec": S, "box": box,
          "patch": BPATCH, "R_box": RBOX, "P_load": PLOAD, "T_load": TLOAD, "R_worst": rmax,
          "p_cap_coordinated": set_power(rmax) + PLOAD, "p_cap_uncoordinated": set_power(rmax),
          "cells": r3,
          "summary": {"cells": len(r3), "min_gain_vs_uniform": min(r["gain_vs_uniform"] for r in r3),
                      "min_gain_vs_trip": min(r["gain_vs_trip"] for r in r3),
                      "min_net_energy_cut": min(r["net_energy_cut"] for r in r3),
                      "min_net_energy_cut_vs_trip": min(r["net_energy_cut_vs_trip"] for r in r3),
                      "min_trains_per_hour": min(r["trains_per_hour"] for r in r3),
                      "max_stop_hi": max(r["stop_hi"] for r in r3)}}
    # dissipation floors at the hardest corner (light patch friction, steepest grade, heaviest train)
    mu, q, m = BOX["mu"][0], BOX["q"][1], BOX["m"][1]
    hard = [r for r in r3 if r["mu"][0] == mu and r["q"][1] == q and r["m"][1] == m][0]
    sn, cs = trig(q)
    ke = m * S["rot"] * S["v0"] ** 2 / 2000

    def floor(R, pl, X):
        pm = (trip_power(R) + pl) / S["eta"]
        env = simulate(pt(q), pt(m), BPATCH + (mu,), Q(10), Q(1), 128, pmech=pm, vcut=Q(0))
        # Publish a whole-kJ upper bound with an 80 kJ outward allowance
        # for the independent spatial sum, including its partial last step.
        rec, xlo = gup(env["ehi"], 1) + 80, gdn(env["lo"])
        xhi = gup(env["hi"])
        X = X or xhi * Q(21, 20)
        drag = (S["c0"] + S["c1"] * 41 + S["c2"] * 41 * 41) * X / 1000
        tail = m * S["mu_dry"] * S["g"] * cs * (X - xlo) / 1000
        diss = ke + m * S["g"] * sn * xlo / 1000 - drag - rec - tail
        need(diss > 0, "vacuous floor %s" % (diss / ke))
        return {"R": R, "P_load": pl, "within": X, "p_mech_max": pm, "floor_stop_lo": xlo, "floor_stop_hi": xhi,
                "recoverable_env_kj_hi": rec, "tail_kj": tail, "drag_kj": drag, "floor_kj": diss,
                "floor_share_of_kinetic": diss / ke}
    alone = floor(RBOX[0], Q(0), hard["stop_hi"])
    coord = floor(RBOX[1], PLOAD, None)
    ours_diss = ke + m * S["g"] * sn * hard["stop_hi"] / 1000 - hard["regen_mech_kj_lo"]
    need(ours_diss < alone["floor_kj"], "no dissipation separation")
    c4 = {"cert": "4", "title": "universal headway and dissipation floor", "spec": S, "box": box,
          "patch": BPATCH, "R_box": RBOX, "cells": r4,
          "dissipation": {"mu": mu, "q": q, "m": m, "kinetic_kj": ke, "uncoordinated": alone,
                          "coordinated": coord, "controller_dissipation_kj_hi": ours_diss,
                          "separation_kj": alone["floor_kj"] - ours_diss},
          "summary": {"cells": len(r4), "min_achieved_fraction": min(r["achieved_fraction"] for r in r4),
                      "max_achieved_fraction": max(r["achieved_fraction"] for r in r4),
                      "min_headway_floor_s": min(r["headway_floor_s"] for r in r4),
                      "max_headway_floor_s": max(r["headway_floor_s"] for r in r4)}}
    return c3, c4


NAMES = ("cert1_blindness_trap", "cert2_cliffs", "cert3_envelope", "cert4_floor")


def build(outdir):
    c1 = cert1()
    c2 = cert2(c1)
    c3, c4 = cert34()
    pins = {}
    os.makedirs(outdir, exist_ok=True)
    for name, body in zip(NAMES, (c1, c2, c3, c4)):
        body = enc(body)
        body["sha256"] = digest(body)
        pins[name] = body["sha256"]
        with open(os.path.join(outdir, name + ".json"), "w") as fh:
            fh.write(json.dumps(body, sort_keys=True, indent=1) + "\n")
    with open(os.path.join(outdir, "pins.json"), "w") as fh:
        fh.write(json.dumps(pins, sort_keys=True, indent=1) + "\n")
    return c1, c2, c3, c4


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    build(sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "certs"))
    print("engine: 4 certificates written")
