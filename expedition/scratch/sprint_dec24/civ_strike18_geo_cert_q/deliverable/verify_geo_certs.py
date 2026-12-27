#!/usr/bin/env python3
"""Independent verifier for the GeoCert-Q certificates.

Shares no code with the generator; uses int and fractions.Fraction only.  Everything a certificate
claims is re-derived here from the stored tubes and multipliers.  A claim is accepted only if it is
IMPLIED by the verifier's own bound and also TIGHT against it, so weakened claims are rejected too.

Usage: verify_geo_certs.py [--unpinned] [--dir CERT_DIR]
Exit status 0 only if all four certificates are accepted.
"""
import hashlib
import json
import multiprocessing
import os
import sys
from fractions import Fraction as Q

HERE = os.path.dirname(os.path.abspath(__file__))
NAMES = ("cert1", "cert2", "cert3", "cert4")
PINS = {
    "cert1": "f1c821a7b4bc25b995e4f53c87ba4653016d0744c6510a9be8406f8f59eec0c0",
    "cert2": "9f757dc2c3acf67b0a3c1732e13166f34d3c0888305e0fe027055f3c42dfee66",
    "cert3": "3b7e8c3319aa56440c0f3d0b47fa11fc6e5394e1df8b5a8f57e6be52a91af34e",
    "cert4": "f39718acab9f6383598d02a1c7c6e9fa5d895222601e09fad4f139bb84d59f46",
}
Z = 1 << 25             # node scale
DAY = 1024              # ticks per day
END = 3650
WORKERS = 12

# Plant constants, restated independently (t, day, MPa, C, MWh)
T_ROCK0, T_AMB = Q(190), Q(20)
CW = Q(42, 10) / 3600                         # MWh per tonne per K (4.2 kJ/kg/K)
FLOW = Q(864, 10)                             # t/day per kg/s
G_INJ, G_RES, G_WELL = Q(13, 10) * FLOW, Q(16, 10) * FLOW, 4 * FLOW
G_FAULT, G_LEAK, G_FLEAK = Q(2, 100) * FLOW, Q(2, 100) * FLOW, Q(4, 1000) * FLOW
S_RES, S_PROD, S_FAULT = 3000, 1000, 1500
C_FRAC, C_OUT, C_ROCK = 2000, 2000, 40000
HX, RECH = Q(6, 10) * 24, Q(5, 100) * 24      # 0.6 and 0.05 MW/K in MWh/day/K
TAU0, COH, SIG0, KTAU = Q(192, 10), 1, 35, Q(1, 100)
ETA, PUMP = Q(12, 100), 1 / (3600 * Q(95, 100) * Q(8, 10))
P_FRAC, T_CUT, MARGIN, D_MAX = 12, 145, Q(5, 100), 4
TIN_LO, TIN_HI = 60, 70

PLANT_ECHO = {
    "T0": T_ROCK0, "Ta": T_AMB, "c": CW, "Gi": G_INJ, "Gp": G_RES, "Gw": G_WELL, "GF": G_FAULT,
    "Gl": G_LEAK, "GlF": G_FLEAK, "SR": S_RES, "SP": S_PROD, "SF": S_FAULT, "Cf": C_FRAC,
    "Cp": C_OUT, "Cr": C_ROCK, "H": HX, "Kr": RECH, "tau0": TAU0, "c0": COH, "sig0": SIG0,
    "kt": KTAU, "eta": ETA, "w": PUMP, "pfrac": P_FRAC, "Tcut": T_CUT, "margin": MARGIN,
    "dmax": D_MAX, "Tinj_min": TIN_LO, "Tinj_max": TIN_HI,
}


class Reject(Exception):
    pass


STATS = {"checks": 0, "tubes": 0, "steps": 0, "faces": 0, "dual": 0, "rectangles": 0}


def need(cond, why):
    STATS["checks"] += 1
    if not cond:
        raise Reject(why)


def num(s):
    need(type(s) is str, "rational must be a string")
    try:
        v = Q(s)
    except (ValueError, ZeroDivisionError):
        raise Reject("malformed rational") from None
    need(s == (str(v.numerator) if v.denominator == 1 else "%d/%d" % (v.numerator, v.denominator)),
         "non-canonical rational")
    return v


def keys(d, names, where):
    need(type(d) is dict and sorted(d) == sorted(names), "unexpected fields in " + where)


def floor_to(x, s):
    x = Q(x)
    return Q((x.numerator * s) // x.denominator, s)


def ceil_to(x, s):
    return -floor_to(-Q(x), s)


def fluidity(T):
    return (9000 + 360 * T + T * T) / Q(9000)


FAR = fluidity(T_ROCK0)
GF, GL, GLF = G_FAULT * FAR, G_LEAK * FAR, G_FLEAK * FAR


# ------------------------------------------------------------------ schedules and tubes
def read_schedule(raw):
    need(type(raw) is list and raw, "empty schedule")
    out = []
    for row in raw:
        need(type(row) is list and len(row) == 4 and type(row[0]) is int, "schedule row")
        out.append((row[0], num(row[1]), num(row[2]), num(row[3])))
    need(out[0][0] == 0, "schedule must start at day 0")
    for a, b in zip(out, out[1:]):
        need(a[0] < b[0] < END, "schedule times")
        need(b[2] >= a[2], "drawdown may not be relaxed")
    for _, q, d, t in out:
        need(q >= 0 and 0 <= d <= D_MAX and TIN_LO <= t <= TIN_HI, "control outside its range")
    return out


def worst(iv, x, hi):
    """sup (hi) or inf of g*x over g in iv"""
    a, b = iv[0] * x, iv[1] * x
    return (a if a > b else b) if hi else (a if a < b else b)


# With the specified rational controls and endpoints, conductances are integers
# over SCALE. Temperatures and pressures use Z. No rounding in the face tests.
LAMBDA_DEN = 9000 * (2 * Z) ** 2
SCALE = LAMBDA_DEN * 25 * 10240
HOT = int(T_ROCK0) * Z
AMB = int(T_AMB) * Z
VALUE = (CW*ETA).denominator * PUMP.denominator


def integer(v):
    need(v.denominator == 1, "value outside exact grid")
    return v.numerator


def mobility(t):
    # t is a temperature in units of 1/(2Z) K
    return LAMBDA_DEN + (720 * Z + t) * t


def audit(tube, cell, sched, frozen=False):
    keys(tube, ("grid", "L", "U", "jump"), "tube")
    g = tube["grid"]
    need(type(g) is list and all(type(t) is int for t in g), "grid type")
    n = len(g)
    need(n > 2 and g[0] == 0 and g[-1] == END * DAY, "grid must span the horizon")
    need(all(a < b for a, b in zip(g, g[1:])), "grid not increasing")
    at = set(g)
    need(all(s[0] * DAY in at for s in sched), "rate switch not on the grid")
    for nm, cnt, ln in (("L", 6, n), ("U", 6, n), ("jump", 4, n - 1)):
        need(type(tube[nm]) is list and len(tube[nm]) == cnt, "tube shape")
        for col in tube[nm]:
            need(type(col) is list and len(col) == ln and all(type(v) is int for v in col), "tube column")
    L, U, J = (list(zip(*tube[key])) for key in ("L", "U", "jump"))
    init = (0, 0, 0, HOT, HOT, HOT)
    need(L[0] == U[0] == init, "initial state")
    k0, k1, x0, x1 = cell
    need(0 < k0 <= k1 and 0 < x0 <= x1, "cell")
    factor = SCALE // LAMBDA_DEN
    r0, r1, w, i0, i1 = (integer(v * factor) for v in
                          (k0 * G_RES, k1 * G_RES, G_WELL, k0 * G_INJ, k1 * G_INJ))
    gf, gl, glf = (integer(v * SCALE) for v in (GF, GL, GLF))
    heat_unit = CW.denominator * SCALE * Z
    c = CW.numerator
    hx, rx0, rx1 = (integer(v * heat_unit) for v in (HX, RECH*x0, RECH*x1))
    inertias = (S_RES * SCALE, S_PROD * SCALE, S_FAULT * SCALE, C_ROCK * heat_unit)
    fixed = integer(FAR * LAMBDA_DEN)
    phase = [(t * DAY, integer(rate * FLOW * SCALE), integer(d), integer(tin * Z))
             for t, rate, d, tin in sched]
    ph = 0
    pin = -D_MAX * Z
    energy = Energy()
    least = None
    sale, work = integer(VALUE*CW*ETA), integer(VALUE*PUMP)
    for i, (start, stop) in enumerate(zip(g, g[1:])):
        if ph + 1 < len(phase) and phase[ph + 1][0] == start:
            ph += 1
        _, u, d, tin = phase[ph]
        dt = stop - start
        jl_r, jl_p, ju_r, ju_p = J[i]
        need(jl_r <= L[i][0] and jl_p <= L[i][1] and ju_r >= U[i][0] and ju_p >= U[i][1],
             "tube may only jump outward")
        l = ((jl_r, jl_p) + L[i][2:], L[i + 1])
        v = ((ju_r, ju_p) + U[i][2:], U[i + 1])
        need(all(a <= b for e in (0, 1) for a, b in zip(l[e], v[e])), "tube inverted")
        lo = list(map(min, *l))
        hi = list(map(max, *v))
        need(min(lo[3:]) >= AMB and hi[5] <= HOT, "temperature outside the certified domain")
        dz = d * Z
        for e in (0, 1):
            need(l[e][0] >= v[e][1], "flow reversal between wells not excluded")
            need(l[e][1] + dz >= 0, "producer backflow not excluded")
        if frozen:
            gr, gw, gi = (r0 * fixed, r1 * fixed), (w * fixed, w * fixed), (i0 * fixed, i1 * fixed)
        else:
            gr = r0 * mobility(lo[3]+lo[4]), r1 * mobility(hi[3]+hi[4])
            gw = w * mobility(2*lo[4]), w * mobility(2*hi[4])
            gi = i0 * mobility(tin+lo[3]), i1 * mobility(tin+hi[3])
        need(0 < gi[0] <= gi[1] and 0 < gr[0] <= gr[1] and 0 < gw[0] <= gw[1], "conductance")
        qlo = gr[0] * max(0, lo[0] - hi[1])
        qhi = gr[1] * (hi[0] - lo[1])
        cq = c*qlo, c*qhi
        cb = tuple(c*(gl*max(0, -s[0]) + glf*max(0, -s[2])) for s in (hi, lo))
        cf = tuple(heat_unit*C_FRAC + SCALE*c*(S_RES*s[0] + S_FAULT*s[2]) for s in (lo, hi))
        co = tuple(heat_unit*C_OUT + SCALE*c*S_PROD*s[1] for s in (lo, hi))
        need(cf[0] > 0 and co[0] > 0, "heat capacity")
        for up, side in ((True, v), (False, l)):
            for r, p, f, tf, tp, tr in side:
                field = (
                    u * Z + worst(gr, p - r, up) + gf * (f - r) - gl * r,
                    worst(gr, r - p, up) + worst(gw, -dz - p, up),
                    gf * (r - f) - glf * f,
                    c * u * Z * (tin - tf) + hx * (tr - tf) + worst(cb, HOT - tf, up),
                    worst(cq, tf - tp, up) + hx * (tr - tp),
                    hx * (tf + tp - 2 * tr) + worst((rx0, rx1), HOT - tr, up))
                for j, cp in enumerate((*inertias[:3], cf, co, inertias[3])):
                    rise = (side[1][j] - side[0][j]) * DAY
                    rhs = dt * field[j]
                    if j in (3, 4):
                        # Both capacity endpoints must work even for negative slopes.
                        low, high = cp
                    else:
                        low = high = cp
                    if up:
                        need(low*rise >= rhs and high*rise >= rhs, "not a super-solution")
                    else:
                        need(low*rise <= rhs and high*rise <= rhs, "not a sub-solution")
        dp = u*Z // gi[1], -((-u*Z) // gi[0])
        pin = max(pin, hi[0] + dp[1])
        per_tonne = sale*(lo[4]-AMB) - work*dz
        need(per_tonne > 0, "negative produced unit value")
        daily = gw[0]*(lo[1]+dz)*per_tonne - u*Z*(sale*(tin-AMB) + work*max(0,hi[0]+dp[1]))
        least = daily if least is None else min(least, daily)
        last = i == n - 2 or (ph + 1 < len(phase) and stop == phase[ph+1][0])
        energy.step(dt, l, v, lo, hi, u, d, tin, dp, qhi, (rx0, rx1), gl, glf, hx, last)
    STATS["tubes"] += 1
    STATS["steps"] += n-1
    STATS["faces"] += 24*(n-1)
    heat, pump = energy.finish(L[-1], U[-1])
    return {"MW": Q(least, 24*SCALE*VALUE*Z*Z), "g": g, "L": L, "U": U, "p_inj": Q(pin, Z), "tp_min": Q(min(tube["L"][4]), Z),
            "p_res": Q(max(max(tube["U"][0]), max(tube["jump"][2])), Z), "heat": heat, "pump": pump,
            "net": (ETA * heat[0] - pump[1], ETA * heat[1] - pump[0])}


class Energy:
    """Independent integer ledgers. Accumulate before cancelling unit factors."""

    def __init__(self):
        self.a = [0, 0]  # mass route, unit CW / (2 * SCALE * DAY * Z^2)
        self.b = [0, 0]  # first law, unit 1 / (CW.denominator * SCALE * DAY * Z^2)
        self.w = [0, 0]  # work, unit PUMP / (2 * SCALE * DAY * Z)
        self.phase_mass = (0, 0)
        self.withdraw = [0, 0]
        self.mid = 0
        self.cpmin = (C_OUT * CW.denominator - CW.numerator * S_PROD * D_MAX) * SCALE * Z

    @staticmethod
    def mass(s):
        return S_RES*s[0] + S_PROD*s[1] + S_FAULT*s[2]

    def step(self, dt, l, v, lo, hi, u, d, tin, dp, qmax, rx, gl, glf, hx, last):
        c = CW.numerator
        leakage = (gl*lo[0] + glf*lo[2], gl*hi[0] + glf*hi[2])
        loss = [z*(s[4]-AMB) for z in leakage for s in (lo, hi)]
        ml, mh = self.mass(lo), self.mass(hi)
        mid = ml + mh
        speed = (c*qmax * max(hi[4]-lo[3], hi[3]-lo[4]) + hx * max(hi[5]-lo[4], hi[4]-lo[5]))
        wob = (mh-ml) * SCALE * -((-speed) // self.cpmin)
        jump = (self.mid-mid) * DAY * SCALE
        self.mid = mid
        for e, side in enumerate((l, v)):
            pick = max if e else min
            self.a[e] += dt * (u*Z*(side[0][4]+side[1][4]-2*tin)
                               - 2*(min(loss) if e else max(loss)) + (wob if e else -wob))
            self.a[e] += pick(jump*(s[0][4]-AMB) for s in (l, v))
            # Independent energy balance. For a lower bound subtract the
            # largest leak at the hottest fracture and take least brine inflow.
            s, z = (lo, l) if e else (hi, v)
            out = (gl*max(0, s[0]) + glf*max(0, s[2])) * (s[3]-AMB)
            entrain = (gl*max(0, -s[0]) + glf*max(0, -s[2])) * (HOT-AMB)
            self.b[e] += dt * (2*c*(entrain-out) + rx[e]*(2*HOT-z[0][5]-z[1][5]))
            pressure = [node[0]+dp[e] for node in side]
            self.w[e] += dt*u*(sum(max(0, p) for p in pressure) if e else sum(pressure))
            self.withdraw[e] += dt * (u*Z - leakage[1-e])
        if last:
            now = self.mass(l[1]), self.mass(v[1])
            for e in (0, 1):
                delivered = self.withdraw[e] + DAY*SCALE*(self.phase_mass[e]-now[1-e])
                self.w[e] += 2*d*delivered
            self.phase_mass, self.withdraw = now, [0, 0]

    def finish(self, lo, hi):
        ends = [(self.mid-2*self.mass(z))*(s[4]-AMB) for z in (lo, hi) for s in (lo, hi)]
        a, b = [], []
        for i, sel in enumerate((min, max)):
            a.append(CW * Q(self.a[i] + DAY*SCALE*sel(ends), 2*DAY*SCALE*Z*Z))
            s = lo if i else hi
            capf = C_FRAC + CW*Q(S_RES*s[0]+S_FAULT*s[2], Z)
            capp = C_OUT + CW*Q(S_PROD*s[1], Z)
            left = (capf*(s[3]-AMB) + capp*(s[4]-AMB) + C_ROCK*(s[5]-AMB)) / Z
            b.append((C_FRAC+C_OUT+C_ROCK)*(T_ROCK0-T_AMB) - left +
                     Q(self.b[i], 2*CW.denominator*SCALE*DAY*Z*Z))
        need(max(a[0], b[0]) <= min(a[1], b[1]), "first-law ledger does not close")
        return tuple(a), tuple(PUMP*Q(z, 2*DAY*SCALE*Z) for z in self.w)


def cfs_at(node_f, node_t, mu, kap, pressure=True, thermal=True):
    drop = T_ROCK0 - Q(node_t, Z)
    p = Q(node_f, Z) if pressure else 0
    if not thermal:
        drop = 0
    return (TAU0 + KTAU * drop) - (COH + mu * (SIG0 - p - kap * drop))


def cfs_series(a, mu, kap, upper=True, thermal=True):
    X, Y = (a["U"], a["L"]) if upper else (a["L"], a["U"])
    a = KTAU + mu*kap if thermal else Q(0)
    off = TAU0 - COH - mu*SIG0
    d = off.denominator * a.denominator * mu.denominator
    base, p, h = integer(off*d)*Z, integer(mu*d), integer(a*d)
    result = [Q(base+p*s[2]+h*(HOT-t[5]), Z*d) for s, t in zip(X, Y)]
    need(result[-1] == cfs_at(X[-1][2], Y[-1][5], mu, kap, True, thermal), "stress decomposition")
    return result


def first_breach(a, mu, kap, thermal=True):
    for t, z in zip(a["g"], cfs_series(a, mu, kap, False, thermal)):
        if z > 0:
            return Q(t, DAY)
    return None


# ------------------------------------------------------------------ claims
CQ = 4096


def same_up(claim, x, why, s=CQ):
    need(num(claim) == ceil_to(x, s), why)


def same_dn(claim, x, why, s=CQ):
    need(num(claim) == floor_to(x, s), why)


def near(claim, iv, why):
    """Exact outward integral MWh endpoints."""
    need(type(claim) is list and len(claim) == 2, why)
    a, b = num(claim[0]), num(claim[1])
    need(a.denominator == b.denominator == 1 and a <= iv[0] <= iv[1] <= b, why + " not implied")
    need(iv[0] - a < 1 and b - iv[1] < 1, why + " not tight")
    return a, b


RUN_KEYS = ("net_MW_e_min", "p_inj_max", "T_prod_min", "heat_MWh", "pump_MWh", "net_MWh_e")


def check_run(claims, a):
    """engineering limits other than fault slip, plus energy"""
    same_dn(claims["net_MW_e_min"], a["MW"], "instantaneous net power")
    pi = num(claims["p_inj_max"])
    same_up(claims["p_inj_max"], a["p_inj"], "injection pressure claim")
    need(pi <= P_FRAC, "fracture ceiling exceeded")
    same_dn(claims["T_prod_min"], a["tp_min"], "production temperature claim")
    need(a["tp_min"] >= T_CUT, "thermal breakthrough")
    near(claims["heat_MWh"], a["heat"], "heat")
    near(claims["pump_MWh"], a["pump"], "pumping")
    return near(claims["net_MWh_e"], a["net"], "net energy")


UNIT = (Q(1),) * 4
MU_N, KAP_N = Q(6, 10), Q(75, 1000)


def unit_cert1(b):
    keys(b, ("kind", "mu", "kappa", "k", "recharge", "schedule", "coupled", "frozen_viscosity", "claims",
             "plant", "horizon_days"), "cert1")
    need(b["kind"] == "isothermal_blindness", "kind")
    mu, kap = num(b["mu"]), num(b["kappa"])
    need((mu, kap, num(b["k"]), num(b["recharge"])) == (MU_N, KAP_N, 1, 1), "nominal parameters")
    sched = read_schedule(b["schedule"])
    need(len(sched) == 1 and sched[0][1:] == (45, 0, 60), "schedule is not the stated 45 kg/s plan")
    hot = audit(b["coupled"], UNIT, sched)
    iso = audit(b["frozen_viscosity"], UNIT, sched, frozen=True)
    c = b["claims"]
    keys(c, ("screen_cfs_max", "screen_p_inj_max", "coupled_safe_until_day", "coupled_breach_by_day",
             "coupled_cfs_end_min", "viscosity_only_cfs_max", "thermoelastic_only_breach_by_day",
             "viscosity_share_MPa", "thermoelastic_share_MPa", "coupled_run"), "cert1 claims")
    screen = max(cfs_series(iso, mu, kap, True, False))
    same_up(c["screen_cfs_max"], screen, "screen margin")
    need(screen <= -MARGIN and iso["p_inj"] <= P_FRAC, "the isothermal screen does not declare the plan safe")
    need(iso["tp_min"] >= T_CUT, "screen thermal breakthrough")
    same_up(c["screen_p_inj_max"], iso["p_inj"], "screen pressure")
    t = first_breach(hot, mu, kap)
    need(t is not None and num(c["coupled_breach_by_day"]) == t, "coupled breach day")
    ser = cfs_series(hot, mu, kap)
    bad = [i for i, z in enumerate(ser) if z >= 0]
    need(bad and bad[0] > 0 and num(c["coupled_safe_until_day"]) == Q(hot["g"][bad[0] - 1], DAY), "safe-until day")
    end = cfs_series(hot, mu, kap, False)[-1]
    same_dn(c["coupled_cfs_end_min"], end, "final Coulomb stress")
    need(end > 0, "no breach at the horizon")
    visc = max(cfs_series(hot, mu, kap, True, False))
    same_up(c["viscosity_only_cfs_max"], visc, "viscosity-only margin")
    need(visc < 0, "viscosity-only case")
    t2 = first_breach(iso, mu, kap)
    need(t2 is not None and num(c["thermoelastic_only_breach_by_day"]) == t2 and t2 > t, "thermoelastic-only breach")
    e = [Q(s["L" if i == 0 else "U"][-1][2], Z) for s in (hot, iso) for i in (0, 1)]
    a = KTAU + mu * kap
    vs, ts = c["viscosity_share_MPa"], c["thermoelastic_share_MPa"]
    need(type(vs) is list and type(ts) is list and len(vs) == 2 and len(ts) == 2, "share intervals")
    same_dn(vs[0], mu * (e[0] - e[3]), "viscosity share")
    same_up(vs[1], mu * (e[1] - e[2]), "viscosity share")
    same_dn(ts[0], a * (T_ROCK0 - Q(hot["U"][-1][5], Z)), "thermoelastic share")
    same_up(ts[1], a * (T_ROCK0 - Q(hot["L"][-1][5], Z)), "thermoelastic share")
    need(num(ts[0]) > num(vs[1]), "ranking of the two causes")
    keys(c["coupled_run"], RUN_KEYS, "coupled run")
    check_run(c["coupled_run"], hot)          # fracture and breakthrough limits hold: slip is the only failure


def unit_cliff(name, c, kap):
    keys(c, ("parameter", "safe", "breach", "relative_width"), "cliff")
    need(c["parameter"] == name and num(kap) == KAP_N, "cliff parameter")
    kap = KAP_N
    keys(c["safe"], ("mu", "Q", "k", "tube", "cfs_max"), "safe side")
    keys(c["breach"], ("mu", "Q", "k", "tube", "breach_by_day"), "breach side")
    base = {"mu": MU_N, "Q": Q(31), "k": Q(1)}
    val, res = [], []
    for side in (c["safe"], c["breach"]):
        p = {n: num(side[n]) for n in base}
        need(all(p[n] == base[n] for n in base if n != name), "only one parameter may differ")
        need(min(p.values()) > 0, "nonpositive parameter")
        k = p["k"]
        a = audit(side["tube"], (k, k, Q(1), Q(1)), [(0, p["Q"], Q(0), Q(60))])
        need(a["p_inj"] <= P_FRAC and a["tp_min"] >= T_CUT, "cliff is not purely a slip cliff")
        val.append(p)
        res.append(a)
    top = max(cfs_series(res[0], val[0]["mu"], kap))
    same_up(c["safe"]["cfs_max"], top, "safe side margin")
    need(top < 0 and num(c["safe"]["cfs_max"]) < 0, "safe side is not certified safe")
    t = first_breach(res[1], val[1]["mu"], kap)
    need(t is not None and num(c["breach"]["breach_by_day"]) == t, "breach side is not certified")
    s, b = val[0][name], val[1][name]
    need(s < b if name == "Q" else s > b, "bracket orientation")
    w = abs(s - b) / max(s, b)
    need(num(c["relative_width"]) == w and w <= Q(1, 256) and abs(s-b)*256 <= min(s,b), "bracket width")
    if name == "mu":
        # effective normal stress stays compressive, so CFS falls with mu: the cliff is global in mu
        for a in res:
            need(all(SIG0 - Q(x[2], Z) - kap * (T_ROCK0 - Q(y[5], Z)) > 0 for x, y in zip(a["U"], a["L"])),
                 "effective normal stress")


BOX = {"k": (Q(8, 10), Q(12, 10)), "x": (Q(8, 10), Q(12, 10)), "mu": (Q(58, 100), Q(62, 100)),
       "kap": (Q(72, 1000), Q(78, 1000))}
SPLIT = {"k": 8, "x": 4, "mu": 4}


def slices(n):
    a, b = BOX[n]
    return [(a + (b - a) * Q(i, SPLIT[n]), a + (b - a) * Q(i + 1, SPLIT[n])) for i in range(SPLIT[n])]


def endpoints(raw, pair):
    return type(raw) is list and len(raw) == 2 and tuple(map(num, raw)) == pair


def coverage(rows):
    # Restrict to the ordered Cartesian product and prove the closed faces meet.
    for name in SPLIT:
        spans = slices(name)
        need((spans[0][0], spans[-1][1]) == BOX[name] and all(a < b for a, b in spans)
             and all(a[1] == b[0] for a, b in zip(spans, spans[1:])), "gap or overlap")
    volume = Q(0)
    for i, row in enumerate(rows):
        k, x = slices("k")[i // SPLIT["x"]], slices("x")[i % SPLIT["x"]]
        need(endpoints(row["k"], k) and endpoints(row["recharge"], x), "cell bounds")
        for lo, hi in slices("mu"):
            volume += (k[1]-k[0])*(x[1]-x[0])*(hi-lo)*(BOX["kap"][1]-BOX["kap"][0])
    want = Q(1)
    for a, b in BOX.values():
        want *= b-a
    need(volume == want == Q(3, 78125), "4D volume")


def unit_cell(ik, ix, c, scheds):
    keys(c, ("k", "recharge", "baseline", "active", "balanced", "balanced_p_res_max",
             "gain_MWh_e_min", "gain_fraction_min", "balanced_gain_MWh_e_min", "balanced_gain_fraction_min"), "cell")
    k, x = slices("k")[ik], slices("x")[ix]
    need([num(z) for z in c["k"]] == list(k) and [num(z) for z in c["recharge"]] == list(x), "cell bounds")
    net = {}
    for tag in ("baseline", "active", "balanced"):
        r = c[tag]
        keys(r, ("tube", "claims"), "cell run")
        keys(r["claims"], RUN_KEYS + ("cfs_max_by_mu",), "cell claims")
        a = audit(r["tube"], k + x, read_schedule(scheds[tag]))
        check_run(r["claims"], a)
        net[tag] = a["net"]
        need(net[tag][0] > 0, "nonpositive energy")
        if tag != "baseline":
            need(a["MW"] >= Q(4,5), "baseload floor")
        if tag == "balanced":
            same_up(c["balanced_p_res_max"], a["p_res"], "reservoir pressure")
            need(a["p_res"] <= 0, "reservoir overpressure")
        rows = r["claims"]["cfs_max_by_mu"]
        need(type(rows) is list and len(rows) == SPLIT["mu"], "missing friction cells")
        for claim, mus in zip(rows, slices("mu")):
            # CFS is affine in mu and in kappa separately: the four corners bound the cell
            top = max(max(cfs_series(a, m, kp)) for m in mus for kp in BOX["kap"])
            same_up(claim, top, "Coulomb margin of a cell")
            need(top <= -MARGIN, "fault-slip margin violated")
    for tag, prefix in (("active", ""), ("balanced", "balanced_")):
        g = num(c[prefix+"gain_MWh_e_min"])
        own = net[tag][0] - net["baseline"][1]
        need(g == floor_to(own, 1) and g > 0, "energy gain")
        fr = num(c[prefix+"gain_fraction_min"])
        own = net[tag][0] / net["baseline"][1] - 1
        need(fr == floor_to(own, 10000) and fr > 0, "relative gain")


WORST = (Q(58, 100), Q(8, 10), Q(8, 10), Q(78, 1000))
CORNER = ("faster_fixed_rate", "drawdown_constant_rate", "active_at_corner", "active_with_recirculation")


def point_audit(run, pt, extra=()):
    keys(run, ("schedule", "tube", "claims") + tuple(extra), "run")
    mu, k, x, kap = pt
    a = audit(run["tube"], (k, k, x, x), read_schedule(run["schedule"]))
    c = run["claims"]
    t = first_breach(a, mu, kap)
    keys(c, RUN_KEYS + ("cfs_max",) + (("breach_by_day",) if t is not None else ()), "run claims")
    check_run(c, a)
    top = max(cfs_series(a, mu, kap))
    same_up(c["cfs_max"], top, "Coulomb margin")
    if t is not None:
        need(num(c["breach_by_day"]) == t, "breach day")
    return a, top, t


def unit_corner(name, run, scheds):
    a, top, t = point_audit(run, WORST)
    s = read_schedule(run["schedule"])
    act, base = read_schedule(scheds["active"]), read_schedule(scheds["baseline"])
    if name == "faster_fixed_rate":
        need(len(s) == 1 and s[0][2:] == base[0][2:] and base[0][1] < s[0][1] <= base[0][1] * Q(107, 100),
             "comparison rate")
        need(t is not None, "a slightly faster fixed rate should breach")
        return
    need(t is None and top < 0, "corner run must be safe")
    if name == "active_at_corner":
        need(s == act, "corner schedule")
    elif name == "drawdown_constant_rate":
        need(len(s) == 1 and s[0][2] == act[0][2], "constant-rate comparison")
    else:
        need([z[:3] for z in s] == [z[:3] for z in act] and s != act
             and all(p[3] >= r[3] for p, r in zip(s, act)), "recirculation comparison")


def unit_cert3_frame(b):
    keys(b, ("kind", "schedules", "box", "splits", "cells", "corner_runs", "summary", "plant", "horizon_days"), "cert3")
    need(b["kind"] == "robust_schedule_gain" and b["splits"] == SPLIT, "kind or splits")
    keys(b["box"], tuple(BOX), "box")
    need(all(endpoints(b["box"][n], BOX[n]) for n in BOX), "uncertainty box")
    keys(b["schedules"], ("baseline", "active", "balanced"), "schedules")
    bal = read_schedule(b["schedules"]["balanced"])
    need(bal == list(zip((0, 1, 730, 1460, 2190, 2920), (0, 41, 39, 37, 35, 33),
                         (4,)*6, (60, 60, 60, 60, 65, 70))), "balanced schedule")
    base, act = read_schedule(b["schedules"]["baseline"]), read_schedule(b["schedules"]["active"])
    need(base == [(0, Q(83,4), 0, 60)], "baseline schedule")
    need(act == [(730*i, r, 4, 60) for i, r in enumerate((49,47,46,41,34))], "active schedule")
    need(len(act) > 1 and all(s[2] > 0 for s in act) and all(p[1] > r[1] for p, r in zip(act, act[1:])),
         "active schedule must taper under drawdown")
    need(type(b["cells"]) is list and len(b["cells"]) == SPLIT["k"] * SPLIT["x"], "cell count")
    coverage(b["cells"])
    keys(b["corner_runs"], CORNER, "corner runs")
    nets = lambda t, i: [num(c[t]["claims"]["net_MWh_e"][i]) for c in b["cells"]]
    keys(b["summary"], ("min_gain_MWh_e", "min_gain_fraction", "worst_active_minus_best_baseline",
                          "balanced_gain_MWh_e_min", "balanced_gain_fraction_min"), "summary")
    s = b["summary"]
    for field in ("balanced_gain_MWh_e_min", "balanced_gain_fraction_min"):
        need(num(s[field]) == min(num(c[field]) for c in b["cells"]), "balanced gain")
    need(num(s["min_gain_MWh_e"]) == min(num(c["gain_MWh_e_min"]) for c in b["cells"]), "summary gain")
    need(num(s["min_gain_fraction"]) == min(num(c["gain_fraction_min"]) for c in b["cells"]), "summary fraction")
    w = min(nets("active", 0)) - max(nets("baseline", 1))
    need(num(s["worst_active_minus_best_baseline"]) == w and w > 0, "summary worst-versus-best")
    cr = b["corner_runs"]
    nv = {n: [num(z) for z in cr[n]["claims"]["net_MWh_e"]] for n in CORNER}
    need(nv["active_at_corner"][0] > nv["drawdown_constant_rate"][1], "taper should add energy")
    need(nv["active_at_corner"][0] > nv["active_with_recirculation"][1], "recirculation should cost energy")


# ------------------------------------------------------------------ ceiling (certificate 4)
# net_e = int [eta P - pump].  With V the multiplier-weighted sum of stored heat, stored water and half
# squared temperatures, net_e = V(0) - V(end) + int (eta P - pump + V').  Below, sup_G bounds the
# integrand plus nu*(Coulomb slack) over all states, flows and controls.
BITS = 42
ONE = 1 << BITS


def i_of(x, y=None):
    y = x if y is None else y
    x, y = Q(x), Q(y)
    return ((x.numerator << BITS) // x.denominator, -((-y.numerator << BITS) // y.denominator))


def i_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def i_mul(a, b):
    c = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    c.sort()
    return (c[0] >> BITS, -((-c[3]) >> BITS))


class Series:
    """interval Taylor coefficients (f, f', f''/2) in ONE active variable"""

    def __init__(self, c):
        self.c = c

    @classmethod
    def lift(cls, x):
        return x if isinstance(x, Series) else cls([i_of(x), (0, 0), (0, 0)])

    def __add__(self, o):
        o = Series.lift(o)
        return Series([i_add(a, b) for a, b in zip(self.c, o.c)])
    __radd__ = __add__

    def __neg__(self):
        return Series([(-b, -a) for a, b in self.c])

    def __sub__(self, o):
        return self + (-Series.lift(o))

    def __rsub__(self, o):
        return Series.lift(o) - self

    def __mul__(self, o):
        a, b = self.c, Series.lift(o).c
        cross = i_mul(a[1], b[1])
        if a is b:
            cross = (max(cross[0], 0), cross[1])
        return Series([i_mul(a[0], b[0]), i_add(i_mul(a[0], b[1]), i_mul(a[1], b[0])),
                       i_add(i_add(i_mul(a[0], b[2]), i_mul(a[2], b[0])), cross)])
    __rmul__ = __mul__

    def inverse(self):
        a = self.c
        need(a[0][0] > 0, "inverse of a non-positive interval")
        r = ((1 << 2 * BITS) // a[0][1], -((-1 << 2 * BITS) // a[0][0]))
        n1 = i_mul(a[1], i_mul(r, r))
        r1 = (-n1[1], -n1[0])
        t = i_add(i_mul(a[1], r1), i_mul(a[2], r))
        t = i_mul(t, r)
        return Series([r, r1, (-t[1], -t[0])])

    def plus_squared(self):
        """max(f,0)^2, continuously differentiable"""
        a = self.c
        p = (max(a[0][0], 0), max(a[0][1], 0))
        d = i_mul(p, a[1])
        s = i_mul(a[1], a[1])
        s = (max(s[0], 0) if a[0][0] > 0 else 0, max(s[1], 0) if a[0][1] > 0 else 0)
        c2 = i_mul(p, a[2])
        return Series([i_mul(p, p), (2 * d[0], 2 * d[1]), (s[0] + 2 * c2[0], s[1] + 2 * c2[1])])


def exact_plus_squared(x):
    return x * x if x > 0 else Q(0)


class Ceiling:
    def __init__(self, pt, y, dy, nu):
        self.mu, self.k, self.x, self.kap = pt
        self.y, self.dy, self.nu = y, dy, nu
        self.permeabilities = BOX["k"] if pt == POINT["best"] else (self.k,)
        self.slack = COH + self.mu * SIG0 - TAU0
        self.a = KTAU + self.mu * self.kap
        self.cap = self.slack / self.mu
        self.cool = (self.slack + self.mu * D_MAX) / self.a

    def blocks(self, X, Y, sq, inv):
        """Hamiltonian as a sum of independent maxima; X = T_frac, Y = T_prod (numbers or Series)."""
        psi_f, psi_p, psi_r, m_r, m_p, m_f, s_f, s_p = self.y
        e_f, e_p, e_r, n_r, n_p, n_f, t_f, t_p = self.dy
        a, b, top = X - T_AMB, Y - T_AMB, T_ROCK0 - T_AMB
        aa, bb = a * a, b * b
        flu = lambda T: T * Q(1, 25) + T * T * Q(1, 9000) + 1
        g_i = flu((X + TIN_HI) * Q(1, 2)) * (self.k * G_INJ)
        mobility_r = flu((X + Y) * Q(1, 2)) * G_RES
        g_w = flu(Y) * G_WELL
        val_f, val_p = a * s_f + psi_f, b * s_p + psi_p       # marginal value of heat in each zone
        carry = aa * (s_f / 2)                                  # half-square correction for moving water
        four = 1 / (4 * PUMP)
        inj = [sq((val_f - ETA) * (CW * (t - T_AMB)) - carry * CW + m_r) * g_i * four for t in (TIN_LO, TIN_HI)]
        wat_f = (a * e_f + aa * (t_f / 2)) * CW                # d/dt of the value of stored water, frac side
        wat_p = (b * e_p + bb * (t_p / 2)) * CW + n_p
        sell = b * ((ETA - psi_p) * CW) - bb * (CW * s_p / 2) - m_p
        move = a * ((psi_p - psi_f) * CW) - carry * CW + a * b * (s_p * CW) - bb * (s_p * CW / 2) + (m_p - m_r)
        flow = []
        for hot in (0, 1):
            lost = (val_f * top if hot else val_f * a) - carry
            pr = lost * (-CW * GL) + wat_f * S_RES + (n_r * S_RES - m_r * GL + (m_f - m_r) * GF)
            pp = pr + wat_p * S_PROD
            sale = sq(sell * g_w + pp) * inv(g_w) * four
            for k in self.permeabilities:
                g_r = mobility_r*k
                z = sale + sq(move * g_r + pr) * inv(g_r) * four
                flow += [z, z - pp * D_MAX]
        fault = []
        for p in (Q(-D_MAX), Q(0), self.cap):
            lost = (val_f * a if p > 0 else val_f * top) - carry
            fault.append((lost * (-CW * GLF) + wat_f * S_FAULT) * p + p * (
                n_f * S_FAULT + m_r * GF - m_f * (GF + GLF) - self.nu * self.mu))
        rock = []
        for D in (Q(0), self.cool):
            Tr = T_ROCK0 - D
            rock.append((val_f - psi_r) * ((Tr - X) * HX) + (val_p - psi_r) * ((Tr - Y) * HX) + (
                psi_r * RECH * self.x * D + e_r * C_ROCK * (Tr - T_AMB) + self.nu * (self.slack - self.a * D)))
        stock = [a * (e_f * C_FRAC) + aa * (t_f * C_FRAC / 2) + b * (e_p * C_OUT) + bb * (t_p * C_OUT / 2)]
        return inj, flow, fault, rock, stock

    def value(self, X, Y):
        return sum(max(b) for b in self.blocks(X, Y, exact_plus_squared, lambda z: 1 / z))

    def bend(self, box, axis):
        """upper bound for -(second derivative) along one axis, over the box"""
        ivx, ivy = i_of(box[0], box[1]), i_of(box[2], box[3])
        u, z = (ONE, ONE), (0, 0)
        X = Series([ivx, u if axis == 0 else z, z])
        Y = Series([ivy, u if axis == 1 else z, z])
        tot = 0
        for b in self.blocks(X, Y, Series.plus_squared, Series.inverse):
            tot += max(-2 * s.c[2][0] for s in b)
        return Q(tot, ONE)

    def raw(self, X, Y, Tr, tin, u, q, v, d, pf, k):
        """integrand straight from the differential equations, for cross-checking `blocks`"""
        psi = self.y
        g_i, g_r, g_w = (self.k * G_INJ * fluidity((X + TIN_HI) / 2), k * G_RES * fluidity((X + Y) / 2),
                         G_WELL * fluidity(Y))
        pp = v / g_w - d
        pr = pp + q / g_r
        a, b, ti, top = X - T_AMB, Y - T_AMB, tin - T_AMB, T_ROCK0 - T_AMB
        lose = GL * max(pr, 0) + GLF * max(pf, 0)
        gain = GL * max(-pr, 0) + GLF * max(-pf, 0)
        dMf, dMp = u - q - lose + gain, q - v
        dIf = CW * (u * ti + gain * top - (q + lose) * a) + HX * (Tr - X)
        dIp = CW * (q * a - v * b) + HX * (Tr - Y)
        dIr = HX * (X + Y - 2 * Tr) + self.x * RECH * (T_ROCK0 - Tr)
        rates = (dIf, dIp, dIr, u - q - GL * pr - GF * (pr - pf), q - v, GF * (pr - pf) - GLF * pf,
                 a * dIf - CW * a * a * dMf / 2, b * dIp - CW * b * b * dMp / 2)
        cf, co = C_FRAC + CW * (S_RES * pr + S_FAULT * pf), C_OUT + CW * S_PROD * pp
        stocks = (cf * a, co * b, C_ROCK * (Tr - T_AMB), S_RES * pr, S_PROD * pp, S_FAULT * pf, cf * a * a / 2, co * b * b / 2)
        net = ETA * CW * (v * b - u * ti) - PUMP * (u * u / g_i + q * q / g_r + v * v / g_w)
        slack = self.slack - self.a * (T_ROCK0 - Tr) - self.mu * pf
        return net + sum(m * r for m, r in zip(psi, rates)) + sum(m * s for m, s in zip(self.dy, stocks)) + self.nu * slack

    def cross_check(self, X, Y):
        """Recover each separable quadratic from the original balance laws."""
        bound = self.value(X, Y)
        need(max(self.direct_max(X, Y, bound, k) for k in self.permeabilities) == bound,
             "closed form differs from direct maximisation")

    def direct_max(self, X, Y, bound, k):
        best = None
        zero, one = Q(0), Q(1)
        for sgn in (1, -1):
            for tin in (Q(TIN_LO), Q(TIN_HI)):
                def direct(w, d=zero, pf=zero, tr=T_ROCK0):
                    return self.branch(X, Y, tr, tin, w, d, pf, sgn, k)
                origin = [zero]*3
                base = direct(origin)
                peak = base
                optimum = []
                for j in range(3):
                    w = [zero]*3
                    w[j] = one
                    a = direct(w)
                    w[j] = -one
                    b = direct(w)
                    cost = base - (a+b)/2
                    need(cost > 0, "flow not penalised")
                    optimum.append(max(zero, (a-b)/(4*cost)))
                    peak += cost*optimum[-1]**2
                need(direct(optimum) == peak, "flow cross term")
                d = max(zero, direct(origin, d=Q(D_MAX))-base)
                rock = max(zero, direct(origin, tr=T_ROCK0-self.cool)-base)
                fault = max(direct(origin, pf=f)-base for f in (Q(-D_MAX), zero, self.cap))
                z = peak+d+rock+fault
                best = z if best is None else max(best, z)
                need(self.raw(X, Y, T_ROCK0-self.cool, tin, *optimum, Q(D_MAX), self.cap, k) <= bound,
                     "closed form too small")
        return best

    def branch(self, X, Y, Tr, tin, w, d, pf, sgn, k):
        """raw integrand with the leak-off direction forced (sgn=1 outflow, -1 inflow)"""
        u, q, v = w
        base = self.raw(X, Y, Tr, tin, u, q, v, d, pf, k)
        pr = v / (G_WELL * fluidity(Y)) - d + q / (k * G_RES * fluidity((X + Y) / 2))
        if (pr > 0) == (sgn > 0) or pr == 0:
            return base
        a, top = X - T_AMB, T_ROCK0 - T_AMB
        val = self.y[0] + self.y[6] * a
        return base - CW * GL * pr * val * ((a - top) if sgn > 0 else (top - a))

    def prove(self, theta):
        """integrand <= theta for all T_frac in [60,190], T_prod in [145,190]"""
        seen = {}

        def val(p, r):
            if (p, r) not in seen:
                seen[p, r] = self.value(p, r)
            return seen[p, r]
        stack = [(Q(TIN_LO), T_ROCK0, Q(T_CUT), T_ROCK0, 0, None)]
        peak = None
        while stack:
            STATS["rectangles"] += 1
            a, b, c, d, depth, prior = stack.pop()
            top = max(val(a, c), val(a, d), val(b, c), val(b, d))
            peak = top if peak is None or top > peak else peak
            need(top <= theta, "integrand exceeds the stated bound")
            if prior is not None and top + prior <= theta:
                continue
            box = (a, b, c, d)
            ex = max(self.bend(box, 0), 0) * (b - a) ** 2 / 8
            ey = max(self.bend(box, 1), 0) * (d - c) ** 2 / 8
            if top + ex + ey <= theta:
                continue
            need(depth < 40, "bound could not be proved")
            if ex >= ey:
                m = (a + b) / 2
                err = ex / 4 + ey
                stack += [(a, m, c, d, depth + 1, err), (m, b, c, d, depth + 1, err)]
            else:
                m = (c + d) / 2
                err = ex + ey / 4
                stack += [(a, b, c, m, depth + 1, err), (a, b, m, d, depth + 1, err)]
        need(theta - peak <= Q(1, 10), "stated bound is not tight")


POINT = {"worst": WORST, "nominal": (Q(6, 10), Q(1), Q(1), Q(75, 1000)),
         "best": (Q(62, 100), Q(12, 10), Q(12, 10), Q(72, 1000))}
ORDER = ["pf", "pp", "pr", "rR", "rP", "rF", "sf", "sp"]


def multipliers(p):
    kn, y, nu = p["knots"], p["y"], p["nu"]
    need(type(kn) is list and all(type(t) is int for t in kn) and len(kn) >= 2 and kn[0] == 0 and kn[-1] == END
         and all(a < b for a, b in zip(kn, kn[1:])), "multiplier knots")
    need(type(y) is list and len(y) == len(kn) and all(
        type(r) is list and len(r) == 8 and all(type(v) is int for v in r) for r in y), "multiplier table")
    need(type(nu) is list and len(nu) == 2 * len(kn) - 2 and all(type(v) is int for v in nu), "Coulomb multipliers")
    need(min(nu) >= 0, "Coulomb multiplier must be non-negative")
    s = 1 << 32
    return kn, [[Q(v, s) for v in r] for r in y], [Q(v, s) for v in nu]


def unit_theta(name, p, i, e):
    kn, y, nu = multipliers(p)
    dy = [(b - a) / (kn[i + 1] - kn[i]) for a, b in zip(y[i], y[i + 1])]
    c = Ceiling(POINT[name], y[i + e], dy, nu[2 * i + e])
    c.cross_check(Q(125 + 5 * i), Q(150 + 2 * i))
    c.prove(num(p["theta"][2 * i + e]))
    STATS["dual"] += 1


def span(p, s, lo, hi):
    f = lambda t: p * t + s * t * t / 2
    z = [f(lo), f(hi)]
    if s and lo < -p / s < hi:
        z.append(f(-p / s))
    return min(z), max(z)


def unit_point(name, p):
    keys(p, ("point", "mu", "k", "recharge", "kappa", "knots", "y", "nu", "theta", "ceiling_MWh_e",
             "budget_MWh_th", "budget_ceiling_MWh_e", "max_rock_cooling_K", "runs"), "ceiling point")
    pt = POINT[name]
    need(p["point"] == name and tuple(num(p[n]) for n in ("mu", "k", "recharge", "kappa")) == pt, "point parameters")
    kn, y, nu = multipliers(p)
    need(type(p["theta"]) is list and len(p["theta"]) == len(nu), "missing integrand bounds")
    th = [num(t) for t in p["theta"]]
    if name == "best":
        need(pt == (BOX["mu"][1], BOX["k"][1], BOX["x"][1], BOX["kap"][0])
             and TAU0 > COH and KTAU > 0 and min(z[2] for z in y) >= 0, "uniform relaxation")
    c = Ceiling(pt, y[0], y[0], Q(0))
    full = T_ROCK0 - T_AMB
    a = y[0]
    start = (C_FRAC * (a[0] + a[6] * full / 2) + C_OUT * (a[1] + a[7] * full / 2) + C_ROCK * a[2]) * full
    b = y[-1]
    hf, hp = span(b[0], b[6], TIN_LO - T_AMB, full), span(b[1], b[7], T_CUT - T_AMB, full)
    end = -C_FRAC * hf[0] - C_OUT * hp[0] - C_ROCK * min(b[2] * full, b[2] * (full - c.cool))
    for store, m, rng, top in ((S_RES, b[3], hf, P_FRAC), (S_FAULT, b[5], hf, c.cap), (S_PROD, b[4], hp, P_FRAC)):
        end -= store * min(pr * (m + CW * z) for pr in (-D_MAX, top) for z in rng)
    area = sum((t1 - t0) * (th[2 * i] + th[2 * i + 1]) for i, (t0, t1) in enumerate(zip(kn, kn[1:]))) / 2
    ceil = num(p["ceiling_MWh_e"])
    need(ceil > 0 and ceil == ceil_to(start + end + area, 1), "ceiling")
    # elementary budget, every heat store and inflow
    keys(p["budget_MWh_th"], ("fracture_zone", "outlet_zone", "rock", "conductive_recharge",
                              "native_brine_inflow", "stored_water"), "budget")
    bud = {"fracture_zone": C_FRAC * (T_ROCK0 - TIN_LO), "outlet_zone": C_OUT * (T_ROCK0 - T_CUT),
           "rock": C_ROCK * c.cool, "conductive_recharge": RECH * pt[2] * c.cool * END,
           "native_brine_inflow": CW * (GL + GLF) * D_MAX * full * END,
           "stored_water": CW * (S_RES + S_PROD + S_FAULT) * D_MAX * full}
    for n in bud:
        same_up(p["budget_MWh_th"][n], bud[n], "budget entry " + n, 1)
    same_up(p["budget_ceiling_MWh_e"], ETA * sum(bud.values()), "budget ceiling", 1)
    need(ceil < num(p["budget_ceiling_MWh_e"]), "ceiling should improve on the plain budget")
    same_up(p["max_rock_cooling_K"], c.cool, "cooling envelope")
    keys(p["runs"], ("tuned", "robust", "balanced"), "runs")


def unit_point_run(name, tag, run, ceil):
    a, top, t = point_audit(run, POINT[name], ("efficiency_min",))
    need(t is None and top < 0, "run inside the ceiling class must be slip-free")
    net = num(run["claims"]["net_MWh_e"][0])
    need(num(run["efficiency_min"]) == net / num(ceil), "efficiency")
    need(0 < a["net"][0] <= a["net"][1] <= num(ceil), "run above the ceiling")


def unit_cert4_frame(b, c3):
    keys(b, ("kind", "multiplier_order", "points", "plant", "horizon_days", "guarantee_fraction_min",
             "uniform_ceiling_MWh_e", "uniform_fraction_min"), "cert4")
    need(b["kind"] == "first_law_coulomb_ceiling" and b["multiplier_order"] == ORDER, "kind")
    need(type(b["points"]) is list and [p["point"] for p in b["points"]] == list(POINT), "ceiling points")
    upper = num(b["uniform_ceiling_MWh_e"])
    need(upper == num(b["points"][-1]["ceiling_MWh_e"]), "uniform ceiling")
    keys(b["uniform_fraction_min"], ("robust", "balanced"), "uniform attainment")
    keys(b["guarantee_fraction_min"], ("robust", "balanced"), "guarantee")
    for tag, policy in (("robust", "active"), ("balanced", "balanced")):
        for p in b["points"]:
            need(p["runs"][tag]["schedule"] == c3["schedules"][policy], "policy mismatch")
        lower = min(num(r[policy]["claims"]["net_MWh_e"][0]) for r in c3["cells"])
        cap = num(b["points"][0]["ceiling_MWh_e"])
        need(upper >= lower > 0 and num(b["uniform_fraction_min"][tag]) == lower/upper, "uniform ratio")
        need(cap >= lower > 0 and num(b["guarantee_fraction_min"][tag]) == lower/cap, "guaranteed ratio")


def unit_common(b):
    keys(b["plant"], tuple(PLANT_ECHO), "plant")
    need(all(num(b["plant"][n]) == PLANT_ECHO[n] for n in PLANT_ECHO), "plant constants")
    need(b["horizon_days"] == END and type(b["horizon_days"]) is int, "horizon")


# ------------------------------------------------------------------ driver
def plan(name, b, context):
    """list of independent (function, arguments) proof obligations"""
    need(type(b) is dict and "plant" in b and "horizon_days" in b, "certificate body")
    jobs = [("unit_common", ({"plant": b["plant"], "horizon_days": b["horizon_days"]},))]
    if name == "cert1":
        jobs.append(("unit_cert1", (b,)))
    elif name == "cert2":
        keys(b, ("kind", "kappa", "cliffs", "plant", "horizon_days"), "cert2")
        need(b["kind"] == "seismic_cliffs" and type(b["cliffs"]) is list and len(b["cliffs"]) == 3, "cliff list")
        jobs += [("unit_cliff", (n, c, b["kappa"])) for n, c in zip(("mu", "Q", "k"), b["cliffs"])]
    elif name == "cert3":
        unit_cert3_frame(b)
        for i, c in enumerate(b["cells"]):
            jobs.append(("unit_cell", (i // SPLIT["x"], i % SPLIT["x"], c, b["schedules"])))
        jobs += [("unit_corner", (n, b["corner_runs"][n], b["schedules"])) for n in CORNER]
    else:
        unit_cert4_frame(b, context["cert3"])
        for p in b["points"]:
            unit_point(p["point"], p)
            mult = {n: p[n] for n in ("knots", "y", "nu", "theta")}
            jobs += [("unit_theta", (p["point"], mult, i // 2, i % 2)) for i in range(len(p["theta"]))]
            jobs += [("unit_point_run", (p["point"], t, p["runs"][t], p["ceiling_MWh_e"])) for t in ("tuned", "robust", "balanced")]
    return jobs


def run_job(job):
    f, args = job
    try:
        globals()[f](*args)
        return None
    except Reject as e:
        return "%s: %s" % (f, e)
    except (KeyError, IndexError, TypeError, ValueError, AttributeError, ZeroDivisionError) as e:
        return "%s: malformed (%s)" % (f, type(e).__name__)


def counted_job(job):
    before = STATS.copy()
    result = run_job(job)
    change = {k: STATS[k]-before[k] for k in STATS}
    STATS.update(before)
    return result, change


def reject_literal(_):
    raise Reject("non-integer JSON number")


def authenticate(name, body, digest, pinned):
    if pinned:
        need(digest == PINS[name], "pinned digest")
    canon = json.dumps(body, sort_keys=True, separators=(",", ":"))
    need(hashlib.sha256(canon.encode("ascii")).hexdigest() == digest, "embedded digest")
    return canon


def unseal(name, blob, pinned):
    """returns the body after checking the embedded digest and, if pinned, the pinned digest"""
    try:
        need(type(blob) is bytes, "expected bytes")
        if pinned:
            need(blob.endswith(b',"sha256":"' + PINS[name].encode("ascii") + b'"}\n'), "pinned digest")
        text = blob.decode("ascii")
        doc = json.loads(text, parse_float=reject_literal, parse_constant=reject_literal)
    except (ValueError, RecursionError):
        raise Reject("unreadable certificate") from None
    keys(doc, ("body", "sha256"), name)
    canon = authenticate(name, doc["body"], doc["sha256"], pinned)
    need(text == '{"body":%s,"sha256":"%s"}\n' % (canon, doc["sha256"]), "canonical form")
    return doc["body"]


def verify(blobs, pinned=True, mapper=None):
    """{certificate: None if accepted else reason}.  mapper runs proof obligations (default serial)."""
    out, bodies = {}, {}
    for n in NAMES:
        try:
            need(n in blobs, "missing certificate")
            bodies[n] = unseal(n, blobs[n], pinned)
        except Reject as e:
            out[n] = str(e)
    for n in NAMES:
        if n in out:
            continue
        try:
            need(n != "cert4" or out.get("cert3", "absent") is None, "needs verified certificate 3")
            jobs = plan(n, bodies[n], bodies)
        except Reject as e:
            out[n] = str(e)
            continue
        except (KeyError, IndexError, TypeError, ValueError, AttributeError, ZeroDivisionError) as e:
            out[n] = "malformed (%s)" % type(e).__name__
            continue
        out[n] = None
        for r, counts in (mapper or map)(counted_job, jobs):
            for k in counts:
                STATS[k] += counts[k]
            if r is not None:
                out[n] = r
                break
    return out


def read_blobs(folder):
    out = {}
    for n in NAMES:
        path = os.path.join(folder, n + ".json")
        if os.path.isfile(path):
            with open(path, "rb") as fh:
                out[n] = fh.read()
    return out


def main(argv):
    pinned = "--unpinned" not in argv
    folder = argv[argv.index("--dir") + 1] if "--dir" in argv else os.path.join(HERE, "certs")
    with multiprocessing.get_context("fork").Pool(WORKERS) as pool:
        res = verify(read_blobs(folder), pinned, lambda f, j: pool.imap(f, j, 1))
    for n in NAMES:
        print(n, "ACCEPT" if res[n] is None else "REJECT " + res[n])
    good = all(res[n] is None for n in NAMES)
    if good:
        print(" ".join("%s=%d" % kv for kv in STATS.items()))
    print("verdict", "ACCEPT 4/4" if good else "REJECT", "pinned" if pinned else "unpinned")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
