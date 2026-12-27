#!/usr/bin/env python3
"""SMRCert-Q engine: exact-rational certified enclosures for a passive SMR DHRS.

Units: kW, kJ, kg, m, s, degrees C.  Every number is an int or a Fraction; the
division operator is never used (see q()), so no float can be produced.

MODEL (lumped, quasi-steady loop momentum, Boussinesq density)
  decay heat   Q(t)  = eta P0 A [ (t+10)^(-1/5) - (t+10+Top)^(-1/5) ]
  loop         K m^2 = beta rho0 g H dT ,  m cp dT = Q   =>  m^3 = beta rho0 g H Q / (K cp)
               dT is the algebraic core rise. Qhx need not equal Q during storage.
  primary      C dT/dt = Q(t) - Qhx ,  Thot = T + dT/2 , Tcold = T - dT/2
  exchanger    Qhx = UA (T - Tpool),  UA = A (1-c)(a + eps(1-a)) / R
               R = 1/(href (m/mref)^(4/5)) + Rfix + Rf + rg c/(1-c)
  pool         dE/dt = Qhx ; sensible heat-up, then makeup phase, then level-dropping boil-off;
               wetted area fraction a and thermal-centre head H are functions of level.
  flux proxy   q_peak = Fpk Q/Aheat, q_crit = Rwf m cp (Tsat_prim - Tcold)/Aheat.
               This algebraic excursion criterion has no empirical DNB calibration.

REDUCTION.  C T + E = C T(0) + int_0^t Q =: W(t) exactly, so the coupled system is ONE scalar
ODE  C T' = F(t,T) = Q(t) - Qhx(t, T, E = W(t) - C T).  For T >= Tpool, raising T raises
(T - Tpool) and lowers E, hence raises a, H, m, UA: F is non-increasing in T.

ENCLOSURE.  On [t0,t1] bound F <= Gup(T) (heat at t0, W and gas at t1, flow from Q(t1)), and
F >= Glo(T) symmetrically; both are non-increasing in T.  Nodes joined linearly are a
super-solution when, with s = C (U1-U0)/(t1-t0):
   s >= Gup(min(U0,U1));    sub-solutions:    s <= Glo(max(L0,L1)).
(Explicit when the node moves against the contraction, implicit when it moves with it.)
The tube [L,U] therefore contains the exact solution at every t (not only at nodes) and its
width is a proved bound on the total truncation plus rounding error.
"""
import hashlib
import json
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(HERE, "certs")
NODE_BITS = 20
NODE = 1 << NODE_BITS
RB = 44
HOUR = 3600
WORKERS = 8


def q(a, b=1):
    """Exact quotient; rejects anything that is not int or Fraction."""
    for v in (a, b):
        if type(v) is not int and type(v) is not Fraction:
            raise TypeError("non-exact operand")
    return Fraction(a, b)


def s2q(s):
    return Fraction(s)


def q2s(x):
    x = q(x)
    return "%d/%d" % (x.numerator, x.denominator) if x.denominator != 1 else str(x.numerator)


def rdown(x, bits=RB):
    return Fraction((x.numerator << bits) // x.denominator, 1 << bits)


def rup(x, bits=RB):
    return Fraction(-((-x.numerator << bits) // x.denominator), 1 << bits)


def iroot(n, k):
    """floor(n^(1/k)) by integer Newton iteration from above."""
    if type(n) is not int or type(k) is not int or n < 0 or k < 1:
        raise ValueError("invalid integer root")
    if n < 2:
        return n
    x = 1 << (-(-n.bit_length() // k))
    while True:
        y = ((k - 1) * x + n // x ** (k - 1)) // k
        if y >= x:
            return x
        x = y


def root_pair(x, k, bits=RB):
    """Dyadic lo <= x^(1/k) <= hi with hi - lo = 2^-bits."""
    r = iroot((x.numerator << (k * bits)) // x.denominator, k)
    return Fraction(r, 1 << bits), Fraction(r + 1, 1 << bits)


# ---------------------------------------------------------------- parameters
DECAY = {"A": "311/5000", "shift": "10", "Top": "63072000"}

BASE = {
    "P0": "160000", "eta": "1", "Tinit": "285", "C": "150000", "cpp": "26/5",
    "beta": "1/400", "rho0": "745", "g": "981/100", "K": "2/5", "zcore": "-2",
    "banks": [["5", "8", "1"]],
    "Ahx": "10", "href": "6", "mref": "75", "Rfix": "1/4", "Rf": "1/10",
    "rg": "2", "c0": "1/25", "cdot": "1/3600000", "cvent": "1", "eps": "1/50",
    "M1": "120000", "Mmk": "0", "mu": "12000", "Tp0": "30", "Tsat": "100",
    "hfg": "2257", "cpw": "21/5",
}
UPGRADE = dict(BASE, banks=[["5", "8", "1/2"], ["1", "4", "1/2"]],
               M1="60000", Mmk="60000", mu="6000", cvent="2/25")
LIMITS = {
    "Tclad_max": "345", "HF_max": "4/5", "Tsat_prim": "330", "dTsub_min": "15",
    "wet_min": "1/50", "Fpk": "2", "Aheat": "580", "Rwf": "87/100", "hcore": "4",
}


def num(d):
    out = {}
    for k, v in d.items():
        out[k] = [tuple(s2q(x) for x in b) for b in v] if k == "banks" else s2q(v)
    return out


LIM = num(LIMITS)
DEC = num(DECAY)


# ---------------------------------------------------------------- decay heat
class Decay:
    """phi(t) = Q/(eta P0) and its exact antiderivative Phi(t), as rational enclosures."""

    def __init__(self):
        self.memo = {}
        self.zero = self.prim(0)

    def prim(self, t):
        """Enclosures of phi and of (5/4)A[x^(4/5) - y^(4/5)], x=t+10, y=x+Top."""
        x = DEC["shift"] + t
        y = x + DEC["Top"]
        xl, xh = root_pair(x, 5, 60)
        yl, yh = root_pair(y, 5, 60)
        a = DEC["A"]
        b = a * Fraction(5, 4)
        return (a * (q(1, xh) - q(1, yl)), a * (q(1, xl) - q(1, yh)),
                b * (q(x, xh) - q(y, yl)), b * (q(x, xl) - q(y, yh)))

    def at(self, t):
        """(phi_lo, phi_hi, Phi_lo, Phi_hi) at integer time t >= 0."""
        r = self.memo.get(t)
        if r is None:
            p = self.prim(t)
            z = self.zero
            r = (rdown(p[0]), rup(p[1]), rdown(p[2] - z[3]), rup(p[3] - z[2]))
            if t == 0:
                r = (r[0], r[1], Fraction(0), Fraction(0))
            self.memo[t] = r
        return r


DK = Decay()


# ---------------------------------------------------------------- constitutive laws
def derived(p):
    """Per-plant constants, computed once (plants are not modified after first use)."""
    d = p.get("_d")
    if d is None:
        span = p["Tsat"] - p["Tp0"]
        e1 = p["M1"] * p["cpw"] * span
        z0 = q(p["M1"], p["mu"])
        d = p["_d"] = {
            "e1": e1, "e2": e1 + p["Mmk"] * (p["cpw"] * span + p["hfg"]), "z0": z0,
            "warm": q(1, p["M1"] * p["cpw"]), "wet0": wetting(p, z0),
            "x": q(p["beta"] * p["rho0"] * p["g"], p["K"] * p["cpp"] * p["mref"] ** 3)}
    return d


def pool_state(p, E):
    """(pool temperature, water level) as functions of absorbed heat E."""
    d = derived(p)
    e2 = d["e2"]
    if E <= d["e1"]:
        return p["Tp0"] + E * d["warm"], d["z0"]
    if E <= e2:
        return p["Tsat"], d["z0"]
    left = max(Fraction(0), p["M1"] - q(E - e2, p["hfg"]))
    return p["Tsat"], q(left, p["mu"])


def wetting(p, z):
    """(wetted area fraction, thermal-centre head above the core)."""
    a = Fraction(0)
    mom = Fraction(0)
    low = None
    for zb, zt, f in p["banks"]:
        w = min(max(z - zb, Fraction(0)), zt - zb)
        part = f * q(w, zt - zb)
        a += part
        mom += part * (zb + w * Fraction(1, 2))
        low = zb if low is None else min(low, zb)
    return a, (q(mom, a) if a > 0 else low) - p["zcore"]


def flow_cubed(p, H, Q):
    return q(p["beta"] * p["rho0"] * p["g"] * H * Q, p["K"] * p["cpp"])


def flow45(p, m3, side):
    """Bound on (m/mref)^(4/5) = ((m/mref)^3)^(4/15)."""
    return pow415(q(m3, p["mref"] ** 3), side)


def pow415(x, side):
    x = rdown(x) if side < 0 else rup(x)
    return root_pair(x ** 4, 15, 36)[0 if side < 0 else 1]


def gas(p, t):
    return min(p["c0"] + p["cdot"] * t, p["cvent"])


def qhx(p, T, W, c, Qm, side, mode):
    """Lower (side<0) or upper bound on exchanger duty at (T, W, c), flow from heat Qm."""
    Tp, z = pool_state(p, W - p["C"] * T)
    if T < Tp:
        raise ArithmeticError("primary below pool temperature")
    if "UAconst" in mode:
        return mode["UAconst"] * (T - Tp), mode["UAconst"]
    dv = derived(p)
    a, H = dv["wet0"] if (z == dv["z0"] or mode.get("no_uncover")) else wetting(p, z)
    if "mconst" in mode:
        y = flow45(p, mode["mconst"] ** 3, side)
    else:
        y = pow415(dv["x"] * H * Qm, side)
    R = q(1, p["href"] * y) + p["Rfix"] + p["Rf"] + q(p["rg"] * c, 1 - c)
    ua = q(p["Ahx"] * (1 - c) * (a + p["eps"] * (1 - a)), R)
    ua = rdown(ua, 40) if side < 0 else rup(ua, 40)
    return ua * (T - Tp), ua


# ---------------------------------------------------------------- certified stepping
def gbound(p, etam, t0, t1, side, mode):
    """Return T -> (G(T), UA): G is an upper (side>0) or lower bound of F on [t0,t1]."""
    d0, d1 = DK.at(t0), DK.at(t1)
    pw, pm = p["eta"] * p["P0"], etam * p["P0"]
    w0 = p["C"] * p["Tinit"]
    if side > 0:
        heat, W, c, Qm = rup(pw * d0[1], 32), w0 + rup(pw * d1[3], 12), gas(p, t1), pm * d1[0]
    else:
        heat, W, c, Qm = rdown(pw * d1[0], 32), w0 + rdown(pw * d0[2], 12), gas(p, t0), pm * d0[1]

    def G(T):
        duty, ua = qhx(p, T, W, c, Qm, -side, mode)
        return heat - duty, ua
    return G


def node_out(x, side):
    """Round a temperature outward to the node lattice."""
    if side > 0:
        return -((-x.numerator << NODE_BITS) // x.denominator)
    return (x.numerator << NODE_BITS) // x.denominator


def step(p, etam, X0, t0, t1, side, mode, memo):
    """Next node: explicit if moving outward, otherwise implicit with a carried secant slope."""
    G = gbound(p, etam, t0, t1, side, mode)
    h = q(t1 - t0, p["C"])
    T0 = Fraction(X0, NODE)
    g0, ua = G(T0)
    if side * g0 >= 0:
        return node_out(T0 + h * g0, side)
    slope = memo.get(side, ua)
    X = node_out(T0 + q(h * g0, 1 + h * slope), side)
    while True:
        T1 = Fraction(X, NODE)
        g1 = G(T1)[0]
        lack = side * (h * g1 - (T1 - T0))
        if lack <= 0:
            break
        X = node_out(T1 + side * lack, side)
    if T1 != T0:
        memo[side] = rdown(max(q(g0 - g1, T0 - T1) * -1, Fraction(0)), 20)
    return X


def loop_dt(p, H, Q):
    """Enclosure of dT = (Q^2 K / (beta rho0 g H cp^2))^(1/3)."""
    x = q(Q * Q * p["K"], p["beta"] * p["rho0"] * p["g"] * H * p["cpp"] ** 2)
    return root_pair(x, 3)


def margins(p, etam, t0, t1, Tmax, Tmin, mode):
    """Worst-case (Thot, Tclad, HF, wetted fraction) over the whole step."""
    d0, d1 = DK.at(t0), DK.at(t1)
    Q = p["eta"] * p["P0"] * d0[1]
    W = p["C"] * p["Tinit"] + p["eta"] * p["P0"] * d1[3]
    _, z = pool_state(p, W - p["C"] * Tmin)
    if mode.get("no_uncover") or "UAconst" in mode:
        z = q(p["M1"], p["mu"])
    a, H = wetting(p, z)
    if "mconst" in mode:
        dT = q(Q, mode["mconst"] * p["cpp"])
        y = flow45(p, mode["mconst"] ** 3, -1)
    else:
        dT = loop_dt(p, H, Q)[1]
        y = flow45(p, flow_cubed(p, H, etam * p["P0"] * d1[0]), -1)
    hot = Tmax + dT * Fraction(1, 2)
    clad = hot + q(LIM["Fpk"] * Q, LIM["Aheat"] * LIM["hcore"] * y)
    # For Tmax < Tsat the ratio increases with both Tmax and dT. Above
    # saturation the hot-leg test already fails and no safe bound is issued.
    sub = LIM["Tsat_prim"] - Tmax + dT * Fraction(1, 2)
    hf = q(LIM["Fpk"] * dT, LIM["Rwf"] * sub) if Tmax < LIM["Tsat_prim"] else Fraction(1)
    return hot, clad, hf, a


NO_RESERVE = (Fraction(0), Fraction(0), Fraction(0))
RESERVE = (Fraction(2), Fraction(5), Fraction(1, 100))


def is_safe(mg, rsv=NO_RESERVE):
    return (mg[0] <= LIM["Tsat_prim"] - LIM["dTsub_min"] - rsv[0]
            and mg[1] <= LIM["Tclad_max"] - rsv[1]
            and mg[2] <= LIM["HF_max"] - rsv[2] and mg[3] >= LIM["wet_min"])


def violated(p, t, Tlow, mode):
    """Certified violation at instant t: which trips are exceeded by lower bounds."""
    Q = p["eta"] * p["P0"] * DK.at(t)[0]
    H = wetting(p, q(p["M1"], p["mu"]))[1]
    dT = q(Q, mode["mconst"] * p["cpp"]) if "mconst" in mode else loop_dt(p, H, Q)[0]
    out = []
    if Tlow + dT * Fraction(1, 2) > LIM["Tsat_prim"] - LIM["dTsub_min"]:
        out.append("subcooling")
    threshold = LIM["HF_max"] * LIM["Rwf"]
    if (LIM["Fpk"] - threshold * Fraction(1, 2)) * dT > threshold * (LIM["Tsat_prim"] - Tlow):
        out.append("heat_flux")
    return out


def make_grid(end, hmax, div=64, hmin=5):
    g = [0]
    while g[-1] < end:
        t = g[-1]
        g.append(min(end, t + max(hmin, min(hmax, (t + 10) // div))))
    return g


def safe_tube(p_worst, p_best, grid, mode=None, rsv=NO_RESERVE):
    """Return upper nodes, lower nodes and extrema through the last certified step."""
    mode = mode or {}
    U = [int(p_worst["Tinit"] * NODE)]
    L = [int(p_best["Tinit"] * NODE)]
    ew, eb = p_worst["eta"], p_best["eta"]
    ext = [Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
    memo = {}
    for k in range(len(grid) - 1):
        t0, t1 = grid[k], grid[k + 1]
        u = step(p_worst, eb, U[-1], t0, t1, 1, mode, memo)
        lo = step(p_best, ew, L[-1], t0, t1, -1, mode, memo)
        mg = margins(p_worst, eb, t0, t1, Fraction(max(u, U[-1]), NODE),
                     Fraction(min(lo, L[-1]), NODE), mode)
        if not is_safe(mg, rsv):
            break
        U.append(u)
        L.append(lo)
        ext = [max(ext[0], mg[0]), max(ext[1], mg[1]), max(ext[2], mg[2]), min(ext[3], mg[3])]
    return U, L, ext


def fail_tube(p_best, etam, grid, mode=None):
    """Lower tube run to the first grid instant with a certified violation, or None."""
    mode = mode or {}
    memo = {}
    L = [int(p_best["Tinit"] * NODE)]
    for k in range(len(grid)):
        v = violated(p_best, grid[k], Fraction(L[-1], NODE), mode)
        if v:
            return L, v
        if k + 1 < len(grid):
            L.append(step(p_best, etam, L[-1], grid[k], grid[k + 1], -1, mode, memo))
    return None


# ---------------------------------------------------------------- certificate builders
H72 = 72 * HOUR
CLAIM_BITS = 12


def claim(ext):
    """Outward-rounded extremes (hot, clad, heat-flux ratio, wetted fraction)."""
    flux = rup(ext[2], CLAIM_BITS)
    if flux > LIM["HF_max"]:
        flux = rup(ext[2], 20)
    return {"Thot_max": q2s(rup(ext[0], CLAIM_BITS)), "Tclad_max": q2s(rup(ext[1], CLAIM_BITS)),
            "HF_max": q2s(flux), "wet_min": q2s(rdown(ext[3], CLAIM_BITS))}


def safe_block(pw, pb, grid, mode=None, rsv=NO_RESERVE):
    U, L, ext = safe_tube(pw, pb, grid, mode, rsv)
    n = len(U) - 1
    return {"kind": "safe", "steps": n, "t_safe": grid[n], "upper": U, "lower": L,
            "claims": claim(ext)}


def fail_block(pb, etam, grid, mode=None):
    r = fail_tube(pb, etam, grid, mode)
    if r is None:
        return None
    n = len(r[0]) - 1
    return {"kind": "violation", "steps": n, "t_violation": grid[n], "lower": r[0], "trips": r[1]}


def linear_constants(p):
    """Constant flow (loop balance at scram power) and conductance (mean gas) of the linear model."""
    H = wetting(p, q(p["M1"], p["mu"]))[1]
    m = rdown(root_pair(flow_cubed(p, H, p["eta"] * p["P0"] * DK.at(0)[0]), 3)[0], 8)
    y = flow45(p, m ** 3, 1)
    c = gas(p, H72 // 2)
    R = q(1, p["href"] * y) + p["Rfix"] + p["Rf"] + q(p["rg"] * c, 1 - c)
    return m, rdown(q(p["Ahx"] * (1 - c), R), 8)


def cert1_part(name):
    p = num(BASE)
    grid = make_grid(H72, 300)
    m, ua = linear_constants(p)
    if name == "linear":
        return safe_block(p, p, grid, {"mconst": m, "UAconst": ua})
    if name == "exact_safe":
        return safe_block(p, p, grid)
    if name == "exact_violation":
        return fail_block(p, p["eta"], grid)
    if name == "ablation_no_uncover":
        return safe_block(p, p, grid, {"no_uncover": True})
    if name == "ablation_const_flow_safe":
        return safe_block(p, p, grid, {"mconst": m})
    return fail_block(p, p["eta"], grid, {"mconst": m})


PARTS1 = ("linear", "exact_safe", "exact_violation", "ablation_no_uncover",
          "ablation_const_flow_safe", "ablation_const_flow")


def build_cert1(pmap=map):
    blk = dict(zip(PARTS1, pmap(cert1_part, PARTS1)))
    p = num(BASE)
    grid = make_grid(H72, 300)
    m, ua = linear_constants(p)
    b_lin, b_safe = blk["linear"], blk["exact_safe"]
    w0 = p["C"] * p["Tinit"]
    # linear-model pool inventory left at 72 h (lower bound)
    W = w0 + p["P0"] * DK.at(H72)[3]
    left = pool_state(p, W - p["C"] * Fraction(b_lin["lower"][-1], NODE))[1] * p["mu"]
    # exact-model flow and wetted area at the last certified-safe instant
    n = b_safe["steps"]
    d = DK.at(grid[n])
    Tl, Tu = (Fraction(b_safe[k][n], NODE) for k in ("lower", "upper"))
    zl = pool_state(p, w0 - p["C"] * Tl + p["P0"] * d[3])[1]
    zu = pool_state(p, w0 - p["C"] * Tu + p["P0"] * d[2])[1]
    fl = root_pair(flow_cubed(p, wetting(p, zl)[1], p["P0"] * d[0]), 3)[0]
    fu = root_pair(flow_cubed(p, wetting(p, zu)[1], p["P0"] * d[1]), 3)[1]
    return {"certificate": "linearized-blindness", "plant": BASE, "limits": LIMITS, "decay": DECAY,
            "horizon": H72, "grid": grid,
            "linear": {"m_const": q2s(m), "UA_const": q2s(ua), "tube": b_lin,
                       "pool_left_kg": q2s(rdown(left, 0))},
            "exact_safe": b_safe, "exact_violation": blk["exact_violation"],
            "ablation_no_uncover": blk["ablation_no_uncover"],
            "ablation_const_flow_safe": blk["ablation_const_flow_safe"],
            "ablation_const_flow": blk["ablation_const_flow"],
            "flow_at_t_safe": [q2s(rdown(fl, 12)), q2s(rup(fu, 12))],
            "wet_at_t_safe": [q2s(rdown(wetting(p, zl)[0], 12)), q2s(rup(wetting(p, zu)[0], 12))]}


CLIFFS = {
    # varied key, plant overrides, search start (safe, bad), quantum, grid(hmax, div, hmin), witness
    "gas_fraction": ("c0", {"M1": "160000"}, (1024, 1638), 4096, (600, 256, 5), (1225, 1228)),
    "pool_mass": ("M1", {}, (136000, 128000), 1, (300, 64, 5), (131045, 130914)),
    "loop_resistance": ("K", {"M1": "160000"}, (2867, 3277), 4096, (600, 128, 1), (3247, 3251)),
}


def cliff_side(job):
    """Tube at witness numerator n on the requested side; None if not certified."""
    name, side, n = job
    key, over, _, quantum, g, _ = CLIFFS[name]
    grid = make_grid(H72, *g)
    p = num(dict(BASE, **dict(over, **{key: q2s(q(n, quantum))})))
    if side == "safe":
        b = safe_block(p, p, grid)
        return b if b["t_safe"] == H72 else None
    return fail_block(p, p["eta"], grid)


def search_cliff(job):
    """Offline bisection for the extreme certified numerator on one side (not used by builds)."""
    name, side = job
    good, other = CLIFFS[name][2] if side == "safe" else CLIFFS[name][2][::-1]
    while abs(good - other) > 1:
        mid = (good + other) // 2
        if cliff_side((name, side, mid)) is not None:
            good = mid
        else:
            other = mid
    return name, side, good


def build_cert2(pmap=map):
    jobs = [(n, sd, CLIFFS[n][5][i]) for n in CLIFFS for i, sd in enumerate(("safe", "bad"))]
    blk = {j[:2]: b for j, b in zip(jobs, pmap(cliff_side, jobs))}
    out = []
    for name, (key, over, _, quantum, g, (ns, nb)) in CLIFFS.items():
        if blk[name, "safe"] is None or blk[name, "bad"] is None:
            raise ArithmeticError("cliff witness not certified: " + name)
        s, v = q(ns, quantum), q(nb, quantum)
        out.append({"name": name, "key": key, "overrides": over, "grid": make_grid(H72, *g),
                    "safe_value": q2s(s), "bad_value": q2s(v),
                    "relative_width": q2s(q(abs(v - s), max(v, s))),
                    "safe": blk[name, "safe"], "bad": blk[name, "bad"]})
    return {"certificate": "survival-cliffs", "plant": BASE, "limits": LIMITS, "decay": DECAY,
            "horizon": H72, "cliffs": out}


BOX = {"eta": ["9/10", "11/10"], "s": ["0", "1"], "Tp0": ["20", "45"]}
SMAP = {"Rf": ["1/20", "1/5"], "c0": ["1/50", "3/50"]}
SPLIT = 4


def cell_edges(axis, i):
    a, b = (s2q(x) for x in BOX[axis])
    return a + (b - a) * q(i, SPLIT), a + (b - a) * q(i + 1, SPLIT)


def cell_plants(base, idx):
    """(worst, best) parameter corners of one cell for the given architecture."""
    e, s, t = (cell_edges(ax, i) for ax, i in zip(("eta", "s", "Tp0"), idx))
    out = []
    for j in (1, 0):
        p = num(base)
        p["eta"], p["Tp0"] = e[j], t[j]
        for k, (u, v) in SMAP.items():
            p[k] = s2q(u) + (s2q(v) - s2q(u)) * s[j]
        out.append(p)
    return out


G3 = make_grid(170 * HOUR, 1200)


def build_cell(idx):
    w, b = cell_plants(UPGRADE, idx)
    up = safe_block(w, b, G3, None, RESERVE)
    w, b = cell_plants(BASE, idx)
    lo = fail_block(b, w["eta"], G3)
    return {"index": list(idx), "upgrade": up, "baseline": lo,
            "gain": q2s(q(up["t_safe"], lo["t_violation"]) - 1)}


def build_cert3(pmap=map):
    idx = [(i, j, k) for i in range(SPLIT) for j in range(SPLIT) for k in range(SPLIT)]
    cells = list(pmap(build_cell, idx))
    tu = min(c["upgrade"]["t_safe"] for c in cells)
    tb = max(c["baseline"]["t_violation"] for c in cells)
    return {"certificate": "dual-elevation-upgrade", "baseline_plant": BASE,
            "upgrade_plant": UPGRADE, "limits": LIMITS, "decay": DECAY, "box": BOX, "smap": SMAP,
            "split": SPLIT, "reserve": [q2s(x) for x in RESERVE], "grid": G3, "cells": cells,
            "min_gain": q2s(min(s2q(c["gain"]) for c in cells)),
            "uniform_gain": q2s(q(tu, tb) - 1), "min_upgrade_t": tu, "max_baseline_t": tb}


HMAX = Fraction(12)


def primary_allowance(p, rate, side):
    """Storage is largest at maximum head and minimum admissible core rise."""
    dT = loop_dt(p, HMAX, rate)[0 if side > 0 else 1]
    top = LIM["Tsat_prim"] - LIM["dTsub_min"] - dT * Fraction(1, 2)
    return p["C"] * (top - p["Tinit"])


def ceiling_gap(p, t, side):
    """Bound on [decay heat released] - [pool capacity + admissible primary storage] at t."""
    d = DK.at(t)
    pw = p["eta"] * p["P0"]
    cap = (p["M1"] + p["Mmk"]) * (p["cpw"] * (p["Tsat"] - p["Tp0"]) + p["hfg"])
    rel = pw * d[2 if side < 0 else 3]
    return rel - cap - primary_allowance(p, pw * d[0 if side < 0 else 1], -side)


def ceiling(p):
    """Bracket a sign change of the necessary energy test to adjacent seconds."""
    lo, hi = 0, 1000 * HOUR
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ceiling_gap(p, mid, -1) > 0:
            hi = mid
        else:
            lo = mid
    if ceiling_gap(p, lo, 1) >= 0 or ceiling_gap(p, hi, -1) <= 0:
        raise ArithmeticError("unresolved energy bracket")
    return hi


def ua_floor(p, t):
    """Any DHRS must average at least this conductance over [0,t] (kW/K)."""
    lim = LIM["Tsat_prim"] - LIM["dTsub_min"]
    rel = p["eta"] * p["P0"] * DK.at(t)[2] - p["C"] * (lim - p["Tinit"])
    return q(rel, t * (lim - p["Tp0"]))


G4 = make_grid(150 * HOUR, 300)


def cert4_tube(_=None):
    p = num(UPGRADE)
    return safe_block(p, p, G4)


def cell_ceiling(idx):
    return ceiling(cell_plants(UPGRADE, idx)[1])


def build_cert4(cert3, pmap=map):
    p = num(UPGRADE)
    tube = list(pmap(cert4_tube, [None]))[0]
    tc = ceiling(p)
    ts = tube["t_safe"]
    tstar = max(range(60, 6 * HOUR, 60), key=lambda t: ua_floor(p, t))
    cap = (p["M1"] + p["Mmk"]) * (p["cpw"] * (p["Tsat"] - p["Tp0"]) + p["hfg"])
    cells = []
    ceil = pmap(cell_ceiling, [c["index"] for c in cert3["cells"]])
    for c, x in zip(cert3["cells"], ceil):
        cells.append({"index": c["index"], "ceiling": x,
                      "efficiency": q2s(q(c["upgrade"]["t_safe"], x))})
    eff = [s2q(c["efficiency"]) for c in cells]
    return {"certificate": "first-law-ceiling", "plant": UPGRADE, "limits": LIMITS, "decay": DECAY,
            "head_max": q2s(HMAX), "grid": G4, "upgrade": tube, "pool_capacity_kJ": q2s(cap),
            "ceiling": tc, "ceiling_feasible": tc - 1, "efficiency": q2s(q(ts, tc)),
            "released_lower_kJ": q2s(rdown(p["P0"] * DK.at(tc)[2], 0)),
            "storage_upper_kJ": q2s(rup(primary_allowance(p, p["P0"] * DK.at(tc)[0], 1), 0)),
            "energy_efficiency": q2s(rdown(q(p["P0"] * DK.at(ts)[2], p["P0"] * DK.at(tc)[3]), 20)),
            "ua_floor_time": tstar, "ua_floor": q2s(rdown(ua_floor(p, tstar), 12)),
            "cells": cells, "min_cell_efficiency": q2s(min(eff))}


def canon(body):
    return json.dumps(body, sort_keys=True, separators=(",", ":"))


def digest(body):
    return hashlib.sha256(canon(body).encode("ascii")).hexdigest()


def dump(body, path):
    with open(path, "w", encoding="ascii") as fh:
        fh.write('{"body":' + canon(body) + ',"sha256":"' + digest(body) + '"}\n')


def build_all(pmap=map):
    c1, c2, c3 = build_cert1(pmap), build_cert2(pmap), build_cert3(pmap)
    return {"cert1": c1, "cert2": c2, "cert3": c3, "cert4": build_cert4(c3, pmap)}


def main(argv):
    import multiprocessing
    with multiprocessing.get_context("fork").Pool(WORKERS) as pool:
        def pmap(fn, items):
            return pool.map(fn, items, 1)
        if argv[1:] == ["--search"]:
            for r in pmap(search_cliff, [(n, sd) for n in CLIFFS for sd in ("safe", "bad")]):
                print(*r)
            return 0
        certs = build_all(pmap)
    out = argv[2] if len(argv) > 2 and argv[1] == "--out" else CERT_DIR
    os.makedirs(out, exist_ok=True)
    for name in sorted(certs):
        dump(certs[name], os.path.join(out, name + ".json"))
        print(name, digest(certs[name]))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
