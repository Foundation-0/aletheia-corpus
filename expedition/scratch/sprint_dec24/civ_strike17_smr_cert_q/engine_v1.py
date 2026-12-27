#!/usr/bin/env python3
"""SMRCert-Q engine: exact-rational certified enclosures for a passive SMR DHRS.

Units: kW, kJ, kg, m, s, degrees C.  Every number is an int or a Fraction; the
division operator is never used (see q()), so no float can be produced.

MODEL (lumped, quasi-steady loop momentum, Boussinesq density)
  decay heat   Q(t)  = eta P0 A [ (t+10)^(-1/5) - (t+10+Top)^(-1/5) ]
  loop         K m^2 = beta rho0 g H dT ,  m cp dT = Q   =>  m^3 = beta rho0 g H Q / (K cp)
  primary      C dT/dt = Q(t) - Qhx ,  Thot = T + dT/2 , Tcold = T - dT/2
  exchanger    Qhx = UA (T - Tpool),  UA = A (1-c)(a + eps(1-a)) / R
               R = 1/(href (m/mref)^(4/5)) + Rfix + Rf + rg c/(1-c)
  pool         dE/dt = Qhx ; sensible heat-up, then makeup phase, then level-dropping boil-off;
               wetted area fraction a and thermal-centre head H are functions of level.

REDUCTION.  C T + E = C T(0) + int_0^t Q =: W(t) exactly, so the coupled system is ONE scalar
ODE  C T' = F(t,T) = Q(t) - Qhx(t, T, E = W(t) - C T).  For T >= Tpool, raising T raises
(T - Tpool) and lowers E, hence raises a, H, m, UA: F is non-increasing in T.

ENCLOSURE.  On [t0,t1] bound F <= Gup(T) (heat at t0, W and gas at t1, flow from Q(t1)), and
F >= Glo(T) symmetrically; both are non-increasing in T.  Nodes joined linearly are a
super-solution when, with s = C (U1-U0)/(t1-t0):
   U1 >= U0 : s >= Gup(U0)  or  Gup(U1) <= 0 (barrier);     U1 < U0 : s >= Gup(U1).
Sub-solutions:
   L1 >= L0 : s <= Glo(L1);     L1 < L0 : s <= Glo(L0)  or  Glo(L1) >= 0 (barrier).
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
    if n < 0:
        raise ValueError("iroot of negative")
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
        return (a * (1 * q(1, xh) - q(1, yl)), a * (q(1, xl) - q(1, yh)),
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
def pool_state(p, E):
    """(pool temperature, water level) as functions of absorbed heat E."""
    span = p["Tsat"] - p["Tp0"]
    e1 = p["M1"] * p["cpw"] * span
    if E <= e1:
        return p["Tp0"] + q(E, p["M1"] * p["cpw"]), q(p["M1"], p["mu"])
    e2 = e1 + p["Mmk"] * (p["cpw"] * span + p["hfg"])
    if E <= e2:
        return p["Tsat"], q(p["M1"], p["mu"])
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
    x = q(m3, p["mref"] ** 3)
    x = rdown(x) if side < 0 else rup(x)
    return root_pair(x ** 4, 15)[0 if side < 0 else 1]


def gas(p, t):
    return min(p["c0"] + p["cdot"] * t, p["cvent"])


def qhx(p, T, W, c, Qm, side, mode):
    """Lower (side<0) or upper bound on exchanger duty at (T, W, c), flow from heat Qm."""
    Tp, z = pool_state(p, W - p["C"] * T)
    if T < Tp:
        raise ArithmeticError("primary below pool temperature")
    a, H = wetting(p, z)
    if "UAconst" in mode:
        return mode["UAconst"] * (T - Tp)
    if mode.get("no_uncover"):
        a, H = wetting(p, q(p["M1"], p["mu"]))
    if "mconst" in mode:
        y = flow45(p, mode["mconst"] ** 3, side)
    else:
        y = flow45(p, flow_cubed(p, H, Qm), side)
    R = q(1, p["href"] * y) + p["Rfix"] + p["Rf"] + q(p["rg"] * c, 1 - c)
    ua = q(p["Ahx"] * (1 - c) * (a + p["eps"] * (1 - a)), R)
    ua = rdown(ua) if side < 0 else rup(ua)
    return ua * (T - Tp)


# ---------------------------------------------------------------- certified stepping
def gbound(p, etam, t0, t1, side, mode):
    """Return T -> G(T), an upper (side>0) or lower bound of F on [t0,t1]."""
    d0, d1 = DK.at(t0), DK.at(t1)
    pw, pm = p["eta"] * p["P0"], etam * p["P0"]
    w0 = p["C"] * p["Tinit"]
    if side > 0:
        heat, W, c, Qm = pw * d0[1], w0 + pw * d1[3], gas(p, t1), pm * d1[0]
    else:
        heat, W, c, Qm = pw * d1[0], w0 + pw * d0[2], gas(p, t0), pm * d0[1]
    return lambda T: heat - qhx(p, T, W, c, Qm, -side, mode)


def step(p, etam, X0, t0, t1, side, mode):
    """Smallest convenient next node (int, unit 2^-NODE_BITS) passing the step test."""
    G = gbound(p, etam, t0, t1, side, mode)
    h = q(t1 - t0, p["C"])
    T0 = Fraction(X0, NODE)
    g0 = G(T0)
    probe = G(T0 + 1)
    slope = g0 - probe
    guess = T0 + q(h * g0, 1 + h * max(slope, Fraction(0)))
    bump = 1

    def ok(X):
        T1 = Fraction(X, NODE)
        d = T1 - T0
        if side > 0:
            if d >= 0:
                return d >= h * g0 or G(T1) <= 0
            return d >= h * G(T1)
        if d >= 0:
            return d <= h * G(T1)
        return d <= h * g0 or G(T1) >= 0

    base = (guess.numerator << NODE_BITS) // guess.denominator + (1 if side > 0 else 0)
    if side * g0 >= 0 and side > 0:
        e = T0 + h * g0
        base = min(base, -((-e.numerator << NODE_BITS) // e.denominator))
        cap = -((-e.numerator << NODE_BITS) // e.denominator)
    elif side < 0 and g0 <= 0:
        e = T0 + h * g0
        cap = (e.numerator << NODE_BITS) // e.denominator
    else:
        cap = None
    X = base
    while not ok(X):
        X = X + side * bump
        bump *= 2
        if cap is not None and side * (X - cap) >= 0:
            return cap
        if bump > NODE * 64:
            raise ArithmeticError("no step found")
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
    sub = LIM["Tsat_prim"] - Tmax + dT * Fraction(1, 2)
    hf = q(LIM["Fpk"] * dT, LIM["Rwf"] * sub) if sub > 0 else Fraction(10 ** 6)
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
    sub = LIM["Tsat_prim"] - Tlow + dT * Fraction(1, 2)
    if sub <= 0 or q(LIM["Fpk"] * dT, LIM["Rwf"] * sub) > LIM["HF_max"]:
        out.append("heat_flux")
    return out


def make_grid(end, hmax, div=64):
    g = [0]
    while g[-1] < end:
        t = g[-1]
        g.append(min(end, t + max(5, min(hmax, (t + 10) // div))))
    return g


def safe_tube(p_worst, p_best, grid, mode=None, rsv=NO_RESERVE):
    """Tubes run until the safety test fails or the grid ends; returns (upper, lower, k)."""
    mode = mode or {}
    U = [int(p_worst["Tinit"] * NODE)]
    L = [int(p_best["Tinit"] * NODE)]
    ew, eb = p_worst["eta"], p_best["eta"]
    ext = [Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
    for k in range(len(grid) - 1):
        t0, t1 = grid[k], grid[k + 1]
        try:
            u = step(p_worst, eb, U[-1], t0, t1, 1, mode)
            lo = step(p_best, ew, L[-1], t0, t1, -1, mode)
            mg = margins(p_worst, eb, t0, t1, Fraction(max(u, U[-1]), NODE),
                         Fraction(min(lo, L[-1]), NODE), mode)
        except ZeroDivisionError:
            break
        if not is_safe(mg, rsv):
            break
        U.append(u)
        L.append(lo)
        ext = [max(ext[0], mg[0]), max(ext[1], mg[1]), max(ext[2], mg[2]), min(ext[3], mg[3])]
    return U, L, ext


def fail_tube(p_best, etam, grid, mode=None):
    """Lower tube run to the first grid instant with a certified violation, or None."""
    mode = mode or {}
    L = [int(p_best["Tinit"] * NODE)]
    for k in range(len(grid)):
        v = violated(p_best, grid[k], Fraction(L[-1], NODE), mode)
        if v:
            return L, v
        if k + 1 < len(grid):
            L.append(step(p_best, etam, L[-1], grid[k], grid[k + 1], -1, mode))
    return None


# ---------------------------------------------------------------- certificate builders
H72 = 72 * HOUR
CLAIM_BITS = 12


def claim(ext):
    """Outward-rounded extremes (hot, clad, heat-flux ratio, wetted fraction)."""
    return {"Thot_max": q2s(rup(ext[0], CLAIM_BITS)), "Tclad_max": q2s(rup(ext[1], CLAIM_BITS)),
            "HF_max": q2s(rup(ext[2], CLAIM_BITS)), "wet_min": q2s(rdown(ext[3], CLAIM_BITS))}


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
    """Rounded constant flow and conductance of the standard averaged calculation."""
    mean_q = q(p["eta"] * p["P0"] * DK.at(H72)[2], H72)
    H = wetting(p, q(p["M1"], p["mu"]))[1]
    m = rdown(root_pair(flow_cubed(p, H, mean_q), 3)[0], 8)
    y = flow45(p, m ** 3, 1)
    c = gas(p, H72 // 2)
    R = q(1, p["href"] * y) + p["Rfix"] + p["Rf"] + q(p["rg"] * c, 1 - c)
    return m, rdown(q(p["Ahx"] * (1 - c), R), 8)


def build_cert1():
    p = num(BASE)
    grid = make_grid(H72, 300)
    m, ua = linear_constants(p)
    lin = {"mconst": m, "UAconst": ua}
    b_lin = safe_block(p, p, grid, lin)
    b_safe = safe_block(p, p, grid)
    b_fail = fail_block(p, p["eta"], grid)
    b_nu = safe_block(p, p, grid, {"no_uncover": True})
    b_cf = fail_block(p, p["eta"], grid, {"mconst": m})
    # linear-model pool inventory left at 72 h (lower bound)
    W = p["C"] * p["Tinit"] + p["P0"] * DK.at(H72)[3]
    left = pool_state(p, W - p["C"] * Fraction(b_lin["lower"][-1], NODE))[1] * p["mu"]
    # exact-model flow at the last certified-safe instant
    n = b_safe["steps"]
    d = DK.at(grid[n])
    Tl, Tu = (Fraction(b_safe[k][n], NODE) for k in ("lower", "upper"))
    zl = pool_state(p, p["C"] * (p["Tinit"] - Tl) + p["P0"] * d[3])[1]
    zu = pool_state(p, p["C"] * (p["Tinit"] - Tu) + p["P0"] * d[2])[1]
    fl = root_pair(flow_cubed(p, wetting(p, zl)[1], p["P0"] * d[0]), 3)[0]
    fu = root_pair(flow_cubed(p, wetting(p, zu)[1], p["P0"] * d[1]), 3)[1]
    return {"certificate": "linearized-blindness", "plant": BASE, "limits": LIMITS, "decay": DECAY,
            "horizon": H72, "grid": grid,
            "linear": {"m_const": q2s(m), "UA_const": q2s(ua), "tube": b_lin,
                       "pool_left_kg": q2s(rdown(left, 0))},
            "exact_safe": b_safe, "exact_violation": b_fail,
            "ablation_no_uncover": b_nu, "ablation_const_flow": b_cf,
            "flow_at_t_safe": [q2s(rdown(fl, 12)), q2s(rup(fu, 12))],
            "wet_at_t_safe": [q2s(rdown(wetting(p, zl)[0], 12)), q2s(rup(wetting(p, zu)[0], 12))]}


CLIFFS = [
    # name, varied key, plant overrides, start (safe, bad), quantum, grid(hmax, div)
    ("gas_fraction", "c0", {"M1": "160000"}, ("1/4", "2/5"), 4096, (600, 256)),
    ("pool_mass", "M1", {}, ("136000", "128000"), 1, (300, 64)),
    ("loop_resistance", "K", {"M1": "160000"}, ("7/10", "4/5"), 4096, (600, 64)),
]


def build_cliff(spec):
    """Bisect on multiples of 1/quantum to the certified-safe / certified-bad pair."""
    name, key, over, (a, b), quantum, (hmax, div) = spec
    grid = make_grid(H72, hmax, div)
    plant = dict(BASE, **over)

    def trial(n):
        p = num(dict(plant, **{key: q2s(q(n, quantum))}))
        sb = safe_block(p, p, grid)
        if sb["t_safe"] >= H72:
            return "safe", sb
        fb = fail_block(p, p["eta"], grid)
        return ("bad", fb) if fb else ("gap", None)
    lo, hi = int(s2q(a) * quantum), int(s2q(b) * quantum)
    S, B = trial(lo), trial(hi)
    if S[0] != "safe" or B[0] != "bad":
        raise ArithmeticError("cliff bracket start invalid: " + name)
    gap = None
    while abs(hi - lo) > 1:
        # shrink the safe side, then the bad side, around any undecided window
        if gap is None:
            mid = (lo + hi) // 2
        elif abs(gap[0] - lo) > 1:
            mid = (lo + gap[0]) // 2
        elif abs(hi - gap[1]) > 1:
            mid = (hi + gap[1]) // 2
        else:
            break
        r = trial(mid)
        if r[0] == "safe":
            lo, S = mid, r
        elif r[0] == "bad":
            hi, B = mid, r
        else:
            gap = (mid, mid) if gap is None else ((mid, gap[1]) if abs(mid - lo) < abs(gap[0] - lo)
                                                  else (gap[0], mid))
    s, v = q(lo, quantum), q(hi, quantum)
    return {"name": name, "key": key, "overrides": over, "grid": grid, "safe_value": q2s(s),
            "bad_value": q2s(v), "relative_width": q2s(q(abs(v - s), max(v, s))),
            "safe": S[1], "bad": B[1]}


def build_cert2(pmap=map):
    return {"certificate": "survival-cliffs", "plant": BASE, "limits": LIMITS, "decay": DECAY,
            "horizon": H72, "cliffs": list(pmap(build_cliff, CLIFFS))}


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


def ceiling_gap(p, t, side):
    """Bound on [decay heat released] - [pool capacity + admissible primary storage] at t."""
    d = DK.at(t)
    pw = p["eta"] * p["P0"]
    cap = (p["M1"] + p["Mmk"]) * (p["cpw"] * (p["Tsat"] - p["Tp0"]) + p["hfg"])
    dT = loop_dt(p, HMAX, pw * d[0 if side < 0 else 1])[0 if side < 0 else 1]
    top = LIM["Tsat_prim"] - LIM["dTsub_min"] - dT * Fraction(1, 2)
    rel = pw * d[2 if side < 0 else 3]
    return rel - cap - p["C"] * (top - p["Tinit"])


def ceiling(p):
    """Smallest integer second at which coping is certified impossible."""
    lo, hi = 0, 1000 * HOUR
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ceiling_gap(p, mid, -1) > 0:
            hi = mid
        else:
            lo = mid
    return hi


def ua_floor(p, t):
    """Any DHRS must average at least this conductance over [0,t] (kW/K)."""
    lim = LIM["Tsat_prim"] - LIM["dTsub_min"]
    rel = p["eta"] * p["P0"] * DK.at(t)[2] - p["C"] * (lim - p["Tinit"])
    return q(rel, t * (lim - p["Tp0"]))


def build_cert4(cert3):
    p = num(UPGRADE)
    grid = make_grid(150 * HOUR, 300)
    tube = safe_block(p, p, grid)
    tc = ceiling(p)
    ts = tube["t_safe"]
    tstar = max(range(60, 6 * HOUR, 60), key=lambda t: ua_floor(p, t))
    cap = (p["M1"] + p["Mmk"]) * (p["cpw"] * (p["Tsat"] - p["Tp0"]) + p["hfg"])
    cells = []
    for c in cert3["cells"]:
        b = cell_plants(UPGRADE, c["index"])[1]
        x = ceiling(b)
        cells.append({"index": c["index"], "ceiling": x,
                      "efficiency": q2s(q(c["upgrade"]["t_safe"], x))})
    eff = [s2q(c["efficiency"]) for c in cells]
    return {"certificate": "first-law-ceiling", "plant": UPGRADE, "limits": LIMITS, "decay": DECAY,
            "head_max": q2s(HMAX), "grid": grid, "upgrade": tube, "pool_capacity_kJ": q2s(cap),
            "ceiling": tc, "ceiling_feasible": tc - 60, "efficiency": q2s(q(ts, tc)),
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
    c3 = build_cert3(pmap)
    return {"cert1": build_cert1(), "cert2": build_cert2(pmap), "cert3": c3,
            "cert4": build_cert4(c3)}


def main(argv):
    out = CERT_DIR
    if len(argv) > 2 and argv[1] == "--out":
        out = argv[2]
    os.makedirs(out, exist_ok=True)
    import multiprocessing
    with multiprocessing.get_context("fork").Pool() as pool:
        certs = build_all(pool.map)
    for name in sorted(certs):
        dump(certs[name], os.path.join(out, name + ".json"))
        print(name, digest(certs[name]))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
