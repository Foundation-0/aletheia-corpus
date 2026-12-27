#!/usr/bin/env python3
"""Static ceilings, pulsed designs, site pairs and energy accounts.

Standard library only. The numerics live in catalysis_kernel.c, which
run_all.py compiles and passes in with --lib. Every search is seeded, so two
runs on one machine write identical bytes.

  dynamic_catalysis_solver.py --lib kernel.so --out results.json [--workers 4]
"""
import argparse
import ctypes
import json
import math
import random
import sys
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction

D = ctypes.c_double
QE = 1.602176634e-19

# Illustrative parameters, not a fit to any metal. Energies in eV.
BASE = {
    "k": [1e3, 1e2, 1e3, 1e3, 1e1],  # N2 adsorption, first and later N steps, Volmer, Heyrovsky (1/s)
    "alpha": 1.3, "delta": 0.6,      # scaling line of *N2H against *N2
    "alpha_H": 0.6, "delta_H": 0.1,  # scaling line of *H against *N2
    "C_dl": 20.0,                    # microfarad per square centimetre
    "RT": 0.0256926, "sites": 1.5e15, "anode": 1.229, "n_e": 6.0, "E0": 0.056,
    "z": [0.0, 1.0, 5.0, 1.0, 1.0], "beta": [0.0, 0.5, 0.1, 0.5, 0.5],
    "Rs": 1.0, "k_tafel": 0.0, "w_HH": 0.0, "w_HN": 0.0, "k_hop": 1e6, "shift": 0.0,
}
SCORE = ["TOF", "FE", "eta", "cap", "power", "dissipation", "h2_out", "h2_in", "peak_phase_current", "closure"]
ACCOUNTS = ["regenerative", "one_way"]
TARGETS = [0.2, 0.35, 0.5, 0.65, 0.8]
HEADLINE = 0.5


class SolverError(RuntimeError):
    pass


def require(ok, message):
    if not ok:
        raise SolverError(message)


def vec(values):
    return (D * len(values))(*values)


def flat(rows):
    return [v for row in rows for v in row]


def clean(value):
    """Round floats to 11 significant digits, recursively."""
    if isinstance(value, float):
        require(math.isfinite(value), "non-finite number in results")
        return float("%.11g" % value)
    if isinstance(value, dict):
        return {k: clean(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [clean(v) for v in value]
    return value


class Kernel:
    def __init__(self, path):
        self.lib = ctypes.CDLL(path)
        require(self.lib.dc_cfg_length() == 31 and self.lib.dc_score_length() == len(SCORE), "kernel layout mismatch")

    # ---- nitrogen against hydrogen -------------------------------------
    @staticmethod
    def cfg(p):
        require(all(len(p[name]) == 5 for name in ("z", "beta", "k")), "rate array size")
        return vec([*p["k"], p["alpha"], p["delta"], p["alpha_H"], p["delta_H"], p["C_dl"], p["RT"], p["sites"],
                    p["anode"], p["n_e"], p["E0"], *p["z"], *p["beta"], p["Rs"], p["k_tafel"], p["w_HH"], p["w_HN"],
                    p["k_hop"], p["shift"]])

    def evaluate(self, p, x, K=2, kind=0, account=0, blocks=1, stairs=24, detail=False):
        require(blocks in (1, 2) and 1 <= K <= 128 and kind in range(4) and 2 <= stairs <= 128, "invalid wave")
        require(len(x) == (1 if blocks == 1 else 3) + (3 if kind else (1 if K == 1 else 2*K+1)), "design size")
        r, phases = (D * len(SCORE))(), ctypes.c_int()
        U, dt, flux, start = (D * 128)(), (D * 128)(), (D * (128 * 14))(), (D * (128 * 8))()
        bad = self.lib.dc_nitrogen(self.cfg(p), blocks, kind, K, stairs, account, D(1e-7), D(5e-11), vec(x), r,
                                   ctypes.byref(phases), U, dt, flux, start)
        require(bad == 0, "limit cycle did not close: %r" % (x,))
        out = dict(zip(SCORE, r))
        if detail:
            n, s, N = 4 * blocks, self.steps(p, blocks), phases.value
            out["U"], out["dt"] = U[:N], dt[:N]
            out["flux"] = [flux[k * s:(k + 1) * s] for k in range(N)]
            out["start"] = [start[k * n:(k + 1) * n] for k in range(N)]
        return out

    @staticmethod
    def steps(p, blocks):
        return 5 * blocks + (1 if blocks == 2 or p["k_tafel"] > 0 else 0)

    def search(self, p, lo, hi, target, pop, iters, seed, x0=(), K=2, kind=0, account=0, blocks=1, goal=0, stairs=24):
        d = len(lo)
        require(1 <= d <= 24 and d == len(hi) and all(len(v) == d for v in x0), "search buffer size")
        require(8 <= pop <= 65536 and 0 <= iters < 2**31 and 1 <= K <= 128, "search size")
        best, f = (D * d)(), D()
        seeds = vec(flat(x0)) if x0 else None
        require(blocks in (1, 2) and kind in range(4) and 2 <= stairs <= 128, "invalid search")
        bad = self.lib.dc_nitrogen_search(self.cfg(p), blocks, kind, K, stairs, account, goal, D(target), d, vec(lo),
                                          vec(hi), pop, iters, ctypes.c_uint64(seed), len(x0), seeds, best,
                                          ctypes.byref(f))
        require(bad == 0, "search rejected its inputs")
        return best[:], f.value

    def static(self, p, target, goal=0):
        """Grid of 301 x 361 points over (G, U), then a seeded refinement."""
        best, f = (D * 2)(), D()
        bad = self.lib.dc_nitrogen_grid(self.cfg(p), goal, D(target), D(-1.5), D(1.5), 301, D(-1.5), D(0.3), 361, best,
                                  ctypes.byref(f))
        require(not bad, "static grid rejected")
        x, _ = self.search(p, [-1.5, -1.5], [1.5, 0.3], target, 60, 200, 1, [best[:]], K=1, goal=goal)
        return x, self.evaluate(p, x, K=1)

    # ---- bare cycle ------------------------------------------------------
    def cycle(self, cp, knob, K, x):
        require(len(cp) == 3 and knob in range(4) and 1 <= K <= 8, "cycle inputs")
        require(len(x) == (2 if knob == 0 else (4 if knob == 3 else 2*K+2)), "cycle buffer size")
        out = (D * 3)()
        require(self.lib.dc_cycle(vec(cp), D(1e6), knob, K, vec(x), out, None) == 0, "cycle evaluation failed")
        return out[:]

    def cycle_search(self, cp, J0, knob, K, lo, hi, pop, iters, seed, x0=()):
        d = len(lo)
        require(1 <= d <= 24 and d == len(hi) and all(len(v) == d for v in x0), "search buffer size")
        require(8 <= pop <= 65536 and 0 <= iters < 2**31 and 1 <= K <= 128, "search size")
        best, f = (D * d)(), D()
        seeds = vec(flat(x0)) if x0 else None
        require(len(cp) == 3 and knob in range(4), "cycle search inputs")
        bad = self.lib.dc_cycle_search(vec(cp), D(1e6), D(J0), knob, K, d, vec(lo), vec(hi), pop, iters,
                                 ctypes.c_uint64(seed), len(x0), seeds, best, ctypes.byref(f))
        require(not bad and f.value < 1e4, "cycle search has no feasible point")
        return best[:], f.value

    def linear(self, n, frm, to, kf, kb, dt):
        s, K = len(frm), len(dt)
        require(2 <= n <= 8 and 1 <= s <= 14 and len(to) == s and 1 <= K <= 128, "linear dimensions")
        require(len(kf) == len(kb) == K and all(len(v) == s for v in (*kf, *kb)), "linear buffer size")
        require(all(0 <= i < n for i in (*frm, *to)), "state index")
        flux, start, mean = (D * (K * s))(), (D * (K * n))(), (D * (K * n))()
        bad = self.lib.dc_linear_cycle(n, s, K, (ctypes.c_int * s)(*frm), (ctypes.c_int * s)(*to), vec(flat(kf)),
                                       vec(flat(kb)), vec(dt), flux, start, mean)
        require(bad == 0, "linear cycle rejected its inputs")
        return [flux[k * s:(k + 1) * s] for k in range(K)], [start[k * n:(k + 1) * n] for k in range(K)]


def phi_inverse(x, beta):
    """Affinity A >= 0 with exp(beta A) - exp(-(1 - beta) A) = x."""
    if x <= 0:
        return 0.0
    if beta == 0.5:
        return 2 * math.asinh(x / 2)
    if beta == 0:
        return -math.log1p(-x) if x < 1 else math.inf
    lo, hi = 0.0, math.log1p(x) / beta
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if math.exp(beta * mid) - math.exp((beta - 1) * mid) < x:
            lo = mid
        else:
            hi = mid
    return hi


# ---------------------------------------------------------------- nitrogen
PULSE_BOX = ([-1.5, -1.6, -1.6, -10, -10, -10], [1.5, 0.5, 0.5, 0, 0, 6])


def best_pulse(kernel, p, target, account, seeds=(1, 2), pop=100, iters=350, x0=()):
    runs = [kernel.search(p, *PULSE_BOX, target, pop, iters, s, x0 if s % 2 else (), account=account) for s in seeds]
    x = min(runs, key=lambda r: r[1])[0]
    if x[1] > x[2]:  # canonical order: cathodic level first
        x = [x[0], x[2], x[1], x[4], x[3], x[5]]
    return x


def frontier_row(kernel, target, account):
    p = BASE
    xs, s = kernel.static(p, target)
    x = best_pulse(kernel, p, target, account)
    r = kernel.evaluate(p, x, account=account)
    same_x, same = kernel.static(p, r["TOF"], goal=1)
    useful = p["n_e"] * (p["anode"] - p["E0"]) * r["TOF"]
    breakeven = p["C_dl"] * (useful / same["eta"] - (r["power"] - r["cap"])) / r["cap"]
    period, w = math.exp(x[5]), [math.exp(v) for v in x[3:5]]
    current = r["peak_phase_current"] * p["sites"] * QE  # A/cm2
    return {"eta_target": target, "account": ACCOUNTS[account], "x": x, "score": r, "static_x": xs, "static": s,
            "gain": r["TOF"] / s["TOF"], "frequency_Hz": 1 / period, "cathodic_duty": w[0] / sum(w),
            "turnovers_per_cycle": r["TOF"] * period, "static_eta_at_same_TOF": same["eta"], "same_rate_static_x": same_x,
            "C_dl_breakeven": breakeven, "phase_ohmic_drop_mV": 1e3 * current * p["Rs"],
            "N2_supply_fraction": r["TOF"] * p["sites"] / N2_LIMIT}


# Dissolved N2 at 1 bar and 25 C, 50 micrometre diffusion film, molecules / cm2 / s
N2_LIMIT = 2.0e-5 * 6.5e-7 / 5.0e-3 * 6.02214076e23


def frequency_response(kernel, row):
    p, x = BASE, row["x"]
    account = ACCOUNTS.index(row["account"])
    rows = []
    for e in range(-6, 17):
        f = 10 ** (e / 2)
        r = kernel.evaluate(p, x[:5] + [-math.log(f)], account=account)
        rows.append({"f": f, "TOF": r["TOF"], "FE": r["FE"], "eta": r["eta"]})
    w = [math.exp(v) for v in x[3:5]]
    parts = [kernel.evaluate(p, [x[0], U], K=1)["TOF"] * v / sum(w) for U, v in zip(x[1:3], w)]
    fast = fast_limit(kernel, p, x)
    return {"curve": rows, "slow_limit": sum(parts), "fast_limit": fast, "peak": max(r["TOF"] for r in rows)}


def rates(p, G, U):
    G2, GH = p["alpha"] * G + p["delta"], p["alpha_H"] * G + p["delta_H"]
    g = [G, G2 - G, -p["n_e"] * p["E0"] - G2, GH, -GH]
    a = [(e + z * U) / p["RT"] for e, z in zip(g, p["z"])]
    kf = [k * math.exp(-b * v) for k, b, v in zip(p["k"], p["beta"], a)]
    kb = [k * math.exp((1 - b) * v) for k, b, v in zip(p["k"], p["beta"], a)]
    return g, a, kf, kb


def fast_limit(kernel, p, x):
    """Infinitely fast switching: a static network with time-averaged rates."""
    w = [math.exp(v) for v in x[3:5]]
    sets = [rates(p, x[0], U)[2:] for U in x[1:3]]
    kf, kb = ([sum(v * s[i][j] for v, s in zip(w, sets)) / sum(w) for j in range(5)] for i in (0, 1))
    flux, _ = kernel.linear(4, [0, 1, 2, 0, 3], [1, 2, 0, 3, 0], [kf], [kb], [1.0])
    return flux[0][2]


def certificate(kernel, row):
    """Every number needed to audit the headline limit cycle by hand."""
    p, x = BASE, row["x"]
    r = kernel.evaluate(p, x, account=1, detail=True)
    phases = []
    for U, dt, f, y in zip(r["U"], r["dt"], r["flux"], r["start"]):
        _, a, kf, kb = rates(p, x[0], U)
        phases.append({"U": U, "dt": dt, "delta_G_RT": a, "kf": kf, "kb": kb, "start": y, "flux": f})
    return {"params": p, "account": "one_way", "G": x[0], "step_energy": rates(p, x[0], 0.0)[0], "phases": phases,
            "claims": {k: r[k] for k in SCORE}, "static_TOF": row["static"]["TOF"], "gain": row["gain"]}


WAVES = {
    # label: (kind, K, lower bounds, upper bounds, population, iterations, seeds)
    "two_level": (0, 2, *PULSE_BOX, 100, 350, (1, 2)),
    "three_level": (0, 3, [-1.5] + [-1.6] * 3 + [-10] * 4, [1.5] + [0.5] * 3 + [0] * 3 + [6], 120, 500, (1, 2)),
    "square_50_50": (1, 2, [-1.5, -1.2, -0.9, -9], [1.5, 0.4, 0.9, 6], 100, 300, (1,)),
    "sine": (2, 2, [-1.5, -1.2, -0.9, -9], [1.5, 0.4, 0.9, 6], 48, 110, (1,)),
    "sawtooth": (3, 2, [-1.5, -1.2, -0.9, -9], [1.5, 0.4, 0.9, 6], 48, 110, (1,)),
}


def wave_row(kernel, label, account):
    kind, K, lo, hi, pop, iters, seeds = WAVES[label]
    runs = [kernel.search(BASE, lo, hi, HEADLINE, pop, iters, s, K=K, kind=kind, account=account) for s in seeds]
    x = min(runs, key=lambda r: r[1])[0]
    return {"wave": label, "kind": kind, "K": K, "stairs": 24, "account": ACCOUNTS[account], "x": x,
            "score": kernel.evaluate(BASE, x, K=K, kind=kind, account=account)}


def with_k(i, v):
    k = list(BASE["k"])
    k[i] = v
    return {"k": k}


VARIANTS = {
    "base": {}, "C_dl 60": {"C_dl": 60.0}, "C_dl 100": {"C_dl": 100.0},
    "Heyrovsky 1": with_k(4, 1.0), "Heyrovsky 100": with_k(4, 1e2), "Heyrovsky 1000": with_k(4, 1e3),
    "Volmer 100": with_k(3, 1e2), "Volmer 10000": with_k(3, 1e4),
    "N2 adsorption 10": with_k(0, 1e1), "N2 adsorption 100000": with_k(0, 1e5),
    "first N step 10": with_k(1, 1e1), "later N steps 10": with_k(2, 1e1),
    "slope 1.0": {"alpha": 1.0}, "offset 0.9 eV": {"delta": 0.9}, "offset 0.3 eV": {"delta": 0.3},
    "H binds 0.3 eV weaker": {"delta_H": 0.4}, "H binds 0.3 eV stronger": {"delta_H": -0.2},
    "Tafel step 10000": {"k_tafel": 1e4}, "lateral repulsion": {"w_HH": 0.2, "w_HN": 0.1},
}
NL_SEEDS = [[-0.439, 0.036, -0.19, -1.0, -2.7, -0.86], [-0.48, 0.05, -0.28, -1.0, -2.3, -2.0],
            [-0.4, 0.05, -0.2, -1.0, -2.5, -1.5]]


def variant_row(kernel, name):
    p = {**BASE, **VARIANTS[name]}
    if p["k_tafel"] or p["w_HH"] or p["w_HN"]:
        xs = kernel.search(p, [-1.5, -1.5], [1.5, 0.3], HEADLINE, 30, 50, 1, [[-0.42, -0.043], [-0.36, -0.09]], K=1)[0]
        s = kernel.evaluate(p, xs, K=1)
        x = kernel.search(p, *PULSE_BOX, HEADLINE, 32, 75, 1, NL_SEEDS, account=1)[0]
    else:
        xs, s = kernel.static(p, HEADLINE)
        x = best_pulse(kernel, p, HEADLINE, 1, iters=300, x0=[[xs[0], xs[1], xs[1], 0, 0, -3]])
    r = kernel.evaluate(p, x, account=1, detail=True)
    detail = {"U": r.pop("U"), "dt": r.pop("dt"), "start": r.pop("start")}
    r.pop("flux")
    return {"name": name, "changes": VARIANTS[name], "x": x, "score": r, "static_x": xs, "static": s,
            "gain": r["TOF"] / s["TOF"], "orbit": detail}


def pair_row(kernel, mode, shift):
    """Two site types. shift moves the scaling line of the second type."""
    p = {**BASE, "shift": shift}
    lines = [kernel.static({**BASE, "delta": BASE["delta"] + d}, HEADLINE) for d in (0.0, shift)]
    if mode == "static":
        x0 = [[-0.4217, -0.4217, 0.5, -0.0431]]
        x = kernel.search(p, [-1.5, -1.5, 0.01, -1.5], [1.5, 1.5, 0.99, 0.3], HEADLINE, 32, 80, 1, x0, K=1, blocks=2)[0]
        r = kernel.evaluate(p, x, K=1, blocks=2, detail=True)
        best_single = max(s["TOF"] for _, s in lines)
    else:
        single = best_pulse(kernel, BASE, HEADLINE, 1)
        x0 = [[single[0], single[0], 0.5, *single[1:]], [single[0], single[0] + 0.06, 0.8, *single[1:]]]
        x = kernel.search(p, [-1.5, -1.5, 0.01, -1.6, -1.6, -10, -10, -10], [1.5, 1.5, 0.99, 0.5, 0.5, 0, 0, 6],
                          HEADLINE, 24, 50, 1, x0, blocks=2, account=1)[0]
        r = kernel.evaluate(p, x, blocks=2, account=1, detail=True)
        best_single = kernel.evaluate(BASE, single, account=1)["TOF"]
    orbit = {k: r.pop(k) for k in ("U", "dt", "start")}
    r.pop("flux")
    energy = rates(p, x[0], 0.0)[0] + rates({**p, "delta": p["delta"] + shift}, x[1], 0.0)[0]
    energy.append(p["alpha"] * (x[1] - x[0]) + shift)  # *N2H hops from A to B
    return {"mode": mode, "shift_eV": shift, "x": x, "score": r, "best_single_site_TOF": best_single,
            "ratio": r["TOF"] / best_single, "orbit": orbit, "step_energy": energy}


# ---------------------------------------------------------------- bare cycle
# (slope, offset / RT, turnover rate / k, seed design for a pair of sites)
CYCLES = [(0.5, -15.0, 10.0, None), (1.4, 15.0, 10.0, [-5.4730836, 3.1077877, 0.9765094, -17.9819915]), (2.0, 15.0, 10.0, None),
          (0.5, -15.0, 0.01, None), (1.0, 15.0, 1.0, None), (-0.5, -15.0, 1.0, None), (2.0, 15.0, 1.0, None),
          (0.5, 15.0, 1.0, None)]
# pairs on different lines: (slope, offset / RT, rate, shift of line B / RT, seed design)
SPLIT_LINES = [(1.4, 15.0, 10.0, -25.0, [6.1090358, 11.8698324, 0.4056893, -13.7997562]), (2.0, 15.0, 1.0, -25.0, [2.6757697, 6.1615585, 0.3706938, -5.6799229]),
               (1.0, 15.0, 1.0, -25.0, [4.6129167, 11.9324846, 0.396124, -7.8855164]), (0.5, -15.0, 10.0, 10.0, None)]


def static_line(kernel, cp, J0):
    return min((kernel.cycle_search(cp, J0, 0, 1, [-80, -100], [80, 40], 60, 250, s) for s in (1, 2)),
               key=lambda r: r[1])


def cycle_floor(J, M=3):
    """Least dissipation per turnover of any M-step cycle with equal k, beta = 1/2."""
    return 2 * M * math.asinh(M * J / 2)


def cycle_row(kernel, case):
    alpha, delta, J0, hint = case
    cp, shift_T = [alpha, delta, 0.0], -math.log(J0)
    xs, line = static_line(kernel, cp, J0)
    floor = cycle_floor(J0)
    out = {"alpha": alpha, "delta_RT": delta, "rate": J0, "static": line, "static_x": xs, "floor": floor}
    boxes = {"binding": (1, [-80, -80, -100, -10, -10, -8 + shift_T], [80, 80, 60, 0, 0, 12 + shift_T],
                         [xs[0], xs[0], xs[1], 0, 0, shift_T]),
             "potential": (2, [-80, -100, -100, -10, -10, -8 + shift_T], [80, 60, 60, 0, 0, 12 + shift_T],
                           [xs[0], xs[1], xs[1], 0, 0, shift_T])}
    for name, (knob, lo, hi, x0) in boxes.items():
        runs = [kernel.cycle_search(cp, J0, knob, 2, lo, hi, 100, 400, s, [x0] if s % 2 else ()) for s in (1, 2, 4)]
        x, value = min(runs, key=lambda r: r[1])
        if value > line:
            x, value = x0, line
        out[name] = {"x": x, "dissipation": value, "recovered": (line - value) / (line - floor)}
    seeds = [[xs[0], xs[0], 0.5, xs[1] - 1e-4]] + ([hint] if hint else [])
    x, value = kernel.cycle_search(cp, J0, 3, 1, [-80, -80, 0.02, -100], [80, 80, 0.98, 40], 24, 30, 1, seeds)
    out["pair"] = {"x": x, "dissipation": value, "recovered": max(0.0, line - value) / (line - floor)}
    return out


def split_row(kernel, case):
    alpha, delta, J0, shift, hint = case
    a, b = (static_line(kernel, [alpha, delta + d, 0.0], J0)[1] for d in (0.0, shift))
    seeds = [hint] if hint else []
    x, value = kernel.cycle_search([alpha, delta, shift], J0, 3, 1, [-80, -80, 0.02, -100], [80, 80, 0.98, 40], 24, 40, 1,
                                   seeds)
    floor = cycle_floor(J0)
    best = min(a, b)
    return {"alpha": alpha, "delta_RT": delta, "rate": J0, "shift_RT": shift, "line_A": a, "line_B": b, "pair": value,
            "x": x, "floor": floor, "recovered": max(0.0, best - value) / (best - floor)}


# ---------------------------------------------------------------- theorems
def pumping_modes(K, p, alpha, beta):
    """Second-order response of the three-step cycle about equilibrium.

    K: equilibrium one-way fluxes, p: occupancies. Returns the relaxation
    rates, modal weights A_1, A_2 and the infinite-frequency limit, so that
    J2(w) = J_inf + sum A_m lam_m^2 / (lam_m^2 + w^2)."""
    L = [[K[0] + K[2], -K[0], -K[2]], [-K[0], K[0] + K[1], -K[1]], [-K[2], -K[1], K[1] + K[2]]]
    M = [[L[i][j] / p[i] for j in range(3)] for i in range(3)]
    g, s = [0.0, 1.0, alpha], [1.0, alpha - 1, -alpha]
    q = [beta[0] * s[0] + (1 - beta[2]) * s[2], beta[1] * s[1] + (1 - beta[0]) * s[0],
         beta[2] * s[2] + (1 - beta[1]) * s[1]]
    tr = sum(M[i][i] for i in range(3))
    minors = sum(M[i][i] * M[j][j] - M[i][j] * M[j][i] for i, j in ((0, 1), (0, 2), (1, 2)))
    root = math.sqrt(max(tr * tr - 4 * minors, 0.0))
    lam2 = 0.5 * (tr + root)
    lam1 = minors / lam2
    Mg = [sum(M[i][j] * g[j] for j in range(3)) for i in range(3)]
    MMg = [sum(M[i][j] * Mg[j] for j in range(3)) for i in range(3)]
    a1, a2 = sum(x * y for x, y in zip(q, Mg)), sum(x * y for x, y in zip(q, MMg))
    R = sum(1 / v for v in K)
    A1 = (a2 - lam2 * a1) / (lam1 * (lam1 - lam2)) / R
    A2 = (a2 - lam1 * a1) / (lam2 * (lam2 - lam1)) / R
    return (lam1, lam2), (A1, A2), sum(v * v * (b - 0.5) for v, b in zip(s, beta)) / R


def resonance_test(cases=4000, seed=3):
    """Theorem: an interior maximum above both limits iff
    sum A lam^2 > 0 and sum A / lam^2 < 0."""
    rng = random.Random(seed)
    resonant = mismatch = 0
    worst_rule = peak_error = 0.0
    for t in range(cases):
        lk, G = [rng.gauss(0, 1.5) for _ in range(3)], [0.0, rng.gauss(0, 1.5), rng.gauss(0, 1.5)]
        alpha = rng.uniform(-1.5, 2.5)
        beta = [rng.uniform(0.2, 0.8) for _ in range(3)] if t % 2 else [0.5] * 3
        Z = sum(math.exp(-v) for v in G)
        p = [math.exp(-v) / Z for v in G]
        K = [math.exp(lk[j] - beta[j] * (G[(j + 1) % 3] - G[j])) * p[j] for j in range(3)]
        (l1, l2), (A1, A2), Jinf = pumping_modes(K, p, alpha, beta)
        scale = max(abs(A1), abs(A2))
        worst_rule = max(worst_rule, abs(A1 + A2 + Jinf) / scale)
        predicted = A1 * l1 ** 2 + A2 * l2 ** 2 > 0 and A1 / l1 ** 2 + A2 / l2 ** 2 < 0
        lo, hi = math.log(l1) - 11.5, math.log(l2) + 11.5
        top = max(sum(a * l * l / (l * l + w * w) for a, l in ((A1, l1), (A2, l2)))
                  for w in (math.exp(lo + (hi - lo) * i / 700) for i in range(701)))
        found = top > max(0.0, A1 + A2) + 1e-9 * scale
        if t % 2 == 0:  # beta = 1/2: peak A2 (l2 - l1) / (l2 + l1) at w = sqrt(l1 l2)
            closed = A2 * (l2 - l1) / (l2 + l1)
            at = sum(a * l * l / (l * l + l1 * l2) for a, l in ((A1, l1), (A2, l2)))
            peak_error = max(peak_error, abs(at - closed) / scale, (top - max(closed, 0.0)) / scale)
        resonant += predicted
        mismatch += found != predicted
    return {"cases": cases, "resonant": resonant, "mismatches": mismatch, "zero_frequency_rule_error": worst_rule,
            "symmetric_peak_error": peak_error}


def resonance_window():
    """Exact example: p = 1/3 each, K = (1, 2, 4), beta = 1/2. Both conditions
    are quadratics in the slope alpha, returned as exact coefficients."""
    F = Fraction
    K, half = [F(1), F(2), F(4)], F(1, 2)
    L = [[K[0] + K[2], -K[0], -K[2]], [-K[0], K[0] + K[1], -K[1]], [-K[2], -K[1], K[1] + K[2]]]
    M = [[3 * v for v in row] for row in L]

    def times(A, v):
        return [sum(a * b for a, b in zip(row, v)) for row in A]

    # group inverse of M applied to a vector: solve M y = v - mean(v), mean(y) = 0
    def pseudo(v):
        m = sum(v) / 3
        b = [x - m for x in v]
        det = M[0][0] * M[1][1] - M[0][1] * M[1][0]
        y = [(b[0] * M[1][1] - M[0][1] * b[1]) / det, (M[0][0] * b[1] - M[1][0] * b[0]) / det, F(0)]
        s = sum(y) / 3
        return [x - s for x in y]

    def value(alpha, op):
        s = [F(1), alpha - 1, -alpha]
        q = [half * (s[0] + s[2]), half * (s[1] + s[0]), half * (s[2] + s[1])]
        return sum(a * b for a, b in zip(q, op(op([F(0), F(1), alpha]))))

    def coefficients(op):
        y0, y1, ym = value(F(0), op), value(F(1), op), value(F(-1), op)
        return [(y1 + ym) / 2 - y0, (y1 - ym) / 2, y0]

    high, low = coefficients(lambda v: times(M, v)), coefficients(pseudo)

    def roots(c):
        d = math.sqrt(float(c[1] * c[1] - 4 * c[0] * c[2]))
        return sorted((-float(c[1]) + s * d) / (2 * float(c[0])) for s in (-1, 1))

    return {"K": [1, 2, 4], "sum_A_lam2_times_R": [str(v) for v in high], "sum_A_over_lam2_times_R": [str(v) for v in low],
            "slope_edges": roots(high)}


def floor_test(kernel, cases=3000, seed=11):
    """Random three-phase drives of cycles with 3 to 6 steps against the floor
    M phi^-1(M J / k). A ratio below 1 would refute the theorem."""
    rng = random.Random(seed)
    worst, used = math.inf, 0
    for _ in range(cases):
        M, beta = rng.randint(3, 6), rng.uniform(0.1, 0.9)
        amp = rng.choice([1.0, 4.0, 10.0])
        kf, kb, g = [], [], []
        for _ in range(3):
            G = [0.0] + [rng.gauss(0, amp) for _ in range(M - 1)] + [-rng.uniform(0, 40)]
            st = [b - a for a, b in zip(G, G[1:])]
            g.append(st)
            kf.append([math.exp(-beta * v) for v in st])
            kb.append([math.exp((1 - beta) * v) for v in st])
        T = 10 ** rng.uniform(-4, 3)
        cut = sorted([0.0, rng.random(), rng.random(), 1.0])
        dt = [T * max(b - a, 1e-6) for a, b in zip(cut, cut[1:])]
        flux, _ = kernel.linear(M, list(range(M)), [(i + 1) % M for i in range(M)], kf, kb, dt)
        J = sum(flat(flux)) / M
        if J <= 1e-9:
            continue
        used += 1
        per_turnover = -sum(a * b for a, b in zip(flat(flux), flat(g))) / J
        worst = min(worst, per_turnover / (M * phi_inverse(M * J, beta)))
    J = 0.7  # equality: flat landscape, equal drive on every step
    A = phi_inverse(3 * J, 0.5)
    flux, _ = kernel.linear(3, [0, 1, 2], [1, 2, 0], [[math.exp(A / 2)] * 3], [[math.exp(-A / 2)] * 3], [1.0])
    return {"cases": used, "smallest_ratio": worst, "equality_rate_error": abs(flux[0][0] / J - 1)}


def zero_drive_test(kernel, cases=2000, seed=7):
    """Reaction free energy zero. Static catalysts stand still; a two-phase
    binding pulse can push the cycle round but always burns work."""
    rng = random.Random(seed)
    least, static_leak, pumped = math.inf, 0.0, 0
    for _ in range(cases):
        alpha, delta = rng.uniform(-1.5, 2.5), rng.gauss(0, 2)
        kf, kb, g = [], [], []
        k = [math.exp(rng.gauss(0, 1.5)) for _ in range(3)]
        for _ in range(2):
            G = rng.gauss(0, 3)
            st = [G, (alpha - 1) * G + delta, -alpha * G - delta]
            g.append(st)
            kf.append([a * math.exp(-0.5 * v) for a, v in zip(k, st)])
            kb.append([a * math.exp(0.5 * v) for a, v in zip(k, st)])
        T, x = 10 ** rng.uniform(-2, 2), rng.uniform(0.05, 0.95)
        still, _ = kernel.linear(3, [0, 1, 2], [1, 2, 0], kf[:1], kb[:1], [1.0])
        static_leak = max(static_leak, abs(sum(still[0]) / 3) / max(kf[0] + kb[0]))
        flux, _ = kernel.linear(3, [0, 1, 2], [1, 2, 0], kf, kb, [x * T, (1 - x) * T])
        J = sum(flat(flux)) / 3
        work = -sum(a * b for a, b in zip(flat(flux), flat(g)))
        least = min(least, work)
        pumped += abs(J) > 1e-6
    return {"cases": cases, "largest_static_rate": static_leak, "pumped_cases": pumped, "least_work_rate_RT": least}


def ideal_ceiling(p, eta):
    """Heuristic estimate from a relaxed dissipation budget. No certified upper bound."""
    budget = p["n_e"] * (p["anode"] - p["E0"]) * (1 / eta - 1) / p["RT"]

    def floor(J):
        def cost(a, b):
            th = [math.exp(a), math.exp(b), 1.0]
            s = sum(th)
            th = [v / s for v in th]
            total = 0.0
            for j in range(3):
                be = p["beta"][j]
                total += phi_inverse(J / (p["k"][j] * th[j] ** (1 - be) * th[(j + 1) % 3] ** be), be)
            return total
        c, w, best = (0.0, 0.0), 8.0, math.inf
        for _ in range(9):
            for i in range(-6, 7):
                for j in range(-6, 7):
                    v = cost(c[0] + w * i / 6, c[1] + w * j / 6)
                    if v < best:
                        best, nxt = v, (c[0] + w * i / 6, c[1] + w * j / 6)
            if not math.isfinite(best):
                return best
            c, w = nxt, w * 0.35
        return best
    lo, hi = 1e-6, p["k"][0]
    for _ in range(24):
        mid = math.sqrt(lo * hi)
        lo, hi = (mid, hi) if floor(mid) <= budget else (lo, mid)
    return {"eta": eta, "TOF": lo}


# ---------------------------------------------------------------- driver
def solve(kernel, workers, headline_only=False):
    if headline_only:
        row = frontier_row(kernel, HEADLINE, 1)
        return clean({"headline": row, "certificate": certificate(kernel, row)})
    jobs = [("frontier", frontier_row, (e, a)) for e in TARGETS for a in (0, 1)]
    jobs += [("waves", wave_row, (w, a)) for w in WAVES for a in (0, 1)]
    jobs += [("variants", variant_row, (n,)) for n in VARIANTS]
    jobs += [("pairs", pair_row, a) for a in (("static", 0.0), ("static", -0.3), ("pulsed", 0.0))]
    jobs += [("cycles", cycle_row, (c,)) for c in CYCLES]
    jobs += [("split_lines", split_row, (c,)) for c in SPLIT_LINES]
    results = {"constants": {**BASE, "N2_limit_per_cm2_s": N2_LIMIT}}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = [(name, pool.submit(fn, kernel, *args)) for name, fn, args in jobs]
        for name, future in futures:
            results.setdefault(name, []).append(future.result())
    head = next(r for r in results["frontier"] if r["eta_target"] == HEADLINE and r["account"] == "one_way")
    results["headline"] = head
    results["certificate"] = certificate(kernel, head)
    results["frequency_response"] = frequency_response(kernel, head)
    results["resonance"] = {**resonance_test(), "example": resonance_window()}
    results["floor"] = floor_test(kernel)
    results["zero_drive"] = zero_drive_test(kernel)
    results["relaxation_estimate"] = ideal_ceiling(BASE, HEADLINE)
    return clean(results)


def self_check(r):
    """Statements the documents rely on. Any failure stops the build."""
    head = r["headline"]
    require(head["gain"] > 50, "headline gain vanished")
    require(r["resonance"]["mismatches"] == 0, "resonance theorem mismatch")
    require(r["resonance"]["symmetric_peak_error"] < 1e-9, "closed-form peak is wrong")
    require(r["floor"]["smallest_ratio"] >= 1 - 1e-9, "dissipation floor violated")
    require(r["zero_drive"]["least_work_rate_RT"] > 0, "zero-drive pumping without work")
    require(r["zero_drive"]["largest_static_rate"] < 1e-13, "static catalyst turned over at zero drive")
    require(all(c["floor"] <= c[k]["dissipation"] * (1 + 1e-9) for c in r["cycles"] for k in ("binding", "potential", "pair")),
            "a cycle design fell below the floor")
    response = r["frequency_response"]
    require(response["peak"] > 5 * max(response["slow_limit"], response["fast_limit"]), "no finite-frequency peak")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lib", required=True, help="compiled catalysis_kernel shared library")
    ap.add_argument("--out", required=True)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--headline-only", action="store_true")
    a = ap.parse_args()
    require(1 <= a.workers <= 4, "workers must be between 1 and 4")
    results = solve(Kernel(a.lib), a.workers, a.headline_only)
    if not a.headline_only:
        self_check(results)
    with open(a.out, "w", encoding="utf-8") as fh:
        json.dump(results, fh, indent=1, sort_keys=True)
        fh.write("\n")
    head = results["headline"]
    print("static %.4g /s, pulsed %.4g /s, gain %.4g at eta %.3f, f %.3g Hz" % (
        head["static"]["TOF"], head["score"]["TOF"], head["gain"], head["score"]["eta"], head["frequency_Hz"]))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except SolverError as exc:
        print("FAIL: %s" % exc, file=sys.stderr)
        sys.exit(1)
