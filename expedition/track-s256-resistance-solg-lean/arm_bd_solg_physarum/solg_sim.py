"""Arm B (EXP-Q123 / Track S256): clean-room SOLG / digital-memcomputing 3-SAT ODE
with a CMOS-mismatch + thermal-noise sweep and matched discrete baselines.

Pure Python standard library only. Run:  python3 -I -B solg_sim.py [--out FILE]

Dynamics (Traversa-Di Ventra / Bearden-Di Ventra style, clean-room):
  voltages v_i in [-1,1]; per-clause short/long memory x_s in [0,1], x_l in [1, 1e4*M]
  a_k = 1 - q_k v_k (q_k = +-1 literal sign)      C_m = 0.5 * min_k a_k
  G_{n,m} = 0.5 q_n min_{j!=n} a_j                R_{n,m} = 0.5 (q_n - v_n) if n is argmin else 0
  dv_n/dt = sum_m g_nm [ x_l x_s G_nm + (1 + zeta x_l)(1 - x_s) R_nm ]
  dx_s/dt = beta_m (x_s + eps)(C_m - gamma)      dx_l/dt = alpha_m (C_m - delta_mem)
Integrator: fixed-step RK4 with projection (clipping) onto the state box after each stage.
CMOS mismatch: g_nm = 1 + delta*u (u~U(-1,1), per gate), alpha_m/beta_m scaled likewise per clause.
Thermal noise: v += sigma_th * sqrt(dt) * N(0,1) after each RK4 step (Euler-Maruyama kick).
A run is declared SAT only when the exact discrete verifier accepts sign(v); false-SAT is
therefore impossible by construction and is additionally measured on UNSAT instances.
"""
import json
import math
import os
import random
import sys
import time

ALPHA_RATIO = 4.26
NS = (10, 20, 30)
N_PLANTED = 20
N_UNSAT = 10
DELTAS = (0.0, 0.05, 0.10, 0.20)
SIGMAS = (0.0, 0.01, 0.05)
DT = 0.05
MAX_STEPS = 5000
PARAMS = dict(alpha=5.0, beta=20.0, gamma=0.25, delta_mem=0.05, eps=1e-3, zeta=0.1)
EXT_CELLS = ((0.4, 0.0), (0.6, 0.0), (0.8, 0.0), (1.0, 0.0), (0.0, 0.1), (0.0, 0.2), (0.0, 0.5),
             (0.0, 1.0), (0.0, 2.0), (1.0, 0.5))  # EXPLORATORY, outside the locked prereg grid
CLIFF_FRACTION = 0.5  # preregistered here: cliff = first grid cell with solve rate < 0.5 x baseline


# ----------------------------------------------------------------------------- instances
def n_clauses(n):
    return int(round(ALPHA_RATIO * n))


def _clause(rng, n):
    vs = rng.sample(range(1, n + 1), 3)
    return tuple(v if rng.random() < 0.5 else -v for v in vs)


def planted_instance(n, seed):
    rng = random.Random(seed)
    plant = [rng.random() < 0.5 for _ in range(n)]
    m = n_clauses(n)
    cls = []
    while len(cls) < m:
        c = _clause(rng, n)
        if any((l > 0) == plant[abs(l) - 1] for l in c):
            cls.append(c)
    return cls, plant


def unsat_instance(n, seed):
    """Planted contradiction: all 8 sign patterns over 3 variables + random filler."""
    rng = random.Random(seed)
    core = rng.sample(range(1, n + 1), 3)
    cls = []
    for mask in range(8):
        cls.append(tuple(v if (mask >> k) & 1 else -v for k, v in enumerate(core)))
    m = n_clauses(n)
    while len(cls) < m:
        cls.append(_clause(rng, n))
    rng.shuffle(cls)
    return cls


def verify(cls, assign):
    """Exact clause verifier: assign is a list of bools indexed by var-1."""
    for c in cls:
        ok = False
        for l in c:
            if (l > 0) == assign[abs(l) - 1]:
                ok = True
                break
        if not ok:
            return False
    return True


def n_unsat(cls, assign):
    k = 0
    for c in cls:
        if not any((l > 0) == assign[abs(l) - 1] for l in c):
            k += 1
    return k


# ----------------------------------------------------------------------------- B2 DPLL
def dpll(cls, n):
    """Exact DPLL with unit propagation. Returns (sat, assignment|None, branches, unit_props)."""
    stats = {"branches": 0, "units": 0}

    def simplify(clauses, lit):
        out = []
        for c in clauses:
            if lit in c:
                continue
            if -lit in c:
                c = tuple(x for x in c if x != -lit)
                if not c:
                    return None
            out.append(c)
        return out

    def rec(clauses, asg):
        while True:
            unit = None
            for c in clauses:
                if len(c) == 1:
                    unit = c[0]
                    break
            if unit is None:
                break
            stats["units"] += 1
            asg = dict(asg)
            asg[abs(unit)] = unit > 0
            clauses = simplify(clauses, unit)
            if clauses is None:
                return None
        if not clauses:
            return asg
        # branching variable: most frequent literal in the shortest clauses (deterministic)
        mn = min(len(c) for c in clauses)
        cnt = {}
        for c in clauses:
            if len(c) == mn:
                for l in c:
                    cnt[abs(l)] = cnt.get(abs(l), 0) + 1
        var = max(sorted(cnt), key=lambda x: cnt[x])
        for lit in (var, -var):
            stats["branches"] += 1
            nc = simplify(clauses, lit)
            if nc is None:
                continue
            a2 = dict(asg)
            a2[var] = lit > 0
            r = rec(nc, a2)
            if r is not None:
                return r
        return None

    res = rec([tuple(c) for c in cls], {})
    if res is None:
        return False, None, stats["branches"], stats["units"]
    assign = [res.get(i + 1, False) for i in range(n)]
    return True, assign, stats["branches"], stats["units"]


# ----------------------------------------------------------------------------- discrete baselines
class _Counter:
    """Incremental true-literal counters; every clause status update is charged one clause-eval."""

    def __init__(self, cls, n, assign):
        self.cls = cls
        self.n = n
        self.assign = list(assign)
        self.occ = [[] for _ in range(n + 1)]
        for ci, c in enumerate(cls):
            for l in c:
                self.occ[abs(l)].append(ci)
        self.ntrue = [sum(1 for l in c if (l > 0) == self.assign[abs(l) - 1]) for c in cls]
        self.unsat = set(i for i, t in enumerate(self.ntrue) if t == 0)
        self.evals = len(cls)

    def flip(self, var):
        a = self.assign[var - 1]
        self.assign[var - 1] = not a
        for ci in self.occ[var]:
            c = self.cls[ci]
            for l in c:
                if abs(l) == var:
                    # literal was true iff (l>0)==a  -> now flips
                    self.ntrue[ci] += -1 if (l > 0) == a else 1
            if self.ntrue[ci] == 0:
                self.unsat.add(ci)
            else:
                self.unsat.discard(ci)
        self.evals += len(self.occ[var])

    def breaks(self, var):
        a = self.assign[var - 1]
        b = 0
        for ci in self.occ[var]:
            if self.ntrue[ci] == 1:
                for l in self.cls[ci]:
                    if abs(l) == var and (l > 0) == a:
                        b += 1
        self.evals += len(self.occ[var])
        return b


def random_walk(cls, n, seed, eval_budget):
    """B0: uniform random single-variable flips from a random start."""
    rng = random.Random(seed)
    st = _Counter(cls, n, [rng.random() < 0.5 for _ in range(n)])
    flips = 0
    while st.unsat and st.evals < eval_budget:
        st.flip(rng.randint(1, n))
        flips += 1
    solved = (not st.unsat) and verify(cls, st.assign)
    return solved, flips, st.evals


def walksat(cls, n, seed, eval_budget, p_noise=0.5):
    """B1: standard WalkSAT (Selman-Kautz-Cohen), random-noise p=0.5."""
    rng = random.Random(seed)
    st = _Counter(cls, n, [rng.random() < 0.5 for _ in range(n)])
    flips = 0
    while st.unsat and st.evals < eval_budget:
        ci = rng.choice(sorted(st.unsat))
        c = cls[ci]
        if rng.random() < p_noise:
            var = abs(rng.choice(c))
        else:
            best = None
            for l in c:
                b = st.breaks(abs(l))
                if best is None or b < best[0]:
                    best = (b, abs(l))
            var = best[1]
        st.flip(var)
        flips += 1
    solved = (not st.unsat) and verify(cls, st.assign)
    return solved, flips, st.evals


# ----------------------------------------------------------------------------- SOLG ODE
def build_mismatch(m, delta, seed):
    rng = random.Random(seed)
    g = [[1.0 + delta * (2 * rng.random() - 1) for _ in range(3)] for _ in range(m)]
    ra = [1.0 + delta * (2 * rng.random() - 1) for _ in range(m)]
    rb = [1.0 + delta * (2 * rng.random() - 1) for _ in range(m)]
    return g, ra, rb


def make_rhs(cls, n, g, ra, rb, sign=1.0, params=PARAMS):
    m = len(cls)
    lits = [tuple((abs(l) - 1, 1.0 if l > 0 else -1.0) for l in c) for c in cls]
    alpha, beta, gamma = params["alpha"], params["beta"], params["gamma"]
    dmem, eps, zeta = params["delta_mem"], params["eps"], params["zeta"]

    def rhs(y):
        v = y[:n]
        xs = y[n:n + m]
        xl = y[n + m:]
        dv = [0.0] * n
        dxs = [0.0] * m
        dxl = [0.0] * m
        for mi in range(m):
            (i0, q0), (i1, q1), (i2, q2) = lits[mi]
            v0 = v[i0]
            v1 = v[i1]
            v2 = v[i2]
            a0 = 1.0 - q0 * v0
            a1 = 1.0 - q1 * v1
            a2 = 1.0 - q2 * v2
            s = xs[mi]
            l_ = xl[mi]
            gc = l_ * s
            rc = (1.0 + zeta * l_) * (1.0 - s)
            gm = g[mi]
            if a0 <= a1 and a0 <= a2:
                mn = a0
                dv[i0] += gm[0] * (gc * 0.5 * q0 * (a1 if a1 < a2 else a2) + rc * 0.5 * (q0 - v0))
                dv[i1] += gm[1] * gc * 0.5 * q1 * (a0 if a0 < a2 else a2)
                dv[i2] += gm[2] * gc * 0.5 * q2 * (a0 if a0 < a1 else a1)
            elif a1 <= a2:
                mn = a1
                dv[i0] += gm[0] * gc * 0.5 * q0 * (a1 if a1 < a2 else a2)
                dv[i1] += gm[1] * (gc * 0.5 * q1 * (a0 if a0 < a2 else a2) + rc * 0.5 * (q1 - v1))
                dv[i2] += gm[2] * gc * 0.5 * q2 * (a0 if a0 < a1 else a1)
            else:
                mn = a2
                dv[i0] += gm[0] * gc * 0.5 * q0 * (a1 if a1 < a2 else a2)
                dv[i1] += gm[1] * gc * 0.5 * q1 * (a0 if a0 < a2 else a2)
                dv[i2] += gm[2] * (gc * 0.5 * q2 * (a0 if a0 < a1 else a1) + rc * 0.5 * (q2 - v2))
            c_m = 0.5 * mn
            dxs[mi] = rb[mi] * beta * (s + eps) * (c_m - gamma)
            dxl[mi] = ra[mi] * alpha * (c_m - dmem)
        if sign != 1.0:
            dv = [sign * d for d in dv]
        return dv + dxs + dxl

    return rhs


def solg_run(cls, n, seed, delta, sigma, max_steps=MAX_STEPS, dt=DT, sign=1.0):
    """One SOLG trajectory. Returns dict(solved, steps, rhs_evals, wall_s, final_unsat)."""
    m = len(cls)
    rng0 = random.Random(seed)
    v0 = [2 * rng0.random() - 1 for _ in range(n)]
    g, ra, rb = build_mismatch(m, delta, seed * 7919 + int(delta * 1000) + 1)
    rhs = make_rhs(cls, n, g, ra, rb, sign=sign)
    noise_rng = random.Random(seed * 104729 + int(sigma * 10000) + 3)
    xl_max = 1e4 * m
    lo = [-1.0] * n + [0.0] * m + [1.0] * m
    hi = [1.0] * n + [1.0] * m + [xl_max] * m
    y = v0 + [0.5] * m + [1.0] * m
    sq = math.sqrt(dt)
    t0 = time.perf_counter()

    def clip(z):
        return [lo[i] if z[i] < lo[i] else (hi[i] if z[i] > hi[i] else z[i]) for i in range(len(z))]

    def assign_of(yy):
        return [yy[i] > 0.0 for i in range(n)]

    solved = verify(cls, assign_of(y))
    steps = 0
    while not solved and steps < max_steps:
        k1 = rhs(y)
        y2 = clip([a + 0.5 * dt * b for a, b in zip(y, k1)])
        k2 = rhs(y2)
        y3 = clip([a + 0.5 * dt * b for a, b in zip(y, k2)])
        k3 = rhs(y3)
        y4 = clip([a + dt * b for a, b in zip(y, k3)])
        k4 = rhs(y4)
        y = clip([a + dt / 6.0 * (b + 2 * c + 2 * d + e) for a, b, c, d, e in zip(y, k1, k2, k3, k4)])
        if sigma > 0.0:
            for i in range(n):
                y[i] += sigma * sq * noise_rng.gauss(0.0, 1.0)
            y = clip(y)
        steps += 1
        solved = verify(cls, assign_of(y))
    return {"solved": bool(solved), "steps": steps, "rhs_evals": 4 * steps,
            "wall_s": time.perf_counter() - t0, "final_unsat": n_unsat(cls, assign_of(y))}


# ----------------------------------------------------------------------------- study driver
def inst_seed(kind, n, idx):
    return {"planted": 1000, "unsat": 5000}[kind] + 100 * n + idx


def _job(args):
    kind, n, idx, delta, sigma, max_steps, sign = args
    seed = inst_seed(kind, n, idx)
    if kind == "planted":
        cls, _ = planted_instance(n, seed)
    else:
        cls = unsat_instance(n, seed)
    r = solg_run(cls, n, seed, delta, sigma, max_steps=max_steps, sign=sign)
    r.update(kind=kind, n=n, idx=idx, delta=delta, sigma=sigma, sign=sign)
    # false-SAT audit: a claimed solve must pass the exact verifier (re-checked via DPLL oracle on UNSAT)
    r["false_sat"] = bool(kind == "unsat" and r["solved"])
    return r


def _baseline_job(args):
    kind, n, idx, max_steps = args
    seed = inst_seed(kind, n, idx)
    cls = planted_instance(n, seed)[0] if kind == "planted" else unsat_instance(n, seed)
    m = len(cls)
    budget = max_steps * 5 * m  # clause-evaluation budget matching 5 sweeps of M clauses per RK4 step
    out = {"kind": kind, "n": n, "idx": idx, "m": m, "eval_budget": budget}
    t0 = time.perf_counter()
    sat, asg, br, un = dpll(cls, n)
    out["dpll"] = {"sat": sat, "branches": br, "unit_props": un, "wall_s": time.perf_counter() - t0,
                   "verified": bool(sat and verify(cls, asg))}
    t0 = time.perf_counter()
    s, fl, ev = random_walk(cls, n, seed + 17, budget)
    out["b0"] = {"solved": s, "flips": fl, "clause_evals": ev, "wall_s": time.perf_counter() - t0}
    t0 = time.perf_counter()
    s, fl, ev = walksat(cls, n, seed + 31, budget)
    out["b1"] = {"solved": s, "flips": fl, "clause_evals": ev, "wall_s": time.perf_counter() - t0}
    return out


def _median(xs):
    xs = sorted(xs)
    if not xs:
        return None
    k = len(xs)
    return xs[k // 2] if k % 2 else 0.5 * (xs[k // 2 - 1] + xs[k // 2])


def calibration_status(path):
    """Read S255 STAGE1_VERDICT.json P5 (SOLG ns/gate-step) if present; never invent a value."""
    if not os.path.isfile(path):
        return {"status": "PENDING_Q124_CALIBRATION", "ns_per_gate_step": None}
    try:
        with open(path, "r", encoding="utf-8") as fh:
            data = json.load(fh)
    except (OSError, ValueError):
        return {"status": "PENDING_Q124_CALIBRATION", "ns_per_gate_step": None, "note": "unreadable"}

    def walk(o, trail):
        if isinstance(o, dict):
            for k, val in o.items():
                yield from walk(val, trail + [str(k).lower()])
        elif isinstance(o, (int, float)) and not isinstance(o, bool):
            yield trail, float(o)

    for trail, val in walk(data, []):
        if any("p5" in t for t in trail) and any("ns" in t and "gate" in t for t in trail):
            return {"status": "CALIBRATED", "ns_per_gate_step": val, "key": ".".join(trail)}
    return {"status": "PENDING_Q124_CALIBRATION", "ns_per_gate_step": None, "note": "P5 ns/gate-step key absent"}


def run_study(workers=1, ns=NS, n_planted=N_PLANTED, n_unsat=N_UNSAT, deltas=DELTAS, sigmas=SIGMAS,
              max_steps=MAX_STEPS, calib_path=None, ext_cells=EXT_CELLS):
    t_all = time.perf_counter()
    jobs = []
    for n in ns:
        for i in range(n_planted):
            for d in deltas:
                for s in sigmas:
                    jobs.append(("planted", n, i, d, s, max_steps, 1.0))
    unsat_ns = [ns[i % len(ns)] for i in range(n_unsat)]
    unsat_ids = {}
    unsat_list = []
    for n in unsat_ns:
        unsat_ids[n] = unsat_ids.get(n, 0)
        unsat_list.append((n, unsat_ids[n]))
        unsat_ids[n] += 1
    for (n, i) in unsat_list:
        for d in deltas:
            for s in sigmas:
                jobs.append(("unsat", n, i, d, s, max_steps, 1.0))
    for n in ns:
        for i in range(n_planted):
            for (d, s) in ext_cells:
                jobs.append(("planted", n, i, d, s, max_steps, 1.0))
    # R5(b): sign-flipped (anti-dissipative) dynamics at ideal silicon, every planted instance
    for n in ns:
        for i in range(n_planted):
            jobs.append(("planted", n, i, 0.0, 0.0, max_steps, -1.0))
    bjobs = [("planted", n, i, max_steps) for n in ns for i in range(n_planted)]
    bjobs += [("unsat", n, i, max_steps) for (n, i) in unsat_list]
    if workers > 1:
        import multiprocessing as mp
        ctx = mp.get_context("fork")
        with ctx.Pool(workers) as pool:
            res = pool.map(_job, jobs, chunksize=4)
            bres = pool.map(_baseline_job, bjobs, chunksize=2)
    else:
        res = [_job(j) for j in jobs]
        bres = [_baseline_job(j) for j in bjobs]
    return aggregate(res, bres, ns, n_planted, deltas, sigmas, max_steps, time.perf_counter() - t_all, calib_path, ext_cells)


def aggregate(res, bres, ns, n_planted, deltas, sigmas, max_steps, wall_total, calib_path, ext_cells=()):
    out = {"schema": "s256.armB.results.v1",
           "config": {"ns": list(ns), "alpha_ratio": ALPHA_RATIO, "n_planted_per_n": n_planted,
                      "deltas": list(deltas), "sigmas": list(sigmas), "dt": DT, "max_steps": max_steps,
                      "params": PARAMS, "cliff_fraction": CLIFF_FRACTION}}
    grid = {}
    planted = [r for r in res if r["kind"] == "planted" and r["sign"] == 1.0
               and r["delta"] in deltas and r["sigma"] in sigmas]
    ext_rows = [r for r in res if r["kind"] == "planted" and r["sign"] == 1.0 and (r["delta"], r["sigma"]) in ext_cells]
    for d in deltas:
        for s in sigmas:
            cell = {"per_n": {}}
            allr = [r for r in planted if r["delta"] == d and r["sigma"] == s]
            for n in ns:
                rr = [r for r in allr if r["n"] == n]
                sol = [r for r in rr if r["solved"]]
                cell["per_n"][str(n)] = {
                    "solved": len(sol), "total": len(rr), "solve_rate": len(sol) / len(rr) if rr else None,
                    "median_steps_solved": _median([r["steps"] for r in sol]),
                    "median_wall_s_solved": _median([r["wall_s"] for r in sol])}
            sol = [r for r in allr if r["solved"]]
            cell["all"] = {"solved": len(sol), "total": len(allr),
                           "solve_rate": len(sol) / len(allr) if allr else None,
                           "median_steps_solved": _median([r["steps"] for r in sol]),
                           "median_wall_s_solved": _median([r["wall_s"] for r in sol])}
            grid["d%.2f_s%.2f" % (d, s)] = cell
    out["mismatch_grid"] = grid
    base = grid["d0.00_s0.00"]["all"]["solve_rate"]
    cliff = None
    for d in deltas:
        for s in sigmas:
            sr = grid["d%.2f_s%.2f" % (d, s)]["all"]["solve_rate"]
            if base and sr < CLIFF_FRACTION * base and cliff is None:
                cliff = {"delta": d, "sigma_th": s, "solve_rate": sr}
    # rate curves along delta at sigma=0 and along sigma at delta=0 (the two 1-D degradation curves)
    out["baseline_solve_rate"] = base
    out["cliff_first_cell_below_half_baseline"] = cliff if cliff else "NO_CLIFF_IN_GRID"
    out["delta_curve_sigma0"] = [{"delta": d, "solve_rate": grid["d%.2f_s0.00" % d]["all"]["solve_rate"]} for d in deltas]
    out["sigma_curve_delta0"] = [{"sigma_th": s, "solve_rate": grid["d0.00_s%.2f" % s]["all"]["solve_rate"]} for s in sigmas]
    ext = {}
    for (d, sg) in ext_cells:
        rr = [r for r in ext_rows if r["delta"] == d and r["sigma"] == sg]
        sol = [r for r in rr if r["solved"]]
        ext["d%.2f_s%.2f" % (d, sg)] = {
            "delta": d, "sigma_th": sg, "solved": len(sol), "total": len(rr),
            "solve_rate": len(sol) / len(rr) if rr else None,
            "per_n": {str(n): sum(1 for r in sol if r["n"] == n) / max(1, sum(1 for r in rr if r["n"] == n)) for n in ns},
            "median_steps_solved": _median([r["steps"] for r in sol])}
    ext_cliff = None
    for key, c in ext.items():
        if base and c["solve_rate"] is not None and c["solve_rate"] < CLIFF_FRACTION * base:
            if ext_cliff is None or c["delta"] + c["sigma_th"] < ext_cliff["delta"] + ext_cliff["sigma_th"]:
                ext_cliff = {"delta": c["delta"], "sigma_th": c["sigma_th"], "solve_rate": c["solve_rate"]}
    out["extended_exploratory"] = {"label": "EXPLORATORY_OUTSIDE_LOCKED_GRID", "cells": ext,
                                   "smallest_cell_below_half_baseline": ext_cliff if ext_cliff else "NO_CLIFF_IN_EXTENDED_GRID"}
    # R5(a) UNSAT
    un = [r for r in res if r["kind"] == "unsat"]
    out["r5_unsat"] = {"runs": len(un), "false_sat": sum(1 for r in un if r["false_sat"]),
                       "false_sat_rate": (sum(1 for r in un if r["false_sat"]) / len(un)) if un else None,
                       "instances": len(set((r["n"], r["idx"]) for r in un)),
                       "per_cell_false_sat": {k: sum(1 for r in un if "d%.2f_s%.2f" % (r["delta"], r["sigma"]) == k and r["false_sat"])
                                              for k in grid}}
    # R5(b) sign flipped
    sf = [r for r in res if r["sign"] == -1.0]
    sfs = [r for r in sf if r["solved"]]
    ref = [r for r in planted if r["delta"] == 0.0 and r["sigma"] == 0.0]
    refs = [r for r in ref if r["solved"]]
    out["r5_sign_flipped"] = {"runs": len(sf), "solved": len(sfs), "solve_rate": len(sfs) / len(sf) if sf else None,
                              "solved_at_step0": sum(1 for r in sfs if r["steps"] == 0),
                              "reference_solve_rate_same_instances": len(refs) / len(ref) if ref else None,
                              "per_n": {str(n): {"solved": sum(1 for r in sfs if r["n"] == n),
                                                 "total": sum(1 for r in sf if r["n"] == n)} for n in ns}}
    # baselines
    bl = {}
    for name in ("b0", "b1"):
        bl[name] = {}
        for n in ns:
            rr = [b for b in bres if b["kind"] == "planted" and b["n"] == n]
            sol = [b[name] for b in rr if b[name]["solved"]]
            bl[name][str(n)] = {"solved": len(sol), "total": len(rr), "solve_rate": len(sol) / len(rr),
                                "median_flips_solved": _median([x["flips"] for x in sol]),
                                "median_clause_evals_solved": _median([x["clause_evals"] for x in sol]),
                                "median_wall_s_solved": _median([x["wall_s"] for x in sol])}
        un_b = [b[name] for b in bres if b["kind"] == "unsat"]
        bl[name]["unsat_false_sat"] = sum(1 for x in un_b if x["solved"])
        bl[name]["unsat_runs"] = len(un_b)
    bl["b2_dpll"] = {}
    for n in ns:
        rr = [b for b in bres if b["kind"] == "planted" and b["n"] == n]
        bl["b2_dpll"][str(n)] = {"sat_found": sum(1 for b in rr if b["dpll"]["sat"]), "total": len(rr),
                                 "all_verified": all(b["dpll"]["verified"] for b in rr),
                                 "median_branches": _median([b["dpll"]["branches"] for b in rr]),
                                 "median_unit_props": _median([b["dpll"]["unit_props"] for b in rr]),
                                 "median_wall_s": _median([b["dpll"]["wall_s"] for b in rr])}
    ub = [b for b in bres if b["kind"] == "unsat"]
    bl["b2_dpll"]["unsat_confirmed_unsat"] = sum(1 for b in ub if not b["dpll"]["sat"])
    bl["b2_dpll"]["unsat_total"] = len(ub)
    bl["b2_dpll"]["unsat_median_branches"] = _median([b["dpll"]["branches"] for b in ub])
    out["baselines"] = bl
    # ODE cost accounting + silicon calibration (never invented)
    gate_steps = {}
    for n in ns:
        m = n_clauses(n)
        med = out["mismatch_grid"]["d0.00_s0.00"]["per_n"][str(n)]["median_steps_solved"]
        gate_steps[str(n)] = {"gates": 3 * m, "median_steps_ideal": med,
                              "gate_steps_median": None if med is None else 3 * m * med}
    calib = calibration_status(calib_path) if calib_path else {"status": "PENDING_Q124_CALIBRATION", "ns_per_gate_step": None}
    for n in ns:
        g = gate_steps[str(n)]["gate_steps_median"]
        gate_steps[str(n)]["est_silicon_wall_ns"] = (g * calib["ns_per_gate_step"]) if (calib["ns_per_gate_step"] and g) else None
    out["silicon_calibration"] = {"calibration": calib, "per_n": gate_steps,
                                  "note": "wall/energy on silicon = gate_steps x ns/gate-step from EXP-Q124 P5; "
                                          "no value is invented while status is PENDING_Q124_CALIBRATION"}
    out["python_wall_total_s"] = wall_total
    out["raw_runs"] = [{k: (round(x, 6) if isinstance(x, float) else x) for k, x in r.items()} for r in res]
    out["raw_baselines"] = bres
    return out


def main(argv):
    out = "ARM_B_RESULTS.json"
    workers = 1
    calib = None
    i = 1
    while i < len(argv):
        if argv[i] == "--out":
            out = argv[i + 1]
            i += 2
        elif argv[i] == "--workers":
            workers = int(argv[i + 1])
            i += 2
        elif argv[i] == "--calib":
            calib = argv[i + 1]
            i += 2
        else:
            raise SystemExit("unknown arg")
    res = run_study(workers=workers, calib_path=calib)
    with open(out, "w", encoding="utf-8") as fh:
        json.dump(res, fh, indent=1, sort_keys=True)
    print("wrote", os.path.basename(out), "wall_s=%.1f" % res["python_wall_total_s"])


if __name__ == "__main__":
    main(sys.argv)
