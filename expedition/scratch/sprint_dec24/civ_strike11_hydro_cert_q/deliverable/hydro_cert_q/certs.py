"""Builds the four JSON certificates."""
import json
from fractions import Fraction as Q

from . import instances as I
from .engine import Propagator
from .metrics import breach_step, summarise
from .rational import qstr

FORMAT = "hydrocert-q/2"


def spec_json(s):
    out = {}
    for k, v in s.items():
        if isinstance(v, (bool, int, str)):
            out[k] = v
        elif k == "schedule":
            out[k] = [[qstr(t), qstr(y)] for t, y in v]
        elif isinstance(v, (list, tuple)):
            out[k] = [qstr(x) for x in v]
        else:
            out[k] = qstr(v)
    return out


def case(spec):
    solver = Propagator(spec)
    tube, cav = solver.run()
    record = {"spec": spec_json(spec), "tube": tube, "cavity": cav}
    if spec["cavity"]:
        record["collapse_fractions"] = [
            [n, i, qstr(lo), qstr(hi)] for n, i, lo, hi in solver.collapses]
    return tube, cav, summarise(spec, tube, cav), record


def cert1():
    c = I.C1
    h_valve = c["H0"] - I.steady_loss(c["L"], c["D"], c["f"], c["V0"])
    jouk = c["a"] * c["V0"] / I.G
    cases, claims = [], {
        "H_burst": qstr(c["burst"]), "H_linear": qstr(h_valve + jouk),
        "H_static_reference_bound": qstr(c["H0"] + jouk), "grids": []}
    for N in (20, 40):
        s = I.cert1_spec(N)
        tube, cav, m, js = case(s)
        n = breach_step(s, tube, cav, N, c["burst"])
        cases.append(js)
        peak = c["H0"] + m["rise_lo"]
        claims["grids"].append({
            "N": N, "H_peak_lo": qstr(peak), "H_peak_hi": qstr(c["H0"] + m["rise_hi"]),
            "peak_step": m["rise_at"][0], "breach_step": n,
            "breach_time": qstr(n * c["L"] / N / c["a"]),
            "excess_over_burst": qstr(peak - c["burst"]),
            "excess_over_linear": qstr(peak - h_valve - jouk)})
    return {"format": FORMAT, "theorem": "joukowsky_line_packing_blindness",
            "cases": cases, "claims": claims}


def cert2():
    c = I.C2
    jouk = c["a"] * c["V0"] / I.G
    cases, claims = [], {"rating": qstr(c["rating"]), "H_linear": qstr(c["HR"] + jouk),
                         "grids": []}
    for N in (16, 32):
        dry = I.cert2_spec(N, False)
        tube, cav, m0, js0 = case(dry)
        wet = I.cert2_spec(N, True)
        tube, cav, m, js1 = case(wet)
        cases += [js0, js1]
        at_pump = [r for r in cav if r[1] == 0]
        first = at_pump[0][0]
        k = first
        steps = {r[0] for r in at_pump}
        while k in steps:
            k += 1
        dt, b = c["L"] / N / c["a"], c["a"] / I.G
        claims["grids"].append({
            "N": N,
            "uncavitated_head_max": qstr(max(c["HR"] + m0["rise_hi"], c["HR"] + m0["tail"])),
            "uncavitated_pressure_max": qstr(
                max(m0["pmax_hi"], c["HR"] + m0["tail"] - min(dry["z"]))),
            "cavity_first_step": first, "cavity_collapse_step": k,
            "cavity_max_volume_per_area": qstr(
                Q(max(r[2] for r in at_pump), 1 << wet["bits"]) * dt / b),
            "cavity_max_volume_per_area_hi": qstr(
                Q(max(r[3] for r in at_pump), 1 << wet["bits"]) * dt / b),
            "breach_step": breach_step(wet, tube, cav, 0, c["rating"]),
            "peak_step": m["rise_at"][0],
            "H_spike_lo": qstr(c["HR"] + m["rise_lo"]),
            "H_spike_hi": qstr(c["HR"] + m["rise_hi"]),
            "excess_over_rating": qstr(c["HR"] + m["rise_lo"] - c["rating"])})
    return {"format": FORMAT, "theorem": "cavitation_column_separation_spike",
            "cases": cases, "claims": claims}


def cert3():
    M, Tc = I.MAIN, I.MAIN["Tc"]
    cuts = {k: I.breakpoints(k) for k in ("a", "f", "H0")}
    N, bits = 8, 12
    slope = lambda f: f * M["L"] / (2 * I.G * M["D"])
    loss = lambda f, h: slope(f) * M["K2"] * h / (1 + M["K2"] * slope(f))
    cells, rows = [], []
    for ia in range(len(cuts["a"]) - 1):
        for jf in range(len(cuts["f"]) - 1):
            for kh in range(len(cuts["H0"]) - 1):
                a, f, h = (tuple(cuts[k][i:i + 2]) for k, i in
                           (("a", ia), ("f", jf), ("H0", kh)))
                shut = I.closing_steps(N, a[1])
                lin = I.main_spec(N, bits, a, f, h, I.linear(Tc), shut + 1)
                two = I.main_spec(N, bits, a, f, h, I.two_stage(Tc, *I.KNEE), shut + 24)
                lt, _, lm, _ = case(lin)
                tt, _, tm, _ = case(two)
                cells.append({"cell": [ia, jf, kh], "linear": lt, "two_stage": tt,
                              "dt": [qstr(M["L"] / N / speed) for speed in reversed(a)],
                              "shut_by_step": shut})
                rise2 = max(tm["rise_hi"], tm["tail"])
                floor2 = min(tm["pmin_lo"], h[0] - tm["tail"] - max(two["z"]))
                valve_lower = Q(max(fl[N] + gl[N] for fl, _, gl, _ in lt), 2 << bits)
                rows.append((valve_lower, rise2, floor2, lm["pmin_lo"],
                             loss(f[0], h[0]), loss(f[1], h[1])))
    lin_inf = min(r[0] for r in rows)
    two_sup = max(r[1] for r in rows)
    claims = {
        "linear_rise_inf": qstr(lin_inf), "two_stage_rise_sup": qstr(two_sup),
        "reduction_static_global": qstr(1 - two_sup / lin_inf),
        "reduction_steady_cellwise": qstr(
            min(1 - (r[1] + r[5]) / (r[0] + r[5]) for r in rows)),
        "reduction_steady_global": qstr(
            1 - max(r[1] + r[5] for r in rows) / min(r[0] + r[4] for r in rows)),
        "two_stage_pressure_inf": qstr(min(r[2] for r in rows)),
        "cavitation_margin": qstr(min(r[2] for r in rows) - M["hvap"]),
        "linear_window_pressure_inf": qstr(min(r[3] for r in rows)),
        "refinement": []}
    refine = []
    for n2 in (16, 32):
        box = tuple((M[k],) * 2 for k in ("a", "f", "H0"))
        shut = I.closing_steps(n2, M["a"])
        entry = {"N": n2}
        for name, sch in (("linear", I.linear(Tc)), ("two_stage", I.two_stage(Tc, *I.KNEE))):
            s = I.main_spec(n2, 24, *box, sch, shut + 3 * n2 // 2)
            _, _, m, js = case(s)
            refine.append(js)
            entry[name + "_rise"] = [qstr(m["rise_lo"]), qstr(m["rise_hi"])]
        claims["refinement"].append(entry)
    return {"format": FORMAT, "theorem": "two_stage_closure_surge_reduction",
            "common": {"N": N, "bits": bits, "Tc": qstr(Tc),
                       "knee": [qstr(x) for x in I.KNEE],
                       "cuts": {k: [qstr(x) for x in v] for k, v in cuts.items()}},
            "cells": cells, "cases": refine, "claims": claims}


def failure(tk, mode):
    """Certified state of the main for knee time tk: 'safe', 'fail' or None."""
    s = I.cert4_spec(tk)
    tube, cav, m, js = case(s)
    H0, allow = I.MAIN["H0"], I.C4[mode + "_allow"]
    if H0 + m["rise_hi"] < allow and m["pmin_lo"] > I.MAIN["hvap"]:
        state = "safe"
    elif mode == "rupture" and H0 + m["rise_lo"] > allow and m["pmin_lo"] > I.MAIN["hvap"]:
        state = "fail"
    elif mode == "cavitation" and H0 + m["rise_hi"] < allow and m["pmin_hi"] < I.MAIN["hvap"]:
        state = "fail"
    else:
        state = None
    return state, m, js


def cert4():
    q = I.C4["quantum"]
    cases, claims = [], {"quantum": qstr(q), "cliffs": []}
    for mode, lo, hi in (("rupture", 50, 60), ("cavitation", 60, 64)):
        lo, hi = Q(lo) / q, Q(hi) / q
        while hi - lo > 1:
            mid = Q((lo + hi) // 2)
            state = failure(mid * q, mode)[0]
            if state is None:
                raise ValueError("bisection undecided")
            lo, hi = (mid, hi) if state == "safe" else (lo, mid)
        pts = []
        for tk, want in ((lo * q - I.C4["coarse"], "safe"), (lo * q, "safe"),
                         (hi * q, "fail"), (hi * q + I.C4["coarse"], None)):
            state, m, js = failure(tk, mode)
            if want and state != want:
                raise ValueError("cliff endpoint not certified")
            cases.append(js)
            pts.append({"t_knee": qstr(tk),
                        "H_max": [qstr(I.MAIN["H0"] + m["rise_lo"]),
                                  qstr(I.MAIN["H0"] + m["rise_hi"])],
                        "P_min": [qstr(m["pmin_lo"]), qstr(m["pmin_hi"])]})
        claims["cliffs"].append({"mode": mode, "H_allow": qstr(I.C4[mode + "_allow"]),
                                 "points": pts})
    return {"format": FORMAT, "theorem": "critical_closure_cliff",
            "cases": cases, "claims": claims}


BUILDERS = {
    "cert1_joukowsky_line_packing_blindness.json": cert1,
    "cert2_cavitation_column_separation_spike.json": cert2,
    "cert3_two_stage_closure_surge_reduction.json": cert3,
    "cert4_critical_closure_cliff.json": cert4,
}


def dumps(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n"
