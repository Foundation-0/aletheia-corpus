#!/usr/bin/env python3
"""Adversarial mutants and controls for the ElectroCert-Q checker.

Every mutant must be rejected with its exact expected obligation code; a
crash or a rejection for an unrelated reason counts as a failure.  Mutants run
twice: hash pins on (everything must die on the pin) and hash pins off (the
checker must detect the specific schema or proof error).  Controls are genuine or true-but-different
certificates that the unpinned checker must accept.

Usage:  python3 -I -B mutation_tests.py [--workers N]
"""
import copy
import hashlib
import importlib.util
import json
import multiprocessing
import os
import re
import sys
import tempfile
from fractions import Fraction as Q

HERE = os.path.dirname(os.path.abspath(__file__))
C1, C2, C3, C4 = ("cert1_static_curve_ramp_blindness.json", "cert2_membrane_aging_thermal_cliff.json",
                  "cert3_certified_turndown_upgrade.json", "cert4_recombiner_failure_grace_window.json")


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


CHECK = load_module("checker_under_test", os.path.join(HERE, "verify_electro_certs.py"))


def read(name):
    with open(os.path.join(HERE, "certs", name), "rb") as fh:
        return fh.read()


RAW = {n: read(n) for n in (C1, C2, C3, C4)}
DOC = {n: CHECK.load(RAW[n]) for n in RAW}


def dump(doc):
    return (json.dumps(doc, indent=0, sort_keys=True) + "\n").encode("ascii")


def walk(doc, path):
    for k in path:
        doc = doc[k]
    return doc


def put(path, fn):
    """Edit one leaf: fn maps the old Fraction (or raw value) to the new one."""
    def edit(doc):
        spot = walk(doc, path[:-1])
        old = spot[path[-1]]
        new = fn(Q(old)) if isinstance(old, str) and re.match(r"-?[0-9]", old) else fn(old)
        new = str(new) if isinstance(new, Q) else new
        if new == old:
            raise AssertionError("mutation changed nothing: %r" % (path,))
        spot[path[-1]] = new
    return edit


def drop(path):
    def edit(doc):
        spot = walk(doc, path[:-1])
        del spot[path[-1]]
    return edit


def many(*edits):
    def edit(doc):
        for e in edits:
            e(doc)
    return edit


def add(x):
    return lambda v: v + Q(x)


def times(x):
    return lambda v: v * Q(x)


def const(x):
    return lambda v: x


M = []          # (label, certificate, bytes, expected unpinned code)


def mutant(label, name, edit, code):
    doc = copy.deepcopy(DOC[name])
    edit(doc)
    M.append((label, name, dump(doc), code))


def text_mutant(label, name, fn, code):
    raw = fn(RAW[name].decode("ascii")).encode("ascii")
    if raw == RAW[name]:
        raise AssertionError("text mutation changed nothing: " + label)
    M.append((label, name, raw, code))


UP, DOWN = "ode-fraction-upper", "ode-fraction-lower"
BENT = {"p": "ode-pressure", "T": "ode-temperature", "y": UP}
TUBES = [(C1, ["proof", "tube"], 1), (C2, ["proof", "membrane_axis", "survive", "tube"], 1),
         (C2, ["proof", "membrane_axis", "breach", "tube"], 1),
         (C2, ["proof", "membrane_axis", "breach", "after_trip"], 1),
         (C2, ["proof", "coolant_axis", "survive", "tube"], 1),
         (C2, ["proof", "coolant_axis", "breach", "tube"], 1),
         (C2, ["proof", "coolant_axis", "breach", "after_trip"], 1)]
TUBES += [(C4, ["proof"] + p, 0) for p in (["no_action"], ["vent_in_time_trip", "tube"],
          ["vent_late_trip", "tube"], ["vent_in_time_lfl", "tube"], ["vent_late_lfl", "tube"])]


def bend(which, amount):
    """Change a cell's interior but keep both end values, so continuity still holds."""
    def edit(cell):
        c = [Q(v) for v in cell[which]]
        c[1] += amount
        c[2] -= amount
        cell[which] = [str(v) for v in c]
    return edit


def interior_only(cell):
    """Add s^2 (1-s)^2 / 100 to y. Both endpoint values and rates are unchanged."""
    y = [Q(x) for x in cell["y"]]
    for k, a in enumerate((1, -2, 1), 2):
        y[k] += Q(a, 100)
    cell["y"] = [str(x) for x in y]


def shift_all(which, factor):
    def edit(tube):
        for cell in tube["cells"]:
            cell[which] = [str(Q(v) * factor) for v in cell[which]]
    return edit


def at(path, fn):
    return lambda doc: fn(walk(doc, path))


def swap_tubes(axis):
    a, b = axis["survive"], axis["breach"]
    a["tube"], b["tube"] = b["tube"], a["tube"]


def tube_paths(node, path=()):
    if isinstance(node, dict):
        if "cells" in node:
            yield path
        else:
            for key, value in node.items():
                yield from tube_paths(value, path + (key,))


def build_mutants():
    M.clear()
    everything = (C1, C2, C3, C4)
    for n in everything:
        mutant("LFL weakened to 4.5%", n, put(["limits", "lfl"], const("9/200")), "limits")
        mutant("LFL weakened by 1e-9", n, put(["limits", "lfl"], add("1/1000000000")), "limits")
        mutant("trip weakened to 3%", n, put(["limits", "trip"], const("3/100")), "limits")
        mutant("two-electron oxygen", n, put(["constants", "faraday"], times("1/2")), "constants")
        mutant("gas constant off in 12th digit", n, put(["constants", "gas_constant"], times("1000000000001/1000000000000")), "constants")
        mutant("activation energy lowered", n, put(["constants", "perm_activation"], add(-1000)), "constants")
        mutant("prefactor lowered", n, put(["constants", "perm_prefactor"], times("9/10")), "constants")
        mutant("convection removed", n, put(["constants", "darcy_coefficient"], const("0")), "constants")
        mutant("claims removed", n, drop(["claims"]), "schema")
        mutant("extra field", n, lambda d: d.update(note="trust me"), "schema")
        mutant("wrong certificate name", n, put(["certificate"], const("other")), "schema")
        mutant("claims replaced by a list", n, put(["claims"], const([])), "schema")
        text_mutant("float literal", n, lambda t: t.replace('"lfl": "1/25"', '"lfl": 0.04'), "json-number")
        text_mutant("integer literal", n, lambda t: t.replace('"lfl": "1/25"', '"lfl": 1'), "json-number")
        text_mutant("NaN", n, lambda t: t.replace('"lfl": "1/25"', '"lfl": NaN'), "json-number")
        text_mutant("Infinity", n, lambda t: t.replace('"lfl": "1/25"', '"lfl": Infinity'), "json-number")
        text_mutant("decimal string", n, lambda t: t.replace('"lfl": "1/25"', '"lfl": "0.04"'), "rational-syntax")
        text_mutant("unreduced fraction", n, lambda t: t.replace('"lfl": "1/25"', '"lfl": "2/50"'), "rational-syntax")
        text_mutant("zero denominator", n, lambda t: t.replace('"lfl": "1/25"', '"lfl": "1/0"'), "rational-syntax")
        text_mutant("true as a number", n, lambda t: t.replace('"lfl": "1/25"', '"lfl": true'), "rational-syntax")
        text_mutant("duplicate key", n, lambda t: t.replace('"lfl": "1/25"', '"lfl": "1/20",\n"lfl": "1/25"'), "json-duplicate-key")
        text_mutant("truncated file", n, lambda t: t[:-40], "json-syntax")
    # certificates presented under another name
    for n, other in ((C1, C2), (C2, C1), (C3, C4), (C4, C3)):
        M.append(("certificate swapped", n, RAW[other], "schema"))

    # statement data: plants, scenarios, uncertainty, controller
    for k in ("delta", "mult", "eta", "pa", "hold"):
        mutant("cert 1 plant " + k, C1, put(["plant", k], times("11/10")), "plant")
    for k in ("Tc", "a1", "a2", "tau"):
        mutant("cert 1 thermal " + k, C1, put(["plant", "thermal", k], times("11/10")), "plant")
    for k in ("j_high", "j_low", "ramp_s", "hold_s", "set_a", "set_b", "tau_p"):
        mutant("cert 1 scenario " + k, C1, put(["scenario", k], times("11/10")), "scenario")
        mutant("cert 2 scenario " + k, C2, put(["scenario", k], times("9/10")), "scenario")
    for k, v in (("delta_min_ratio", "1"), ("delta_min_ratio", "9/10"), ("perm_high", "1"), ("perm_high", "11/10"),
                 ("T_half_width", "0"), ("T_half_width", "4"), ("eta_min", "1"), ("eta_min", "9/10"),
                 ("p_disturbance", "0"), ("T_nominal", "6663/20")):
        for n in (C3, C4):
            mutant("uncertainty shrunk %s=%s" % (k, v), n, put(["uncertainty", k], const(v)), "uncertainty")
    for k in ("p_low", "p_high", "slope", "tau_p", "ramp_max", "p_sensor_error", "y_design"):
        mutant("controller " + k, C3, put(["controller", k], times("9/10")), "controller")
    for k in ("j", "p_set", "p_vent", "tau_vent", "y_start"):
        mutant("cert 4 scenario " + k, C4, put(["scenario", k], times("11/10")), "scenario")

    # differential-inequality tubes
    expected = {(n, path) for n in everything for path in tube_paths(DOC[n])}
    if expected != {(n, tuple(p)) for n, p, _ in TUBES}:
        raise AssertionError("missing or unexpected test tube")
    for n, p, thermal in TUBES:
        lab = n[:5] + " " + "/".join(p[1:]) + ": "
        cells = walk(DOC[n], p)["cells"]
        big = p[-1] == "after_trip"
        amount = Q(1, 100) if big else Q(1, 10 ** 6)
        if n == C1:
            truncated = "peak-claim"
        elif n == C2:
            truncated = "lfl-after-trip" if big else ("survive-forever" if p[-2] == "survive" else "trip-window")
        elif p[-1] == "no_action":
            truncated = "grace-window"
        else:
            truncated = "vent-forever" if "in_time" in p[-2] else "vent-breach"
        for i in sorted({0, 1, len(cells) // 2, len(cells) - 1}):
            for w in ("p", "y") + (("T",) if thermal else ()):
                mutant(lab + "bent %s in cell %d" % (w, i), n, at(p + ["cells", i], bend(w, 40 * amount if w != "y" else amount)), BENT[w])
        i = len(cells) // 2
        mutant(lab + "interior y bump with matching endpoint rates", n, at(p + ["cells", i], interior_only), UP)
        mutant(lab + "coefficient off by 2^-80", n, put(p + ["cells", i, "y", 0], add(Q(1, 2 ** 80))), "tube-continuity")
        mutant(lab + "cell deleted", n, drop(p + ["cells", i]), "tube-continuity")
        mutant(lab + "cell duplicated", n, at(p, lambda t, i=i: t["cells"].insert(i, copy.deepcopy(t["cells"][i]))), "tube-continuity")
        cut = len(cells) - 70 if p[-2] == "survive" else 1       # survivors may stop early, but not before the peak
        mutant(lab + "%d last cells deleted" % cut, n, at(p, lambda t, cut=cut: t["cells"].__delitem__(slice(-cut, None))), truncated)
        mutant(lab + "negative step", n, put(p + ["cells", i, "h"], times(-1)), "tube-step")
        mutant(lab + "zero step", n, put(p + ["cells", i, "h"], const("0")), "tube-step")
        # The middle cell precedes the vent in both LFL tests. Pressure is constant there.
        stretched = "ode-pressure" if thermal or p[-2].endswith("_trip") else UP
        mutant(lab + "stretched step", n, put(p + ["cells", i, "h"], times("11/10")), stretched)
        mutant(lab + "zero width", n, put(p + ["eps_y"], const("0")), "tube-eps")
        mutant(lab + "negative width", n, put(p + ["eps_y"], times(-1)), "tube-eps")
        mutant(lab + "width shrunk 10^4", n, put(p + ["eps_y"], times("1/10000")),
               "tube-initial" if thermal and not big else UP)
        if p[-1] != "no_action":            # there p is constant and zero width is a valid proof
            mutant(lab + "pressure width shrunk 10^15", n, put(p + ["eps_p"], times(Q(1, 10 ** 15))), "tube-initial" if big else "ode-pressure")
        mutant(lab + "fraction scaled by 0.99", n, at(p, shift_all("y", Q(99, 100))), UP if big else "tube-initial")
        mutant(lab + "pressure scaled by 0.99", n, at(p, shift_all("p", Q(99, 100))), "tube-initial")
        mutant(lab + "width inflated to 1", n, put(p + ["eps_y"], const("1")), "tube-range")
        mutant(lab + "pressure width inflated to 50 bar", n, put(p + ["eps_p"], const("50")), "tube-range")
        mutant(lab + "empty tube", n, put(p + ["cells"], const([])), "schema")
        if thermal:
            c = p + ["cells", i]
            for k in ("Xa", "Xb"):
                mutant(lab + "upper Arrhenius bound %s cut by 1e-20" % k, n, put(c + [k], times(1 - Q(1, 10 ** 20))), "arrhenius-bound")
            mutant(lab + "lower Arrhenius bound raised by 1e-20", n, put(c + ["Xm"], times(1 + Q(1, 10 ** 20))), "arrhenius-bound")
            mutant(lab + "Arrhenius bounds halved", n, many(put(c + ["Xa"], times("1/2")), put(c + ["Xb"], times("1/2"))), "arrhenius-bound")
            mutant(lab + "chord starts too late", n, put(c + ["Ta"], add("1/2")), "arrhenius-range")
            mutant(lab + "chord starts at 1 K", n, put(c + ["Ta"], const("1")), "exp-domain")
            mutant(lab + "chord ends too early", n, put(c + ["Tb"], add("-1/2")), "arrhenius-range")
        else:
            mutant(lab + "hidden temperature width", n, put(p + ["eps_T"], const("1")), "tube-eps")

    # The center fits this narrower tube, but the equilibrium bracket does not.
    mutant("initial root interval clipped", C1, put(["proof", "tube", "eps_y"], const(Q(1, 2 ** 41))), "tube-initial")
    # claims of certificate 1
    k = ["claims"]
    mutant("static curve claimed lower than it is", C1, put(k + ["static_max"], const("39/5000")), "static-claim")
    mutant("static claim made useless", C1, put(k + ["static_max"], const("19/1000")), "static-claim")
    mutant("static safe range overstated", C1, put(k + ["static_safe_from_j"], const("1/100")), "static-claim")
    mutant("static safe range starts above the scenario", C1, put(k + ["static_safe_from_j"], const("1/10")), "static-claim")
    mutant("linear model claimed lower", C1, put(k + ["linear_max"], const("7/1000")), "linear-claim")
    mutant("linear claim made useless", C1, put(k + ["linear_max"], const("1/50")), "linear-claim")
    mutant("peak overstated", C1, put(k + ["peak_lower"], add("1/50000")), "peak-claim")
    mutant("peak ceiling understated", C1, put(k + ["peak_upper"], add("-1/10000")), "peak-claim")
    mutant("peak time moved", C1, put(k + ["peak_time"], const("201")), "peak-claim")
    mutant("breach claim dropped below the LFL", C1, put(k + ["peak_lower"], const("39/1000")), "peak-claim")
    for w in ("trip_window", "lfl_window"):
        code = w.replace("_", "-")
        mutant(w + " opened early", C1, many(put(k + [w, 0], const("60")), put(k + [w, 1], const("63"))), code)
        mutant(w + " opened late", C1, many(put(k + [w, 0], const("150")), put(k + [w, 1], const("150"))), code)
        mutant(w + " reversed", C1, at(k, lambda d, w=w: d[w].reverse()), code)
    mutant("y0 not an equilibrium", C1, put(["proof", "y0"], times("9/10")), "initial-equilibrium")
    mutant("y0 off by 1e-10", C1, put(["proof", "y0"], add("1/10000000000")), "initial-equilibrium")

    # certificate 2
    for ax in ("membrane_axis", "coolant_axis"):
        a = ["proof", ax]
        mutant(ax + " survive bound at 2%", C2, put(a + ["survive", "peak_bound"], const("1/50")), "survive-bound")
        mutant(ax + " survive bound under the peak", C2, put(a + ["survive", "peak_bound"], const("199/10000")), "survive-bound")
        mutant(ax + " both sides are the breach", C2, at(a, lambda d: d.update(survive=dict(d["survive"], delta=d["breach"]["delta"], coolant=d["breach"]["coolant"], tube=d["breach"]["tube"], y0=d["breach"]["y0"]))), "survive-bound")
        mutant(ax + " tubes swapped", C2, at(a, swap_tubes), "tube-initial")
        mutant(ax + " breach thickness forged thinner", C2, put(a + ["breach", "delta"], add("-1/10000000")), "initial-equilibrium")
        mutant(ax + " survivor thickness forged", C2, put(a + ["survive", "delta"], add("1/10000000")), "initial-equilibrium")
        mutant(ax + " aged beyond the box", C2, put(a + ["breach", "delta"], const("7/500")), "plant")
        mutant(ax + " absurd coolant", C2, put(a + ["survive", "coolant"], const("300")), "plant")
        mutant(ax + " coolant forged", C2, put(a + ["breach", "coolant"], add("1/1000")), "initial-equilibrium")
        mutant(ax + " LFL time earlier", C2, put(a + ["breach", "lfl_after_trip_s"], add(-5)), "lfl-after-trip")
        mutant(ax + " purge halved", C2, put(a + ["breach", "purge_that_would_hold"], times("1/2")), "purge-claim")
        mutant(ax + " trip window moved", C2, put(a + ["breach", "trip_window", 1], add("1/10")), "trip-window")
        mutant(ax + " trip before the ramp ends", C2, put(a + ["breach", "trip_window", 0], const("30")), "trip-window")
        mutant(ax + " y0 forged", C2, put(a + ["survive", "y0"], times("99/100")), "initial-equilibrium")
    mutant("cliff width hidden", C2, put(k + ["membrane_shift_cm"], const("1/20000000")), "cliff-width")
    mutant("cliff width inflated", C2, put(k + ["membrane_shift_cm"], const("1/1000")), "cliff-width")
    mutant("coolant width hidden", C2, put(k + ["coolant_shift_K"], const("1/2000")), "cliff-width")
    mutant("breach target lowered", C2, put(k + ["breach_min"], const("3/100")), "limits")
    mutant("survival target raised", C2, put(k + ["survive_max"], const("3/100")), "limits")
    mutant("cert 2 static curve understated", C2, put(k + ["static_max"], const("1/200")), "static-claim")
    mutant("cert 2 static claim useless", C2, put(k + ["static_max"], const("1/50")), "static-claim")

    # certificate 3
    mutant("j_min cut 10%", C3, put(k + ["j_min"], times("9/10")), "floor-law")
    mutant("j_min cut with consistent knee", C3, many(put(k + ["j_min"], const("9/50")), put(k + ["full_pressure_above_j"], const("83/100"))), "floor-law")
    mutant("j_min negative", C3, put(k + ["j_min"], times(-1)), "floor-law")
    mutant("j_min below the safe floor and slower decay", C3, many(put(k + ["j_min"], const("1/20")), put(k + ["decay_rate"], const("1/1000")), put(k + ["full_pressure_above_j"], const("7/10"))), "no-import")
    mutant("reduction inflated", C3, put(k + ["reduction"], add("1/1000")), "reduction")
    mutant("reduction under 40%", C3, put(k + ["reduction"], const("39/100")), "reduction")
    mutant("naive floor inflated", C3, at(k, lambda d: d.update(naive_floor=["7/10", "700001/1000000"])), "naive-floor")
    mutant("naive floor upper end cut", C3, put(k + ["naive_floor", 1], add("-1/500000")), "naive-floor")
    mutant("naive floor bracket loose", C3, put(k + ["naive_floor", 1], const("7/10")), "naive-floor")
    mutant("decay rate doubled", C3, put(k + ["decay_rate"], times(2)), "floor-law")
    mutant("decay rate negative", C3, put(k + ["decay_rate"], times(-1)), "decay-rate")
    mutant("floor slope cut 2%", C3, put(["controller", "floor_c1"], times("98/100")), "floor-law")
    mutant("floor slope negative", C3, put(["controller", "floor_c1"], times(-1)), "floor-law")
    mutant("floor offset cut", C3, put(["controller", "floor_c0"], add("-1/1000")), "floor-law")
    mutant("floor offset raised", C3, put(["controller", "floor_c0"], add("1/50")), "no-import")
    mutant("tracking bound without ramp", C3, put(["proof", "tracking_bound"], const("1/2")), "tracking-bound")
    mutant("no slack", C3, put(["proof", "entry_slack"], const("0")), "tracking-bound")
    mutant("slack too large", C3, put(["proof", "entry_slack"], const("2")), "no-import")
    mutant("pressure entry too fast", C3, put(k + ["pressure_entry_s"], times("9/10")), "pressure-entry")
    mutant("pressure entry negative", C3, put(k + ["pressure_entry_s"], times(-1)), "pressure-entry")
    mutant("y entry too fast", C3, put(k + ["y_entry_from_trip_s"], times("9/10")), "y-entry")
    mutant("y recovery too fast", C3, put(k + ["y_recovery_s"], times("9/10")), "y-entry")
    mutant("inner level under design", C3, put(k + ["y_inner"], const("19/1000")), "y-entry")
    mutant("recovery from above the LFL", C3, put(k + ["y_recovery_start"], const("1/20")), "y-entry")
    mutant("ride-through charge halved", C3, put(k + ["ride_through_charge"], times("1/2")), "ride-through")
    mutant("full pressure claimed deeper", C3, put(k + ["full_pressure_above_j"], times("1/2")), "full-pressure")
    for n in (C3, C4):
        mutant("corner Arrhenius bound cut by 1e-20", n, put(["proof", "X_high"], times(1 - Q(1, 10 ** 20))), "arrhenius-bound")
        mutant("corner lower bound raised by 1e-20", n, put(["proof", "X_low"], times(1 + Q(1, 10 ** 20))), "arrhenius-bound")
        mutant("corner evaluated at nominal temperature", n, put(["proof", "X_high"], times("96/100")), "arrhenius-bound")

    mutant("rated current exceeded", C3, put(["controller", "floor_c1"], const("1/10")), "floor-law")
    # certificate 4
    mutant("corner bound cannot establish healthy initial cap", C4, put(["proof", "X_high"], times("101/100")), "pre-failure")
    mutant("corner bound permits backflow before loss", C4, put(["proof", "X_high"], times(100)), "backflow")
    for w in ("grace_to_trip", "grace_to_lfl"):
        mutant(w + " overstated", C4, at(k + [w], lambda d: d.__setitem__(slice(None), [str(Q(v) + 1) for v in d])), "grace-window")
        mutant(w + " understated", C4, at(k + [w], lambda d: d.__setitem__(slice(None), [str(Q(v) - 1) for v in d])), "grace-window")
    for w in ("trip", "lfl"):
        c = k + ["critical_delay_" + w]
        mutant("critical delay %s overstated" % w, C4, at(c, lambda d: d.__setitem__(slice(None), [str(Q(v) + 1) for v in d])), "critical-delay")
        mutant("critical delay %s bracket wide" % w, C4, put(c + [1], add(1)), "critical-delay")
        g = ["proof", "vent_in_time_" + w]
        late = ["proof", "vent_late_" + w]
        mutant("late vent %s passed off as in time" % w, C4, at(["proof"], lambda d, w=w: d.update({"vent_in_time_" + w: dict(d["vent_late_" + w] and {"delay": d["vent_late_" + w]["delay"], "bound": d["vent_in_time_" + w]["bound"], "tube": d["vent_late_" + w]["tube"]})})), "critical-delay")
        mutant("vent bound %s at the limit" % w, C4, put(g + ["bound"], const("1/25" if w == "lfl" else "1/50")), "vent-bound")
        mutant("vent bound %s under the peak" % w, C4, put(g + ["bound"], times("99/100")), "vent-bound")
        mutant("later delay %s with the old tube" % w, C4, many(put(g + ["delay"], add("1/100")), put(c + [0], add("1/100")), put(c + [1], add("1/100")), put(late + ["delay"], add("1/100"))), "tube-step")
        mutant("breach time %s earlier" % w, C4, put(late + ["breach_time"], add(-1)), "vent-breach")
        mutant("earlier breach %s forged with the safe tube" % w, C4, at(["proof"], lambda d, w=w: d["vent_late_" + w].update(tube=d["vent_in_time_" + w]["tube"])), "tube-step")


# ---------------------------------------------------------------- sabotaged engines
WORST = 'C3["delta_nominal"] * BOX["delta_min_ratio"]'
R = True        # recompute the critical values with the sabotaged model, so the forgery is self-consistent
HOLDUP = [("return Q(GAS_R * 10,", "return Q(GAS_R * Q(99, 10),")]
DOUBLE = [("return Q(GAS_R * 10,", "return Q(GAS_R * 5,")]
LAG = [("Q(h, ph.tau * (n + 1))", "Q(h, ph.tau * Q(99, 100) * (n + 1))")]
DARCY = [("+ CONV_K * (p[n] - pl.pa * one)", "+ Q(9, 10) * CONV_K * (p[n] - pl.pa * one)")]
OXYGEN = [("n), 4 * FARADAY))", "n), Q(399, 100) * FARADAY))")]
# A single code applies to each listed certificate, or a tuple gives one per certificate.
SABOTAGE = [
    ("Euler steps instead of the Taylor barrier", [("DEG = 6 ", "DEG = 1 ")], (C1, C4), ("ode-pressure", DOWN), False),
    ("recombination eats no oxygen", [("+ pl.eta * y[n] * Q(1, 2))", ")"), ("+ pl.eta * y * Q(1, 2)) - y", ") - y")], (C1,), "initial-equilibrium", False),
    ("oxygen yield multiplied by 400/399", OXYGEN, (C1, C2, C4), UP, R),
    ("permeability frozen within each step", [("dlog.append(g *", "dlog.append(0 * g *")], (C1, C2), DOWN, R),
    ("activation energy lowered inside the integrator", [("g = Q(PERM_EA, GAS_R)", "g = Q(PERM_EA - 3000, GAS_R)")], (C1, C2), DOWN, R),
    ("Arrhenius sandwich reversed", [("return floor_to(Q(1, hi), g) - g, ceil_to(Q(1, lo), g) + g", "return ceil_to(Q(1, lo), g) + g, floor_to(Q(1, hi), g) - g")], (C1, C2, C3, C4), "arrhenius-bound", False),
    ("low-order Pade with reversed parity", [("u), 10)\n    hi", "u), 5)\n    hi"), ("u), 11)\n    for", "u), 4)\n    for")], (C1, C2, C3, C4), ("initial-equilibrium", "initial-equilibrium", "arrhenius-bound", "arrhenius-bound"), False),
    ("membrane aging dropped", [(WORST, 'C3["delta_nominal"]')], (C3,), "naive-floor", False),
    ("membrane aging 18% instead of 20%", [(WORST, 'C3["delta_nominal"] * Q(82, 100)')], (C3, C4), ("naive-floor", UP), R),
    ("permeability uncertainty dropped", [('mult=BOX["perm_high"]', "mult=Q(1)")], (C3,), "naive-floor", False),
    ("permeability uncertainty 14% instead of 15%", [('mult=BOX["perm_high"]', "mult=Q(114, 100)")], (C3, C4), ("naive-floor", UP), R),
    ("recombiner assumed 99% effective", [('eta=BOX["eta_min"]', 'eta=Q(99, 100)')], (C3,), "naive-floor", False),
    ("temperature uncertainty dropped", [('Th = BOX["T_nominal"] + BOX["T_half_width"]\n    Tl', 'Th = BOX["T_nominal"]\n    Tl')], (C3,), "arrhenius-bound", False),
    ("pressure disturbance dropped", [('D, K = BOX["p_disturbance"], K3', "D, K = Q(0), K3")], (C3,), "naive-floor", False),
    ("ramp lag dropped from tracking", [('E = D + K["tau_p"] * K["slope"] * K["ramp_max"]', "E = D")], (C3,), "tracking-bound", False),
    ("decay at the hottest instead of coldest stack", [("pl.kappa() * Tl * a", "pl.kappa() * Th * a")], (C3,), "floor-law", False),
    ("floor designed at the trip level", [('K["y_design"]) for p in', "TRIP) for p in")], (C3,), "floor-law", False),
    ("pressure lag 1% short", LAG, (C1, C2, C4), "ode-pressure", R),
    ("thermal inertia halved", [('Q(h, th["tau"] * (n + 1))', 'Q(2 * h, th["tau"] * (n + 1))')], (C1, C2), "ode-temperature", R),
    ("gas inventory rate factor 1% low", HOLDUP, (C1, C2, C4), UP, R),
    ("gas holdup doubled", DOUBLE, (C1, C2, C4), UP, R),
    ("Darcy term 10% low", DARCY, (C1, C2, C4), UP, R),
    ("LFL set to 5% in the engine", [("LFL = Q(1, 25)", "LFL = Q(1, 20)")], (C1, C3), "limits", False),
    ("survivor picked one nanometre too thin", [("CRIT_DELTA_NM = 163269", "CRIT_DELTA_NM = 163268")], (C2,), "survive-bound", False),
    ("survivor one millikelvin too hot", [("CRIT_COOLANT = (165000, 333700)", "CRIT_COOLANT = (165000, 333701)")], (C2,), "survive-bound", False),
    ("trip delay overstated by 10 ms", [('"trip": 2780', '"trip": 2790')], (C4,), "vent-bound", False),
    ("LFL delay overstated by 10 ms", [('"lfl": 85680', '"lfl": 85690')], (C4,), "vent-bound", False),
    ("recombiner still 1% effective after failure", [("pl.eta = Q(0)", "pl.eta = Q(1, 100)")], (C4,), UP, R),
    ("vent 5% faster than specified", [('S4["p_vent"] + D, Q(0), S4["tau_vent"])', 'S4["p_vent"] + D, Q(0), 19)')], (C4,), "ode-pressure", R),
    ("vent target without disturbance", [('S4["p_vent"] + D', 'S4["p_vent"]')], (C4,), "ode-pressure", R),
]
# different but correct proofs: these must be accepted with pins off
VARIANTS = [
    ("degree 7 barrier", [("DEG = 6 ", "DEG = 7 ")], (C1, C2, C4)),
    ("finer grid", [("steps(60, 450, Q(3))", "steps(60, 450, Q(2))")], (C1,)),
    ("coarser rounding", [("BITS = 90 ", "BITS = 70 ")], (C1, C4)),
    ("Pade orders exchanged, error still below the outward rounding", [("u), 10)\n    hi", "u), 11)\n    hi"), ("u), 11)\n    for", "u), 10)\n    for")], (C3, C4)),
    ("smaller guaranteed slack", [("theta = Q(1, 4)", "theta = Q(1, 5)")], (C3,)),
]
BUILDERS = {C1: "cert1", C2: "cert2", C3: "cert3", C4: "cert4"}


def rebuild(job):
    label, subs, name, research = job
    path = os.path.join(HERE, "electro_engine.py")
    with open(path, encoding="utf-8") as fh:
        src = fh.read()
    for old, new in subs:
        if src.count(old) != 1:
            raise AssertionError("expected exactly one sabotage target: " + label + ": " + old)
        src = src.replace(old, new)
    space = {"__name__": "sabotaged_engine"}
    exec(compile(src, "<%s>" % label, "exec"), space)
    if research and name in (C2, C4):
        space.update(space["search2" if name == C2 else "search4"]())
    return dump(space["enc"](space[BUILDERS[name]]()))


def controls():
    k = ["claims"]
    out = [("genuine", n, RAW[n]) for n in sorted(RAW)]
    out += [("whitespace changed", n, json.dumps(DOC[n]).encode("ascii")) for n in sorted(RAW)]
    weaker = [("static bound looser", C1, put(k + ["static_max"], const("9/1000"))),
              ("peak lower bound looser", C1, put(k + ["peak_lower"], add("-1/100000"))),
              ("Arrhenius bound looser by 1e-20", C1, put(["proof", "tube", "cells", 3, "Xa"], times(1 + Q(1, 10 ** 20)))),
              ("survivor tube stops one cell earlier", C2, at(["proof", "membrane_axis", "survive", "tube", "cells"], lambda d: d.pop())),
              ("constant pressure with zero width", C4, put(["proof", "no_action", "eps_p"], const("0"))),
              ("more purge", C2, put(["proof", "membrane_axis", "breach", "purge_that_would_hold"], times(2))),
              ("smaller reduction still above 40%", C3, put(k + ["reduction"], const("2/5"))),
              ("slower decay", C3, many(put(k + ["decay_rate"], const("1/100")), put(k + ["y_entry_from_trip_s"], const("300")), put(k + ["y_recovery_s"], const("600")))),
              ("longer pressure entry", C3, put(k + ["pressure_entry_s"], const("300"))),
              ("larger ride-through allowance", C3, put(k + ["ride_through_charge"], const("20"))),
              ("vent bound looser", C4, put(["proof", "vent_in_time_trip", "bound"], add("1/100000000")))]
    for label, n, edit in weaker:
        doc = copy.deepcopy(DOC[n])
        edit(doc)
        out.append((label, n, dump(doc)))
    return out


def judge(job):
    """Run one certificate through the checker; returns the outcome as a string."""
    name, raw, pinned = job
    try:
        CHECK.verify_file(name, raw, pinned)
    except CHECK.Reject as err:
        return err.code
    except Exception as err:                       # a crash is never a valid rejection
        return "CRASH " + type(err).__name__
    return "ACCEPT"


def cli_cases():
    """Directory-level attacks through the command-line entry point."""
    import contextlib
    import io
    res = []
    for label, change in (("genuine directory", None), ("missing file", C3), ("foreign extra file", "x.json")):
        with tempfile.TemporaryDirectory() as tmp:
            for n in RAW:
                if n != change:
                    with open(os.path.join(tmp, n), "wb") as fh:
                        fh.write(RAW[n])
            if change == "x.json":
                with open(os.path.join(tmp, change), "wb") as fh:
                    fh.write(b"{}")
            for flags in ([], ["--unpinned"]):
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    code = CHECK.main(flags + [tmp])
                result = buf.getvalue()
                valid = (code == 0 and result.count("ACCEPT ") == len(RAW)) if change is None else (
                    code == 1 and result.startswith("REJECT file-set: "))
                if not valid:
                    raise AssertionError("unexpected directory result for " + label + repr(flags))
            res.append((label, code))
    return res


def main(argv):
    if argv and not (len(argv) == 2 and argv[0] == "--workers" and argv[1].isdigit()):
        print(__doc__)
        return 2
    build_mutants()
    jobs = [(lab, subs, n, again) for lab, subs, names, _, again in SABOTAGE for n in names]
    codes = []
    for label, _, names, expected, _ in SABOTAGE:
        per_file = (expected,) * len(names) if isinstance(expected, str) else expected
        if len(per_file) != len(names):
            raise AssertionError("missing expected code for " + label)
        codes.extend(per_file)
    vjobs = [(lab, subs, n, False) for lab, subs, names in VARIANTS for n in names]
    workers = max(1, int(argv[1]) if argv else min(12, (os.cpu_count() or 2) - 2))
    with multiprocessing.get_context("fork").Pool(workers) as pool:
        built = pool.map(rebuild, jobs + vjobs, chunksize=1)
        for (lab, _, n, _), raw, c in zip(jobs, built, codes):
            if raw == RAW[n]:
                raise AssertionError("sabotage had no effect: " + lab)
            M.append(("sabotaged engine: " + lab, n, raw, c))
        ctl = controls() + [("variant engine: " + lab, n, raw) for (lab, _, n, _), raw in zip(vjobs, built[len(jobs):])]
        cases = [(n, raw) for _, n, raw, _ in M] + [(n, raw) for _, n, raw in ctl]
        if len(set(cases)) != len(cases):
            raise AssertionError("duplicate case or mutation with no effect")
        if any(want not in CODES for _, _, _, want in M):
            raise AssertionError("missing or invalid rejection expectation")
        loose = pool.map(judge, [(n, raw, False) for _, n, raw, _ in M], chunksize=2)
        tight = pool.map(judge, [(n, raw, True) for _, n, raw, _ in M], chunksize=16)
        cloose = pool.map(judge, [(n, raw, False) for _, n, raw in ctl], chunksize=1)
        ctight = pool.map(judge, [(n, raw, True) for _, n, raw in ctl], chunksize=1)
    bad, seen, lines = 0, set(), []
    for (lab, n, _, want), a, b in zip(M, loose, tight):
        good = a == want and b == "pin"
        seen.add(a)
        bad += not good
        lines.append("%s %s | %s | unpinned: %s | pinned: %s" % ("killed  " if good else "PROBLEM ", n[:5], lab, a, b))
    cbad = 0
    for (lab, n, raw), a, b in zip(ctl, cloose, ctight):
        good = a == "ACCEPT" and b == ("ACCEPT" if lab == "genuine" else "pin")
        cbad += not good
        lines.append("%s %s | control: %s | unpinned: %s | pinned: %s" % ("ok      " if good else "PROBLEM ", n[:5], lab, a, b))
    directory_cases = cli_cases()
    for lab, code in directory_cases:
        lines.append("ok       cli   | %s | both modes exit %d" % (lab, code))
    with open(os.path.join(HERE, "verify_electro_certs.py"), encoding="utf-8") as fh:
        src = fh.read()
    missing = sorted(c for c in CODES if '"%s"' % c not in src)
    if missing:
        raise AssertionError("obligation codes absent from the checker: " + ", ".join(missing))
    unused = sorted(CODES - seen)
    text = "\n".join(lines)
    print(text)
    print("guards no mutant reached: " + (", ".join(unused) or "none"))
    print("MUTANTS killed %d/%d unpinned and pinned (%d from sabotaged engines)" % (len(M) - bad, len(M), len(jobs)))
    total = len(ctl) + len(directory_cases)
    print("CONTROLS ok %d/%d" % (total - cbad, total))
    print("DIGEST " + hashlib.sha256(text.encode("ascii")).hexdigest())
    return 0 if bad == 0 and cbad == 0 else 1


CODES = {
    "limits", "constants", "plant", "scenario", "schema", "controller", "uncertainty", "json-number", "json-syntax",
    "json-duplicate-key", "rational-syntax", "tube-eps", "tube-step", "tube-initial", "tube-continuity", "tube-range",
    "ode-pressure", "ode-temperature", "ode-fraction-upper", "ode-fraction-lower", "arrhenius-range", "arrhenius-bound",
    "backflow", "trip-window", "lfl-window", "peak-claim", "static-claim", "linear-claim", "initial-equilibrium",
    "survive-bound", "survive-forever", "cliff-width", "lfl-after-trip", "purge-claim", "naive-floor", "floor-law",
    "decay-rate", "tracking-bound", "full-pressure", "no-import", "pressure-entry", "y-entry", "ride-through",
    "reduction", "grace-window", "critical-delay", "vent-bound", "vent-forever", "vent-breach", "pre-failure",
    "exp-domain", "plant-domain", "zero-division"}


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
