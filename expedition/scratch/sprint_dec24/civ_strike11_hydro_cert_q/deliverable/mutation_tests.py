"""Mutation and control suite for the HydroCert-Q checker.

Every mutant is checked as bytes with pins both enabled and disabled.
semantic  edited certificates
fuzz      seeded single-leaf edits
forged    certificates rebuilt by a sabotaged engine
control   runs with a known outcome (positive and negative)

A mutant counts as killed only if the checker raises CertError.
Usage: mutation_tests.py [--jobs N]
"""
import hashlib
import json
import multiprocessing
import os
import random
import sys
from fractions import Fraction as Q

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import verify_hydro_certs as V  # noqa: E402
from hydro_cert_q import certs, engine, instances, metrics  # noqa: E402

NAMES = sorted(V.THEOREMS)
C1, C2, C3, C4 = NAMES


def raw(name):
    with open(os.path.join(HERE, "certs", name), "rb") as fh:
        return fh.read()


# --------------------------------------------------------------------------
# edit helpers: each returns a function doc -> doc
# --------------------------------------------------------------------------
def walk(doc, path):
    for k in path:
        doc = doc[k]
    return doc


def put(*path_value):
    *path, key, value = path_value

    def edit(doc):
        node = walk(doc, path)
        if node[key] == value and type(node[key]) is type(value):
            raise ValueError("mutation changes nothing")
        node[key] = value
        return doc
    return edit


def bump(*path_delta):
    """Add an exact amount to a rational string or an integer leaf."""
    *path, key, delta = path_delta

    def edit(doc):
        node = walk(doc, path)
        old = node[key]
        node[key] = V.show(Q(old) + delta) if type(old) is str else old + delta
        return doc
    return edit


def swap(path, i, j):
    def edit(doc):
        node = walk(doc, path)
        node[i], node[j] = node[j], node[i]
        return doc
    return edit


def drop(path, i):
    def edit(doc):
        del walk(doc, path)[i]
        return doc
    return edit


def copy_over(path, src, dst):
    def edit(doc):
        node = walk(doc, path)
        node[dst] = json.loads(json.dumps(node[src]))
        return doc
    return edit


def shift_rows(path, rows, delta):
    """Move whole bound rows at every step (looser or tighter tube)."""
    def edit(doc):
        for step in walk(doc, path):
            for r in rows:
                step[r] = [x + delta for x in step[r]]
        return doc
    return edit


def cut_short(case, k):
    def edit(doc):
        doc["cases"][case]["tube"] = doc["cases"][case]["tube"][:-k]
        doc["cases"][case]["spec"]["steps"] -= k
        return doc
    return edit


def also(*edits):
    def edit(doc):
        for e in edits:
            doc = e(doc)
        return doc
    return edit


G1, S1, T1 = ("claims", "grids", 0), ("cases", 0, "spec"), ("cases", 0, "tube")
CL = "claims"
SEMANTIC = [
    # certificate 1
    ("c1 burst head lowered", C1, bump(CL, "H_burst", -15)),
    ("c1 linear estimate raised over burst", C1, bump(CL, "H_linear", 40)),
    ("c1 linear estimate lowered", C1, bump(CL, "H_linear", -10)),
    ("c1 static-reference bound hidden", C1, bump(CL, "H_static_reference_bound", -60)),
    ("c1 breach claimed one step early", C1, bump(*G1, "breach_step", -1)),
    ("c1 breach claimed one step late", C1, bump(*G1, "breach_step", 1)),
    ("c1 breach time edited", C1, bump(*G1, "breach_time", Q(1, 2))),
    ("c1 excess inflated", C1, bump(*G1, "excess_over_burst", 1)),
    ("c1 peak off by one grid unit", C1, bump(*G1, "H_peak_lo", Q(1, 1 << 41))),
    ("c1 friction factor doubled", C1, put(*S1, "f", ["4/125", "4/125"])),
    ("c1 wave speed raised", C1, put(*S1, "a", ["1400/1", "1400/1"])),
    ("c1 gravity rounded", C1, put(*S1, "g", "10/1")),
    ("c1 valve conductance edited", C1, bump(*S1, "K2", Q(1, 1000))),
    ("c1 vapour head edited", C1, put(*S1, "hvap", "-1000/1")),
    ("c1 closure made instantaneous", C1, put(*S1, "schedule", 1, 0, "1/1000")),
    ("c1 interval inverted in spec", C1, put(*S1, "href", ["451/1", "450/1"])),
    ("c1 rational not reduced", C1, put(*S1, "D", "6/4")),
    ("c1 elevation edited", C1, bump(*S1, "z", 5, -1)),
    ("c1 horizon truncated", C1, cut_short(0, 10)),
    ("c1 relaxed tolerance", C1, lambda d: walk(d, S1).update(tolerance="1/2") or d),
    ("c1 shifted reservoir", C1, put(*S1, "href", ["451/1", "451/1"])),
    ("c1 skip step and pad tail", C1, lambda d: walk(d, T1).append(
        walk(d, T1).pop(17)) or d),
    ("c1 forged peak time", C1, bump(*G1, "peak_step", 1)),
    ("c1 one tube step removed", C1, drop(T1, 17)),
    ("c1 two tube steps swapped", C1, swap(T1, 11, 12)),
    ("c1 lower and upper rows swapped", C1, swap(T1 + (20,), 0, 1)),
    ("c1 F and G rows swapped", C1, also(swap(T1 + (20,), 0, 2), swap(T1 + (20,), 1, 3))),
    ("c1 mirrored nodes", C1, lambda d: [r.reverse() for r in walk(d, T1)[9]] and d),
    ("c1 tube loosened by one unit", C1, also(shift_rows(T1, (0, 2), -1),
                                              shift_rows(T1, (1, 3), 1))),
    ("c1 tube tightened by one unit", C1, shift_rows(T1, (1, 3), -1)),
    ("c1 initial flow edited", C1, bump(*T1, 0, 0, 0, 1)),
    ("c1 reservoir reflection broken", C1, bump(*T1, 14, 0, 0, -1)),
    ("c1 valve bound edited", C1, bump(*T1, 14, 3, 20, 1)),
    ("c1 boolean in tube", C1, put(*T1, 3, 0, 4, True)),
    ("c1 string in tube", C1, put(*T1, 3, 0, 4, "7")),
    ("c1 cavity smuggled into liquid model", C1, put("cases", 0, "cavity", [[5, 3, 1, 1]])),
    ("c1 refinement grid replaced by coarse grid", C1, copy_over(("cases",), 0, 1)),
    ("c1 case dropped", C1, drop(("cases",), 1)),
    ("c1 extra key", C1, lambda d: d["cases"][0].update(note="ok") or d),
    ("c1 format tag edited", C1, put("format", "hydrocert-q/1")),
    ("c1 theorem tag edited", C1, put("theorem", "critical_closure_cliff")),
    ("c1 claims removed", C1, lambda d: d.pop("claims") and d),
    ("c1 document replaced by list", C1, lambda d: [d]),
    # certificate 2
    ("c2 rating lowered", C2, bump(CL, "rating", -45)),
    ("c2 rating raised", C2, bump(CL, "rating", 100)),
    ("c2 linear estimate edited", C2, bump(CL, "H_linear", 60)),
    ("c2 uncavitated peak lowered", C2, bump(CL, "grids", 0, "uncavitated_head_max", -1)),
    ("c2 collapse step edited", C2, bump(CL, "grids", 0, "cavity_collapse_step", -1)),
    ("c2 spike inflated", C2, bump(CL, "grids", 1, "H_spike_lo", 5)),
    ("c2 cavity volume claim edited", C2,
     bump(CL, "grids", 0, "cavity_max_volume_per_area", Q(1, 100))),
    ("c2 cavity table emptied", C2, put("cases", 1, "cavity", [])),
    ("c2 pump collapses at end of step", C2,
     put("cases", 1, "collapse_fractions", 0, 3, "1/1")),
    ("c2 omit interior collapse", C2, drop(("cases", 3, "collapse_fractions"), -1)),
    ("c2 move collapse into next step", C2, bump("cases", 3, "collapse_fractions", 0, 0, 1)),
    ("c2 inflate upper volume", C2, bump(*G1, "cavity_max_volume_per_area_hi", 1)),
    ("c2 shorten wet horizon", C2, cut_short(3, 8)),
    ("c2 edit downstream reservoir", C2, put("cases", 1, "spec", "href", ["81/1", "81/1"])),
    ("c2 alter wet pump arrival", C2, bump("cases", 1, "tube", 4, 3, 0, 1)),
    ("c2 one cavity row removed", C2, drop(("cases", 1, "cavity"), 7)),
    ("c2 last pump cavity row removed", C2, lambda d: d["cases"][1]["cavity"].remove(
        [r for r in d["cases"][1]["cavity"] if r[1] == 0][-1]) or d),
    ("c2 cavity volume plus one unit", C2, bump("cases", 1, "cavity", 4, 3, 1)),
    ("c2 cavity volume negative", C2, bump("cases", 1, "cavity", 0, 2, -(1 << 60))),
    ("c2 cavity moved to another node", C2, bump("cases", 1, "cavity", 0, 1, 5)),
    ("c2 cavity rows out of order", C2, swap(("cases", 1, "cavity"), 0, 1)),
    ("c2 cavity switched off in spec", C2, put("cases", 1, "spec", "cavity", False)),
    ("c2 wet and dry cases exchanged", C2, swap(("cases",), 0, 1)),
    ("c2 dry tube reused as wet tube", C2, lambda d: d["cases"][1].update(
        tube=d["cases"][0]["tube"], cavity=[]) or d),
    ("c2 vapour head edited", C2, put("cases", 1, "spec", "hvap", "-9/1")),
    ("c2 pump run-down slowed", C2, put("cases", 1, "spec", "trip_time", "5/1")),
    ("c2 valley flattened", C2, put("cases", 1, "spec", "z", 8, "0/1")),
    ("c2 pump inflow edited", C2, bump("cases", 1, "tube", 1, 0, 0, -2)),
    ("c2 reservoir reflection broken", C2, bump("cases", 1, "tube", 40, 2, 16, -1)),
    # certificate 3
    ("c3 static reduction inflated", C3, bump(CL, "reduction_static_global", Q(1, 20))),
    ("c3 steady reduction inflated", C3, bump(CL, "reduction_steady_global", Q(1, 100))),
    ("c3 margin inflated", C3, bump(CL, "cavitation_margin", 1)),
    ("c3 surge bound lowered", C3, bump(CL, "two_stage_rise_sup", -1)),
    ("c3 cell dropped", C3, drop(("cells",), 50)),
    ("c3 cell duplicated over another", C3, copy_over(("cells",), 0, 1)),
    ("c3 cell copied with forged index", C3, also(copy_over(("cells",), 0, 1),
                                                  put("cells", 1, "cell", [0, 0, 1]))),
    ("c3 cells exchanged under fixed indices", C3, also(
        swap(("cells",), 0, 1), put("cells", 0, "cell", [0, 0, 0]),
        put("cells", 1, "cell", [0, 0, 1]))),
    ("c3 box narrowed in wave speed", C3, put("common", "cuts", "a", 0, "980/1")),
    ("c3 box narrowed in friction", C3, put("common", "cuts", "f", 6, "19/1000")),
    ("c3 box narrowed in head", C3, put("common", "cuts", "H0", 0, "61/1")),
    ("c3 gap between cells", C3, bump("common", "cuts", "a", 3, 1)),
    ("c3 closure time lengthened", C3, put("common", "Tc", "120/1")),
    ("c3 knee edited", C3, put("common", "knee", ["20/1", "11/50"])),
    ("c3 tolerance override", C3, lambda d: d["common"].update(min_gain="0/1") or d),
    ("c3 boolean zero index", C3, put("cells", 0, "cell", 0, False)),
    ("c3 fixed nominal dt", C3, put("cells", 0, "dt", ["1/1", "1/1"])),
    ("c3 shorten cell and closure", C3, also(bump("cells", 0, "shut_by_step", -1),
        drop(("cells", 0, "linear"), -1), drop(("cells", 0, "two_stage"), -1))),
    ("c3 ignore valve vertex", C3, bump("cells", 0, "two_stage", 43, 2, 8, 1)),
    ("c3 tail reflection changed", C3, bump("cells", 0, "two_stage", -1, 3, 8, 1)),
    ("c3 skip final linear step", C3, drop(("cells", 0, "linear"), -1)),
    ("c3 two-stage tube used as linear tube", C3, lambda d: d["cells"][3].update(
        linear=d["cells"][3]["two_stage"][:len(d["cells"][3]["linear"])]) or d),
    ("c3 linear peak inflated in one cell", C3, bump("cells", 5, "linear", 90, 0, 8, 4000)),
    ("c3 two-stage tail truncated", C3, drop(("cells", 2, "two_stage"), -1)),
    ("c3 last cell upper bound cut", C3, bump("cells", 95, "two_stage", 100, 1, 4, -1)),
    ("c3 refinement tubes exchanged", C3, swap(("cases",), 0, 1)),
    ("c3 refinement claim edited", C3, bump(CL, "refinement", 0, "two_stage_rise", 1, -1)),
    # certificate 4
    ("c4 knee nudged by one quantum", C4, bump(CL, "cliffs", 0, "points", 1, "t_knee",
                                               Q(1, 65536))),
    ("c4 survive and rupture exchanged", C4, swap(("cases",), 1, 2)),
    ("c4 rupture and cavitation sets exchanged", C4, also(
        swap(("cases",), 0, 4), swap(("cases",), 1, 5))),
    ("c4 allowable head raised", C4, bump(CL, "cliffs", 0, "H_allow", Q(1, 100))),
    ("c4 mode relabelled", C4, put(CL, "cliffs", 1, "mode", "rupture")),
    ("c4 trough claim lifted", C4, bump(CL, "cliffs", 1, "points", 2, "P_min", 1, 1)),
    ("c4 quantum widened", C4, put(CL, "quantum", "1/2")),
    ("c4 schedule edited in spec", C4, put("cases", 1, "spec", "schedule", 1, 1, "1/5")),
    ("c4 horizon truncated", C4, cut_short(5, 100)),
    ("c4 skip threshold sample", C4, copy_over(("cases", 2, "tube"), 191, 192)),
    ("c4 vapour head lowered", C4, put("cases", 6, "spec", "hvap", "-11/1")),
]


def text_edit(old, new):
    def edit(data):
        out = data.replace(old, new, 1)
        if out == data:
            raise ValueError("mutation changes nothing")
        return out
    return edit


# byte edits that must fail even without pins
TEXT = [
    ("text signed zero", C3, text_edit(b'"cell":[0,0,0]', b'"cell":[-0,0,0]')),
    ("text escaped key", C1, text_edit(b'"cases"', br'"c\u0061ses"')),
    ("text surrogate", C1, text_edit(b'"hydrocert-q/2"', br'"\ud800"')),
    ("text excessive nesting", C1, lambda b: b"[" * 2000 + b + b"]" * 2000),
    ("text float token", C1, text_edit(b'"breach_step":23', b'"breach_step":23.0')),
    ("text exponent token", C1, text_edit(b'"breach_step":23', b'"breach_step":23e0')),
    ("text NaN token", C1, text_edit(b'"breach_step":23', b'"breach_step":NaN')),
    ("text Infinity token", C2, text_edit(b'"cavity_first_step":3', b'"cavity_first_step":Infinity')),
    ("text duplicate key", C1, text_edit(b'"breach_step":23', b'"breach_step":9,"breach_step":23')),
    ("text truncated file", C1, lambda b: b[:-40]),
    ("text non-ascii byte", C1, lambda b: b + b"\xff"),
    ("text decimal string", C1, text_edit(b'"H_burst":"780/1"', b'"H_burst":"780.0"')),
    ("text wrong certificate content", C1, lambda b: raw(C2)),
]

# The first three edits preserve the parsed object but break canonical bytes.
ENCODING = []
for _n in NAMES:
    ENCODING += [
        ("trailing space " + _n[:5], _n, lambda b: b + b" "),
        ("missing newline " + _n[:5], _n, lambda b: b[:-1]),
        ("key order " + _n[:5], _n, lambda b: json.dumps(
            dict(reversed(list(json.loads(b).items()))), separators=(",", ":")).encode() + b"\n"),
        ("digit flip " + _n[:5], _n, lambda b: b[:5000] + b[5000:].replace(b"1", b"2", 1)),
    ]

FUZZ = [(C1, 60), (C2, 30), (C3, 4), (C4, 6)]


def fuzz_edit(seed):
    def edit(doc):
        rng = random.Random(seed)
        while True:
            node = doc
            while True:
                keys = sorted(node) if type(node) is dict else range(len(node))
                if not len(keys):
                    break
                k = keys[rng.randrange(len(keys))]
                if type(node[k]) in (dict, list):
                    node = node[k]
                    continue
                old = node[k]
                if type(old) is bool:
                    node[k] = not old
                elif type(old) is int:
                    node[k] = old + rng.choice((-1, 1)) * (1 << rng.randrange(12))
                elif V.RATIONAL.match(old):
                    node[k] = V.show(Q(old) + Q(rng.choice((-1, 1)), 1 << rng.randrange(30)))
                else:
                    node[k] = old + "_"
                return doc
    return edit


# --------------------------------------------------------------------------
# sabotaged engines: internally consistent certificates with wrong physics
# --------------------------------------------------------------------------
P = engine.Propagator


def wrap_init(change):
    base = P.__init__

    def init(self, spec):
        base(self, spec)
        change(self)
    P.__init__ = init


def scale_friction(lo, hi=None):
    def change(self):
        self.k_lo, self.k_hi = self.k_lo * lo, self.k_hi * (lo if hi is None else hi)
    return lambda: wrap_init(change)


def swap_kappa():
    def change(self):
        self.k_lo, self.k_hi = self.k_hi, self.k_lo
    wrap_init(change)


def nominal_time():
    def change(self):
        self.dt_long = self.dt_short = (self.dt_long + self.dt_short) / 2
    wrap_init(change)


def fixed_impedance():
    def change(self):
        self.b = (sum(self.b) / 2,) * 2
    wrap_init(change)


def omit_vertex(base, self, n, a, b):
    _, upper = base(self, n, a, b)
    tau = engine.tau_at(self.s["schedule"], n * self.dt_short)
    theta = self.s["K2"] * (tau * self.b[1]) ** 2
    lower = min(self._valve_g(p, theta, self.href[1], False) for p in (a, b))
    return lower, upper


def changed_reservoir():
    instances.C1["H0"] += 1


def slow_wave():
    def change(self):
        self.b = tuple(q * Q(99, 100) for q in self.b)
    wrap_init(change)


def patch_valve(fn):
    def apply():
        base = P._valve
        P._valve = lambda self, n, a, b: fn(base, self, n, a, b)
    return apply


def edit_state(fn):
    def apply():
        base = P.step

        def step(self, n, st, X):
            rows, cav = base(self, n, st, X)
            return fn(self, rows, cav, X)
        P.step = step
    return apply


def soft_reservoir(self, rows, cav, X):
    if self.s["kind"] == "reservoir_valve":
        rows[0][0], rows[1][0] = rows[2][0], rows[3][0]
    return rows, cav


def leaky_cavity(self, rows, cav, X):
    return rows, {i: (max(1, lo - 1000), hi) for i, (lo, hi) in cav.items()}


def double_cavity(self, rows, cav, X):
    return rows, {i: (2 * lo - X.get(i, (0, 0))[0], 2 * hi - X.get(i, (0, 0))[1])
                  for i, (lo, hi) in cav.items()}


def wider(self, rows, cav, X):
    if self.s["kind"] == "reservoir_valve":
        rows[2][3] -= 1
        rows[3][3] += 1
    return rows, cav


def inward_rounding():
    engine.floor_q, engine.ceil_q = engine.ceil_q, engine.floor_q


def warm_vapour():
    base = P.__init__

    def init(self, spec):
        base(self, spec)
        if self.v:
            self.v = [q + 2 * self.S for q in self.v]
    P.__init__ = init


def no_cavity():
    """The cavity is silently dropped from step 10 onwards."""
    base = P.step

    def step(self, n, st, X):
        if n < 10:
            return base(self, n, st, X)
        keep, self.s = self.s, dict(self.s, cavity=False)
        try:
            return base(self, n, st, {})
        finally:
            self.s = keep
    P.step = step


def bigger_box_claim():
    instances.CUTS.update(a=4, f=3, H0=1)


def easy_knee():
    instances.KNEE = (Q(12), Q(23, 100))


def low_burst():
    instances.C1["burst"] = Q(765)


FORGED = [
    ("forged friction sign reversed", certs.cert1, C1, scale_friction(-1)),
    ("forged friction omitted", certs.cert1, C1, scale_friction(0)),
    ("forged friction halved", certs.cert1, C1, scale_friction(Q(1, 2))),
    ("forged friction one part in a million", certs.cert1, C1,
     scale_friction(Q(1000001, 1000000))),
    ("forged valve ignores closure time", certs.cert1, C1,
     patch_valve(lambda base, self, n, a, b: (a, b))),
    ("forged valve one step ahead", certs.cert1, C1,
     patch_valve(lambda base, self, n, a, b: base(self, n + 1, a, b))),
    ("forged reservoir reflects without sign", certs.cert1, C1, edit_state(soft_reservoir)),
    ("forged wave speed one percent low", certs.cert1, C1, slow_wave),
    ("forged inward rounding", certs.cert1, C1, inward_rounding),
    ("forged loose tube", certs.cert1, C1, edit_state(wider)),
    ("forged weaker burst head", certs.cert1, C1, low_burst),
    ("forged higher reservoir and rebalanced valve", certs.cert1, C1, changed_reservoir),
    ("forged cavity volume leaks", certs.cert2, C2, edit_state(leaky_cavity)),
    ("forged cavity volume doubled", certs.cert2, C2, edit_state(double_cavity)),
    ("forged vapour head two metres high", certs.cert2, C2, warm_vapour),
    ("forged cavity suppressed", certs.cert2, C2, no_cavity),
    ("forged friction corners swapped", certs.cert3, C3, swap_kappa),
    ("forged wave-speed timing ignored", certs.cert3, C3, nominal_time),
    ("forged impedance at cell midpoint", certs.cert3, C3, fixed_impedance),
    ("forged valve endpoint minimum", certs.cert3, C3, patch_valve(omit_vertex)),
    ("forged coarser box split", certs.cert3, C3, bigger_box_claim),
    ("forged different knee", certs.cert3, C3, easy_knee),
]


def forged_breach(*args):
    """A forger whose engine never breaches simply invents a breach step."""
    try:
        return metrics.breach_step(*args)
    except ValueError:
        return 23


# --------------------------------------------------------------------------
# controls with known outcomes
# --------------------------------------------------------------------------
def solve(spec):
    tube, cav = P(spec).run()
    return tube, cav, metrics.summarise(spec, tube, cav)


def control_baseline(name):
    data = raw(name)
    return V.verify_bytes(name, data) == V.verify_bytes(name, data, pinned=False)


def control_frictionless():
    """Without friction the peak never exceeds the linear Joukowsky head."""
    s = instances.cert1_spec(20)
    s["f"] = (Q(0), Q(0))
    s["K2"] = Q(9, 450)
    _, _, m = solve(s)
    kick = Q(1200) * 3 / instances.G
    slack = Q(1, 1 << 30)
    return kick - slack <= m["rise_lo"] and m["rise_hi"] <= kick + slack


def control_steady():
    """A valve held open keeps the steady state to within rounding."""
    s = instances.cert1_spec(20)
    s["schedule"] = [(Q(0), Q(1)), (Q(10**6), Q(1))]
    tube, _, _ = solve(s)
    return all(abs(x - y) < 1 << 12 for r0, r1 in zip(tube[0], tube[-1])
               for x, y in zip(r0, r1))


def control_no_cavity():
    """At a high static head the same pump trip forms no cavity."""
    s = instances.cert2_spec(16, True)
    s["href"] = (Q(200), Q(200))
    tube, cav, _ = solve(s)
    dry, _, _ = solve(dict(s, cavity=False))
    return cav == [] and tube == dry


def control_straight_knee():
    """A knee on the straight line is the linear closure: zero reduction."""
    M = instances.MAIN
    args = (8, 24, (M["a"],) * 2, (M["f"],) * 2, (M["H0"],) * 2)
    one = solve(instances.main_spec(*args, instances.linear(M["Tc"]), 110))[0]
    two = solve(instances.main_spec(
        *args, instances.two_stage(M["Tc"], Q(24), Q(3, 4)), 110))[0]
    return one == two


def control_high_head():
    """On a head-controlled system the best knee of a 5 x 5 grid saves under 20 percent."""
    M = dict(L=Q(2000), D=Q(4, 5), f=Q(9, 500), H0=Q(80), V=Q(2), Tc=Q(40))
    loss = instances.steady_loss(M["L"], M["D"], M["f"], M["V"])

    def rise(schedule):
        return solve(dict(
            kind="reservoir_valve", N=8, bits=20, L=M["L"], D=M["D"], g=instances.G,
            f=(M["f"],) * 2, a=(Q(1000),) * 2, href=(M["H0"],) * 2,
            K2=M["V"] ** 2 / (M["H0"] - loss), z=[Q(0)] * 9, hvap=Q(-10), cavity=False,
            schedule=schedule, steps=184))[2]
    line = rise(instances.linear(M["Tc"]))["rise_hi"]
    best = min(rise(instances.two_stage(M["Tc"], Q(4 * i), Q(j, 20)))["rise_lo"]
               for i in range(1, 6) for j in (10, 12, 13, 14, 16))
    return 0 < 1 - best / line < Q(1, 5)


def control_interior():
    """Check point trajectories at a knee, a shared cut and interior triples."""
    doc = json.loads(raw(C3))
    for pos, weight in ((0, Q(1, 3)), (47, Q(1)), (48, Q(0)), (95, Q(4, 7))):
        cell = doc["cells"][pos]
        point = []
        for key, i in zip(("a", "f", "H0"), cell["cell"]):
            lo, hi = map(Q, doc["common"]["cuts"][key][i:i+2])
            point.append((lo + weight * (hi - lo),) * 2)
        for name, sch in (("linear", instances.linear(Q(96))),
                          ("two_stage", instances.two_stage(Q(96), *instances.KNEE))):
            outer = cell[name]
            spec = instances.main_spec(8, 28, *point, sch, len(outer) - 1)
            inner = P(spec).run()[0]
            for wide, narrow in zip(outer, inner):
                for k in (0, 2):
                    if any(not (l << 16 <= x <= y <= h << 16)
                           for l, h, x, y in zip(wide[k], wide[k+1], narrow[k], narrow[k+1])):
                        return False
    return True


CONTROLS = [("control unmodified " + n[:5], (lambda n=n: control_baseline(n))) for n in NAMES]
CONTROLS += [
    ("control variable Courant point trajectories", control_interior),
    ("control frictionless equals Joukowsky", control_frictionless),
    ("control steady state preserved", control_steady),
    ("control no cavity at high static head", control_no_cavity),
    ("control straight knee gives no gain", control_straight_knee),
    ("control high-head system gains little", control_high_head),
]


# --------------------------------------------------------------------------
def expect_kill(name, data):
    if data == raw(name):
        return False, "mutation changes nothing"
    reasons = []
    for pinned in (True, False):
        try:
            V.verify_bytes(name, data, pinned=pinned)
        except V.CertError as exc:
            reasons.append(str(exc)[:90])
        else:
            return False, "SURVIVED pinned=%s" % pinned
    if reasons[0] != "pinned SHA-256 mismatch" or reasons[1] == reasons[0]:
        return False, "wrong pin path"
    return True, reasons[1]


def run_one(task):
    try:
        return run_task(task)
    except Exception as exc:  # an unexpected crash is a failure, never a kill
        return task[0], str(task[1]), False, "crash: %r" % (exc,)


def run_task(task):
    kind, i = task
    if kind == "control":
        title, fn = CONTROLS[i]
        return kind, title, bool(fn()), "expected outcome"
    if kind == "forged":
        title, build, name, sabotage = FORGED[i]
        sabotage()
        certs.breach_step = forged_breach
        try:
            data = certs.dumps(build()).encode("ascii")
        except (engine.EngineError, ValueError, AssertionError) as exc:
            return kind, title, False, "forgery not built: %s" % exc
        if data == raw(name):
            return kind, title, False, "forgery identical to original"
        return (kind, title) + expect_kill(name, data)
    if kind == "semantic":
        title, name, edit = SEMANTIC[i]
        data = certs.dumps(edit(json.loads(raw(name)))).encode("ascii")
    elif kind == "fuzz":
        name, seed = i
        title = "fuzz %s seed %d" % (name[:5], seed)
        data = certs.dumps(fuzz_edit(seed)(json.loads(raw(name)))).encode("ascii")
    else:
        title, name, edit = (TEXT if kind == "text" else ENCODING)[i]
        data = edit(raw(name))
    return (kind, title) + expect_kill(name, data)


def main(argv):
    jobs = int(argv[argv.index("--jobs") + 1]) if "--jobs" in argv else 8
    tasks = [("control", i) for i in range(len(CONTROLS))]
    tasks += [("encoding", i) for i in range(len(ENCODING))]
    tasks += [("text", i) for i in range(len(TEXT))]
    tasks += [("semantic", i) for i in range(len(SEMANTIC))]
    tasks += [("fuzz", (n, s)) for n, k in FUZZ for s in range(k)]
    tasks += [("forged", i) for i in range(len(FORGED))]
    # a fresh process per task keeps every sabotaged engine isolated
    with multiprocessing.Pool(jobs, maxtasksperchild=1) as pool:
        results = pool.map(run_one, tasks, chunksize=1)
    tally, bad = {}, []
    for kind, title, ok, why in results:
        good, total = tally.get(kind, (0, 0))
        tally[kind] = (good + ok, total + 1)
        if not ok:
            bad.append("%s: %s" % (title, why))
        if "--verbose" in argv:
            print("%-5s %-9s %-46s %s" % ("ok" if ok else "FAIL", kind, title, why))
    for kind, (good, total) in tally.items():
        print("%-9s %d/%d" % (kind, good, total))
    mutants = [r for r in results if r[0] != "control"]
    killed = sum(r[2] for r in mutants)
    print("MUTANTS KILLED %d/%d in both pinned and unpinned modes" % (killed, len(mutants)))
    print("SUITE DIGEST %s" % hashlib.sha256(repr(results).encode("utf-8")).hexdigest())
    for line in bad:
        print("FAIL " + line)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
