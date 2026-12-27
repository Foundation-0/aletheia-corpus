#!/usr/bin/env python3
"""Mutation and negative-control suite for AeroCert-Q.

Each mutant is attacked in two modes:
  unpinned  the attacker re-seals the SHA-256; only semantic checks can kill it
  pinned    the same re-sealed mutant against the pinned digests
Digest-tamper mutants are the one class that is not re-sealed.
A crash is not a kill: only an explicit Reject counts.
"""
import copy
import hashlib
import importlib.util
import json
import multiprocessing
import os
import re
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))


def load_module(name):
    sp = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + ".py"))
    mod = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(mod)
    return mod


V = load_module("verify_aero_certs")
CERTS = V.load(os.path.join(HERE, "certs"))
C1, C2, C3, C4 = tuple(V.FILES)
MUT = []          # (id, cert, function, reseal)


def add(mid, cert, fn, reseal=True):
    MUT.append((mid, cert, fn, reseal))


def walk(obj, path):
    for k in path[:-1]:
        obj = obj[k]
    return obj, path[-1]


def bump(*path, by=None, to=None):
    """Mutate one rational (by a delta) or replace any node."""
    def fn(c):
        o, k = walk(c, path)
        o[k] = to if by is None else str(Fr(o[k]) + Fr(by))
    return fn


def drop(*path):
    def fn(c):
        o, k = walk(c, path)
        del o[k]
    return fn


def reclaim(c):
    """Recompute certificate 3 headline claims so that a mutant stays self-consistent."""
    red, rel, es, bs = [], [], [], []
    for b in c["blocks"]:
        for x in b["cells"]:
            e, s = Fr(x["soc_escape"]), Fr(x["soc_baseline_fails"])
            red.append(s - e)
            rel.append((s - e) / s)
            es.append(e)
            bs.append(s)
    for k, v in (("min_reduction", min(red)), ("max_reduction", max(red)), ("min_relative_reduction", min(rel)),
                 ("max_relative_reduction", max(rel)), ("box_escape_soc", max(es)), ("box_baseline_soc", max(bs))):
        c[k] = str(v)
    c["cell_count"] = len(red)


def then_reclaim(fn):
    def g(c):
        fn(c)
        reclaim(c)
    return g


# ---- A. aircraft contract: every physical constant relaxed in the attacker's favour
FAVOUR = {"g": "9", "A": "1/2", "FM": "4/5", "eta": "9/10", "Paux": "0", "Q": "90000", "Sx": "0", "Sz": "0",
          "zr": "60", "Vmin": "30", "tau": "1/10", "z0": "60", "vx0": "6", "sink0": "1", "vtouch": "4",
          "vxtouch": "6", "atouch": "3", "alpha": "1", "beta": "1/2", "socmin": "0", "kq": "0", "kr": "1",
          "rmax": "100", "empty": "10", "dcross": "2"}
for i, (k_, v_) in enumerate(sorted(FAVOUR.items())):
    add("spec-" + k_, (C1, C2, C3, C4)[i % 4], bump("spec", k_, to=v_))
add("spec-voc-knee-removed", C3, bump("spec", "voc", to=[["40", "10"], ["40", "10"]]))
add("spec-voc-raised", C4, bump("spec", "voc", 0, 0, by=2))
add("spec-key-dropped", C1, drop("spec", "Vmin"))

# ---- B. witness tampering, safe side (each pushes the certificate towards "safer")
n1 = len(CERTS[C1]["safe_prefix"]["w"])
SAFE_SITES = [("c1-prefix", C1, ("safe_prefix",), (3, 100, n1 - 2)),
              ("c1-escape", C1, ("escape",), (5, 40, 90))]
for bi in (0, 2, 5, 8, 9):
    SAFE_SITES.append(("c2-b%d" % bi, C2, ("brackets", bi, "safe"), (17, 350)))
for tag, cert, pre, idx in SAFE_SITES:
    for j in idx:
        add("%s-norm-lower-raised-%d" % (tag, j), cert, bump(*pre, "w", j, 0, by=1))
        add("%s-norm-upper-lowered-%d" % (tag, j), cert, bump(*pre, "w", j, 1, by=-1))
        add("%s-bus-sag-understated-%d" % (tag, j), cert, bump(*pre, "V", j, by=Fr(1, 2)))
        add("%s-soc-overstated-%d" % (tag, j), cert, bump(*pre, "s", j, by=Fr(1, 1000)))
    j = idx[-1]
    add("%s-inflow-understated-%d" % (tag, j), cert, bump(*pre, "w", j, 2, by=Fr(-1, 64)))
for j in (10, 60):
    add("c3-escape-inflow-r1-%d" % j, C3, bump("blocks", 0, "escape_w", 80 if j == 60 else 0, 2, by=Fr(-1, 64)))
    add("c3-escape-inflow-r2-%d" % j, C3, bump("blocks", 1, "escape_w", 80 if j == 60 else 1, 3, by=Fr(-1, 64)))
    add("c3-escape-inflow-r3-%d" % j, C3, bump("blocks", 2, "escape_w", 80 if j == 60 else 2, 4, by=Fr(-1, 64)))
add("c3-escape-voltage-last-cell", C3, bump("blocks", -1, "cells", -1, "eV", -1, by=Fr(1, 2)))
add("c3-escape-soc-last-cell", C3, bump("blocks", -1, "cells", -1, "es", -1, by=Fr(1, 1000)))
add("c3-brownout-voltage", C3, bump("blocks", 0, "cells", 7, "eV", -1, to="33"))

# ---- C. witness tampering, failure side (each pushes towards "baseline is worse")
FAIL_SITES = [("c1-failure", C1, ("failure",), 60)] + \
    [("c2-f%d" % b, C2, ("brackets", b, "fail"), 100) for b in (0, 3, 6, 9)]
for tag, cert, pre, j in FAIL_SITES:
    add(tag + "-inflow-overstated", cert, bump(*pre, "w", j, 2, by=Fr(1, 64)))
    add(tag + "-voltage-too-low", cert, bump(*pre, "V", j, by=Fr(-1, 4)))
    add(tag + "-soc-drained", cert, bump(*pre, "s", j, by=Fr(-1, 1000)))
    add(tag + "-required-voltage-raised", cert, bump(*pre, "Vr", by=2))
for b in (0, 13, 31):
    add("c3-crossing-inflow-%d" % b, C3, bump("blocks", b, "lam", by=Fr(1, 64)))
    add("c3-crossing-vreq-%d" % b, C3, bump("blocks", b, "Vr", by=1))
    add("c3-baseline-soc-drained-%d" % b, C3, bump("blocks", b, "cells", 3, "bs", 20, by=Fr(-1, 1000)))
add("c3-baseline-inflow", C3, bump("blocks", 0, "baseline_w", 20, 2, by=Fr(1, 64)))
add("c1-pnr-inflow", C1, bump("pnr", "lam", by=Fr(1, 64)))
add("c1-pnr-vreq", C1, bump("pnr", "Vr", by=1))
add("c1-pnr-earlier", C1, bump("pnr", "step", to=100))
add("c1-pnr-before-braking", C1, bump("pnr", "step", to=20))
add("c1-pnr-altitude", C1, bump("pnr", "z", by=10))
add("c1-healthy-sag", C1, bump("healthy", "V", by=Fr(1, 16)))
add("c1-healthy-inflow", C1, bump("healthy", "w", 4, by=Fr(-1, 16)))
add("c1-healthy-five", C1, bump("healthy", "allocation", to=["0"] + ["1/5"] * 5))
add("c1-forged-discriminant", C1, bump("locked_hover", "disc_upper", by=-1))
add("c1-locked-hover-load", C1, bump("locked_hover", "w", 2, by=1))
add("c2-failure-understated-power", C2, bump("brackets", 0, "fail", "upper", 0, 2, by=-1))
add("c2-failure-drop-prefix", C2, drop("brackets", 2, "fail", "upper", 0))


# ---- D. schedules and allocations
def base_gamma(c):
    for r in c["sched_baseline"]:
        r[3] = "9/100"


def equal_five(c):
    c["allocation"]["relaxed"] = ["0"] + ["1/5"] * 5


add("c1-baseline-uses-rotor3", C1, base_gamma)
add("c3-baseline-uses-rotor3", C3, base_gamma)
add("c2-locked-uses-rotor3", C2, bump("schedules", "forward_locked", 5, 3, to="9/100"))
add("c2-relaxed-drops-rotor3", C2, bump("schedules", "forward_relaxed", 5, 3, to="0"))
add("c3-relaxed-gam-too-large", C3, bump("sched_escape", 5, 3, to="1/4"))
add("c3-gam-swapped", C3, bump("sched_escape", 5, 3, to="1/10"))
add("c3-escape-hard-touchdown", C3, bump("sched_escape", 5, 2, to="1"))
add("c3-escape-stops-high", C3, drop("sched_escape", 5))
add("c3-escape-runs-on-fast", C3, bump("sched_escape", 5, 1, to="0"))
add("c3-escape-glide-shortened", C3, bump("sched_escape", 1, 0, by=-1))
add("c3-escape-overbraked", C3, bump("sched_escape", 3, 1, to="-3"))
add("c1-baseline-slower-strawman", C1, bump("sched_baseline", 1, 2, to="1/4"))
add("c3-baseline-flare-removed", C3, drop("sched_baseline", 4))
add("c3-baseline-step-count", C3, bump("sched_baseline", 2, 4, to=28))
add("c3-zero-steps", C3, bump("sched_escape", 0, 4, to=0))
add("c3-boolean-steps", C3, bump("sched_escape", 0, 4, to=True))
add("c3-negative-phase", C3, bump("sched_escape", 0, 0, to="-3"))
add("c4-equal-five-rotor-allocation", C4, equal_five)
add("c4-locked-with-dead-rotor", C4, bump("allocation", "locked", to=["1/6"] * 6))
add("c4-locked-three-rotor", C4, bump("allocation", "locked", to=["0", "1/3", "0", "1/3", "0", "1/3"]))
add("c4-relaxed-pitch-broken", C4, bump("allocation", "relaxed", 3, to="1/9"))
add("c4-relaxed-roll-broken", C4, bump("allocation", "relaxed", 1, by=Fr(1, 100)))
add("c4-asymmetric-trim-as-symmetric", C4,
    bump("allocation", "locked", to=["0", "1/5", "3/10", "0", "1/5", "3/10"]))

# ---- E. coverage
add("c3-drop-cell", C3, then_reclaim(drop("blocks", 5, "cells", 3)))
add("c3-drop-last-cell", C3, then_reclaim(drop("blocks", -1, "cells", -1)))
add("c3-drop-block", C3, then_reclaim(drop("blocks", 9)))
add("c3-drop-worst-mass-row", C3, then_reclaim(lambda c: (c["blocks"].__delitem__(slice(28, 32)), c["m_edges"].pop())))
add("c3-shrink-R-box", C3, bump("R_edges", 8, to="49/400"))
add("c3-shrink-gust-box", C3, bump("W_edges", 2, to="3/2"))
add("c3-shrink-density-box", C3, bump("rho_edges", 0, to="59/50"))
add("c3-edges-unsorted", C3, bump("m_edges", 3, to="24"))
add("c3-boolean-index", C3, bump("blocks", 0, "cells", 1, "j", to=True))
add("c3-duplicate-cell-index", C3, bump("blocks", 0, "cells", 4, "j", to=3))
add("c3-shift-interior-edge", C3, bump("R_edges", 3, by=Fr(1, 10000)))


def swap_blocks(c):
    c["blocks"][0], c["blocks"][1] = c["blocks"][1], c["blocks"][0]


def dup_block(c):
    c["blocks"][3] = copy.deepcopy(c["blocks"][2])


def relabel_block(c):
    c["blocks"][31] = copy.deepcopy(c["blocks"][0])
    c["blocks"][31]["idx"] = [7, 1, 1]
    reclaim(c)


def relabel_cell(c):
    x = copy.deepcopy(c["blocks"][4]["cells"][0])
    x["j"] = 7
    c["blocks"][4]["cells"][7] = x
    reclaim(c)


add("c3-swap-blocks", C3, swap_blocks)
add("c3-duplicate-block", C3, dup_block)
add("c3-easy-block-as-hard", C3, relabel_block)
add("c3-easy-cell-as-hard", C3, relabel_cell)
add("c2-drop-bracket", C2, drop("brackets", 4))
add("c2-reorder-brackets", C2, lambda c: c["brackets"].reverse())
add("c2-relabel-controller", C2, bump("brackets", 0, "controller", to="forward_relaxed"))


# ---- F. claims
def escape_soc(b, j, by):
    return then_reclaim(bump("blocks", b, "cells", j, "soc_escape", by=by))


def base_soc(b, j, by):
    return then_reclaim(bump("blocks", b, "cells", j, "soc_baseline_fails", by=by))


add("c3-claim-escape-soc-first", C3, escape_soc(0, 0, Fr(-1, 256)))
add("c3-claim-escape-soc-last", C3, escape_soc(31, 7, Fr(-1, 256)))
add("c3-claim-baseline-soc-first", C3, base_soc(0, 0, Fr(1, 256)))
add("c3-claim-baseline-soc-last", C3, base_soc(31, 7, Fr(1, 256)))
for k_ in ("min_reduction", "max_reduction", "min_relative_reduction", "max_relative_reduction",
           "box_escape_soc", "box_baseline_soc"):
    add("c3-claim-" + k_, C3, bump(k_, by=Fr(1, 1000)))
add("c3-claim-count", C3, bump("cell_count", to=512))
for b, k_, d_ in ((0, "safe_value", Fr(1, 1000)), (0, "fail_value", Fr(-1, 1000)), (2, "safe_value", Fr(1, 1000)),
                  (5, "safe_value", Fr(-1, 100)), (8, "safe_value", Fr(1, 5)), (9, "fail_value", Fr(-1, 10)),
                  (3, "fail_value", Fr(1, 200))):
    def fn_(c, b=b, k_=k_, d_=d_):
        x = c["brackets"][b]
        x[k_] = str(Fr(x[k_]) + d_)
        s, f = Fr(x["safe_value"]), Fr(x["fail_value"])
        x["rel_width"] = str(abs(f - s) / (max(s, f) - (21 if x["param"] == "m" else 0)))
    add("c2-shift-b%d-%s" % (b, k_), C2, fn_)
add("c2-width-claim", C2, bump("brackets", 1, "rel_width", to="1/100000"))
add("c2-zfail-claim", C2, bump("brackets", 1, "z_fail", by=5))
add("c2-nominal", C2, bump("nominal", "m", to="24"))
add("c2-vrs-exclusion-sink", C2, bump("vrs_exclusion", "sink", to="2"))
add("c2-vrs-exclusion-inflow", C2, bump("vrs_exclusion", "vh2_opposite", by=1))
add("c1-surplus-claim", C1, bump("textbook", "surplus", by=1))
add("c1-textbook-power", C1, bump("textbook", "power", by=-100))
add("c1-textbook-energy", C1, bump("textbook", "soc_end", by=Fr(1, 50)))
add("c1-hover-inflow", C1, bump("textbook", "vh", by=-1))
add("c1-mission-soc", C1, bump("s0", by=Fr(1, 50)))
add("c1-mission-R", C1, bump("box", "R", to=["1/10", "1/10"]))
add("c1-zfail", C1, bump("z_fail", by=20))
add("c1-prefix-stops-before-pnr", C1, bump("prefix_steps", to=50))
for k_, d_ in (("F", 5), ("P_aero_floor", 50), ("P_elec_floor", 50), ("R_ceiling", Fr(-1, 200)),
               ("R_max_power_transfer", Fr(1, 100)), ("Voc_floor", 1), ("soc_floor", Fr(1, 50)),
               ("R_controller", Fr(1, 100)), ("R_baseline_fails", Fr(-1, 100)), ("soc_controller", Fr(-1, 20)),
               ("R_ratio", Fr(1, 20)), ("R_ratio_baseline", Fr(-1, 20)), ("soc_gap", Fr(-1, 50)), ("Vr", 3),
               ("u", -1), ("hover_lower", Fr(1, 10)), ("hover_upper", Fr(-1, 10)), ("hover_gam", Fr(1, 20)),
               ("s0", Fr(1, 10)), ("R", Fr(-1, 100))):
    add("c4-" + k_, C4, bump(k_, by=d_))
add("c4-dual-cone", C4, bump("x", 2, by=-2))
add("c4-tangent-below-u", C4, bump("x", 2, to="1/2"))
add("c4-hover-dual-cone", C4, bump("hover_dual", 2, by=Fr(-1, 4)))
add("c4-hover-root", C4, bump("hover_roots", 0, by=Fr(-1, 10)))
add("c4-foreign-cert2", C4, bump("cert2_sha256", to="0" * 64))
add("c4-foreign-cert3", C4, bump("cert3_sha256", to="0" * 64))
add("c4-overclaim-box", C4, bump("R_ratio_box", by=Fr(1, 100)))
add("c4-oblique-unsupported", C4, bump("x", 2, to="5"))

# ---- G. format and digests
add("fmt-bare-number", C1, bump("s0", to=1))
add("fmt-unreduced", C1, bump("s0", to="6/16"))
add("fmt-decimal-string", C4, bump("m", to="25.0"))
add("fmt-extra-key", C3, bump("note", to="trust me"))
add("fmt-wrong-kind", C2, bump("cert", to="escape_envelope"))
add("fmt-short-witness", C1, drop("escape", "w", -1))
add("fmt-short-bus", C3, drop("blocks", 0, "cells", 0, "eV", -1))
for name in (C1, C2, C3, C4):
    add("digest-flip-" + name[:5], name, bump("sha256", to="f" * 64), False)
    add("digest-stale-" + name[:5], name, bump("spec", "g", to="49/5"), False)


# ---- H. physics-mutant generators: the engine itself is faulted, witnesses are regenerated
def engine_mutant(patch, idx=(0, 0, 1)):
    """Rebuild one certificate 3 block with a faulted engine and splice it in."""
    def fn(c):
        e = load_module("aero_engine")
        patch(e)
        try:
            b = e.block_job(idx)
        except e.EngineError as x:
            raise RuntimeError("physics mutant could not be built: %s" % x)
        pos = [tuple(x["idx"]) for x in c["blocks"]].index(idx)
        if b == c["blocks"][pos]:
            raise RuntimeError("equivalent physics mutant")
        c["blocks"][pos] = b
        reclaim(c)
    return fn


def p_spec(k, v):
    def patch(e):
        e.SPEC[k] = Fr(v)
        e.G, e.TWO_A, e.EFF = e.SPEC["g"], 2 * e.SPEC["A"], e.SPEC["FM"] * e.SPEC["eta"]
    return patch


def p_wrap(attr, make):
    def patch(e):
        setattr(e, attr, make(getattr(e, attr)))
    return patch


def p_swap_sqrt(e):
    """Reverse force rounding locally. The bus still uses the original roots."""
    step, floor = e.power_step, e.sqrt_dn

    def reversed_norm(*args):
        old = e.sqrt_up
        try:
            e.sqrt_up = floor
            e.sqrt_dn = lambda x, bits=e.WB: floor(x, bits) + Fr(1, 1 << bits)
            return step(*args)
        finally:
            e.sqrt_dn, e.sqrt_up = floor, old
    e.power_step = reversed_norm


def p_corner(key, pick, upper):
    def make(f):
        def g(name, fine, box, up_):
            if up_ is upper:
                box = dict(box, **{key: (box[key][pick],) * 2})
            return f(name, fine, box, up_)
        return g
    return p_wrap("power_trace", make)


def p_equal_split(f):
    return lambda gam: (Fr(1, 5), Fr(1, 5), Fr(1, 5)) if gam > 0 else f(gam)


def p_locked_five(f):
    return lambda gam: (Fr(1, 5), Fr(1, 5), Fr(1, 5)) if gam == 0 else f(gam)


def p_box_R(which, pick):
    def make(f):
        def g(tr, box, *a):
            return f(tr, dict(box, R=(box["R"][pick],) * 2), *a)
        return g
    return p_wrap(which, make)


PHYS = [("no-IR-sag", p_wrap("run_safe", lambda f: lambda tr, b, s: f(tr, dict(b, R=(Fr(0),) * 2), s))),
        ("no-profile-power", p_spec("FM", 1)),
        ("aux-power-dropped", p_spec("Paux", 0)), ("brownout-lowered", p_spec("Vmin", 30)),
        ("capacity-doubled", p_spec("Q", 144000)), ("disk-area-up", p_spec("A", Fr(1, 2))),
        ("gravity-low", p_spec("g", Fr(48, 5))), ("figure-of-merit-up", p_spec("FM", Fr(3, 4))),
        ("no-parasite-drag", p_spec("Sx", 0)), ("gust-fades-early", p_spec("zr", 120)),
        ("norm-bracket-flipped", p_swap_sqrt),
        ("inflow-direction-flipped", p_wrap("lam_bound", lambda f: lambda a, b, y, u: f(a, b, y * Fr(9, 10) if u else y * Fr(11, 10), u))),
        ("light-corner-only", p_corner("m", 0, True)), ("dense-corner-only", p_corner("rho", 1, True)),
        ("gust-ignored", p_wrap("power_trace", lambda f: lambda n, fi, b, u: f(n, fi, dict(b, W=(Fr(0),) * 2), u))),
        ("heavy-corner-baseline", p_corner("m", 1, False)), ("thin-air-baseline", p_corner("rho", 0, False)),
        ("fresh-pack-escape", p_box_R("run_safe", 0)), ("aged-pack-baseline", p_box_R("run_upper_forced", 1)),
        ("equal-five-rotor-thrust", p_wrap("fractions_of", p_equal_split)),
        ("locked-equal-five", p_wrap("fractions_of", p_locked_five)),
        ("crossing-at-hover", p_spec("dcross", 0)),
        ("voc-optimistic", lambda e: setattr(e, "VOC", ((Fr(37), Fr(30)), (Fr(41), Fr(10)))))]
for nm, pa in PHYS:
    add("physics-" + nm, C3, engine_mutant(pa))


def ceiling_mutant(c):
    """Mass cliff of the relaxed controller is a saturation cliff; ignore T <= kT V^2 there."""
    e = load_module("aero_engine")
    vs, vf, x = Fr(113, 4), Fr(1809, 64), c["brackets"][8]
    out = {}
    for v, up_ in ((vs, True), (vf, False)):
        box = e.pt(v, e.NOM["R"], e.NOM["W"])
        tr = e.power_trace("forward_relaxed", True, box, up_, 3)
        e.SPEC["tau"] = Fr(1) if up_ else Fr(31, 600)
        r = (e.run_safe if up_ else e.run_upper)(tr, box, e.NOM["s"])
        if r is None:
            raise RuntimeError("mutant engine should have accepted")
        out[up_] = (tr, r)
    x["safe"], x["fail"] = e.safe_json(*out[True]), e.fail_json(
        *out[False], e.power_trace("forward_relaxed", True, box, True, 3))
    x["safe_value"], x["fail_value"] = str(vs), str(vf)
    x["rel_width"] = str((vf - vs) / (vf - 21))
    x["z_fail"] = str(out[False][0][out[False][1]["fail"]]["st"][4])


add("physics-ceiling-ignored", C2, ceiling_mutant)


def early_failure(c):
    """Declare collapse while the descent is still feasible."""
    f, n = c["failure"], 150
    f["upper"] = f["upper"][:n + 1]
    f["w"], f["V"], f["s"] = f["w"][:n + 1], f["V"][:n], f["s"][:n]
    steps_, _ = V.read_sched(c["sched_baseline"], "baseline")
    c["z_fail"] = str(steps_[n][4])
    c["pnr"]["step"], c["pnr"]["z"] = 149, str(steps_[149][5])


def early_pnr(c):
    steps_, _ = V.read_sched(c["sched_baseline"], "baseline")
    c["pnr"]["step"] -= 9
    c["pnr"]["z"] = str(steps_[c["pnr"]["step"]][5])


def cell_rebuild(which):
    """Honest witnesses at a dishonest SoC: baseline that is not dead, or escape above baseline."""
    def fn(c):
        e = load_module("aero_engine")
        b = c["blocks"][0]
        x = b["cells"][0]
        box = {"m": (e.M_EDGES[0], e.M_EDGES[1]), "R": (e.R_EDGES[0], e.R_EDGES[1]),
               "rho": (e.D_EDGES[0], e.D_EDGES[1]), "W": (e.W_EDGES[0], e.W_EDGES[1]), "gust": "any"}
        s = Fr(x["soc_baseline_fails"]) + Fr(1, 64)
        if which == "escape":
            r = e.run_safe(e.power_trace("forward_relaxed", False, box, True), box, s)
            x["soc_escape"], x["eV"], x["es"] = str(s), e.qs(r["V"]), e.qs(r["s"])
        else:
            lo = e.power_trace("baseline", False, box, False)[:len(b["baseline_w"])]
            r = e.run_upper_forced(lo, box, s)
            x["soc_baseline_fails"], x["bV"], x["bs"] = str(s), e.qs(r["V"]), e.qs(r["s"])
        reclaim(c)
    return fn


add("c1-collapse-declared-early", C1, early_failure)
add("c1-pnr-declared-early", C1, early_pnr)
add("c3-baseline-not-actually-dead", C3, cell_rebuild("baseline"))
add("c3-escape-worse-than-baseline", C3, cell_rebuild("escape"))


def unit_controls():
    """Guards that no certificate-level mutant can isolate, driven directly with bad inputs."""
    one = Fr(1)
    st = (one, Fr(0), Fr(0), Fr(9, 100), Fr(50), Fr(49), (one, one), (one, one))
    fall = (one, Fr(0), Fr(10), Fr(0), Fr(50), Fr(49), (one, one), (one, one))
    cases = [("RESERVE", lambda: V.safe_bus([(one, Fr(1), Fr(1))], ["35"], ["9/100"], Fr(0), one, Fr(1, 9))),
             ("SPIN", lambda: V.check_spin(st, Fr(1000))),
             ("FORMAT", lambda: json.loads('{"s0": 0.375}', parse_float=V.no_float)),
             ("FORMAT", lambda: json.loads('{"s0":1,"s0":2}', object_pairs_hook=V.unique)),
             ("FORMAT", lambda: json.loads('{"s0":NaN}', parse_constant=V.no_float)),
             ("DISCRIMINANT", lambda: V.safe_bus([(one, Fr(625), one)], ["34"], ["1"], one, one, one)),
             ("DISCRIMINANT", lambda: V.safe_bus([(one, Fr(626), one)], ["34"], ["1"], one, one, one)),
             ("PHYS", lambda: V.step_state(fall, (Fr(25), Fr(25)), (one, one), (Fr(0), Fr(0)), "any"))]
    hit = []
    for code, fn in cases:
        try:
            fn()
        except V.Reject as r:
            if r.code == code:
                hit.append(code)
    return hit, len(cases)


def vrs_mutant(alpha, beta, s0, sb):
    """Steeper low-speed schedule accepted by an engine whose VRS cone was shrunk."""
    def fn(c):
        e = load_module("aero_engine")
        true_spec = e.spec_json()
        e.SPEC["alpha"], e.SPEC["beta"] = Fr(alpha), Fr(beta)
        vg, sf = Fr(21, 4), Fr(31, 16)
        t3, used = Fr(31, 4), Fr(21, 4) * 3 / 2
        used += (vg + s0) / 2 * t3 + (s0 + sb) * 2 + (sb + sf) / 2 * 3
        gs, (ax, ak) = e.GAMS, (Fr(-13, 12), (sf - sb) / 3)
        sch = [(Fr(3), Fr(0), vg / 3, gs[0], 12), ((120 - used) / vg, Fr(0), Fr(0), gs[0], 12),
               (t3, Fr(0), (s0 - vg) / t3, gs[1], 31), (Fr(4), Fr(-2), (sb - s0) / 4, gs[2], 16),
               (Fr(2), ax, ak, gs[2], 16), (Fr(1), ax, ak, gs[2], 8)]
        box = e.pt(e.NOM["m"], e.NOM["R"], e.NOM["W"])
        tr = [e.power_step(st, box, True) for st in e.steps(sch)]
        if not all(e.vrs_ok(p, box) for p in tr):
            raise RuntimeError("mutant engine should have accepted")
        r = e.run_safe(tr, box, Fr(c["s0"]))
        if r is None:
            raise RuntimeError("mutant must be otherwise safe")
        c["sched_escape"], c["escape"], c["spec"] = e.sched_json(sch), e.safe_json(tr, r), true_spec
    return fn


add("physics-vrs-alpha-doubled", C1, vrs_mutant(1, 1, Fr(3), Fr(3)))
add("physics-vrs-beta-dropped", C1, vrs_mutant(Fr(1, 2), 0, Fr(4), Fr(3)))


def yaw_cheat(c):
    e = load_module("aero_engine")
    e.alloc = lambda gam: list(map(Fr, c["allocation"]["relaxed"]))
    c["allocation"]["locked"] = e.qs(e.alloc(Fr(0)))


def obstruction_cheat(c):
    e = load_module("aero_engine")
    original = e.dual_floor

    def inflated(*args):
        v = original(*args)
        return None if v is None else v + 50
    e.dual_floor = inflated
    # Recompute every dependent headline, including ratios, on the inflated floor.
    c.update(e.cert4(CERTS[C2], CERTS[C3]))


def root_cheat(c):
    e = load_module("aero_engine")
    e.sqrt_up = e.sqrt_dn
    c.update(e.cert4(CERTS[C2], CERTS[C3]))


add("physics-yaw-lock-five", C4, yaw_cheat)
add("physics-inflated-obstruction", C4, obstruction_cheat)
add("physics-hover-roots-floored", C4, root_cheat)


# ------------------------------------------------------------------ runner
def memoise_successes():
    """check_power is a pure function of its arguments.  Only accepted calls are stored, so a
    tampered step is always re-examined; untouched steps are not recomputed per mutant."""
    real, seen = V.check_power, {}

    def cached(st, row, m, rho, W, gust, upper):
        if not isinstance(row, list) or not all(type(x) is str for x in row):
            return real(st, row, m, rho, W, gust, upper)
        key = (st, tuple(row), m, rho, W, gust, upper)
        if key not in seen:
            seen[key] = real(st, row, m, rho, W, gust, upper)
        return seen[key]
    V.check_power = cached

    def memo_bus(fn):
        store = {}

        def g(power, volts, socs, *rest):
            if not all(isinstance(v, list) and all(type(x) is str for x in v) for v in (volts, socs)):
                return fn(power, volts, socs, *rest)
            key = (tuple(power), tuple(volts), tuple(socs)) + rest
            if key not in store:
                store[key] = fn(power, volts, socs, *rest)
            return store[key]
        return g
    V.safe_bus, V.loss_bus = memo_bus(V.safe_bus), memo_bus(V.loss_bus)

    def memo_trace(fn):
        cache = {}

        def g(steps, rows, *params):
            if not isinstance(rows, list) or not all(isinstance(r, list) and
                                                     all(type(x) is str for x in r) for r in rows):
                return fn(steps, rows, *params)
            key = (tuple(steps), tuple(map(tuple, rows)), *params)
            if key not in cache:
                cache[key] = fn(steps, rows, *params)
            return cache[key]
        return g
    V.safe_power, V.loss_power = memo_trace(V.safe_power), memo_trace(V.loss_power)

    def original_only(name, fn):
        # A C4 test may reuse checked, immutable originals. Mutants are deep copies.
        checked = {}

        def g(c):
            if c is not CERTS[name]:
                return fn(c)
            if name not in checked:
                checked[name] = fn(c)
            return checked[name]
        return g
    V.check_c2 = original_only(C2, V.check_c2)
    V.check_c3 = original_only(C3, V.check_c3)


def attempt(name, cert, pinned):
    certs = dict(CERTS)
    certs[name] = cert
    try:
        V.verify_one(name, certs, pinned)
        return "SURVIVED"
    except V.Reject as r:
        return r.code


# Each selected mutant must get through with the indicated checks disabled.
# A fresh verifier instance prevents disabled checks from warming any success cache.
FAULT_PROBES = {
    "c1-healthy-sag": ("BUS",),
    "c1-forged-discriminant": ("DISCRIMINANT",),
    "physics-vrs-alpha-doubled": ("VRS",),
    "physics-vrs-beta-dropped": ("VRS",),
    "physics-yaw-lock-five": ("ALLOC",),
    "physics-hover-roots-floored": ("SQRT",),
    "c3-drop-cell": ("COVERAGE", "CLAIM"),
    "c4-R_max_power_transfer": ("CEILING",),
    "physics-inflated-obstruction": ("FLOOR",),
}


def fault_probe(mid, name, c):
    bad = load_module("verify_aero_certs")
    real = bad.chk
    disabled = FAULT_PROBES[mid]

    def weakened(cond, code, detail=""):
        if code not in disabled:
            real(cond, code, detail)
    # For C4 only the local proof is faulted. Inputs are the previously checked
    # originals and both dependency digests are still tested by check_c4.
    if mid == "physics-inflated-obstruction":
        support = bad.support

        def biased(x, u):
            a, b = support(x, u)
            return a, b + 10 / (bad.RHO_NOM * bad.disk)
        bad.support = biased
    else:
        bad.chk = weakened
    bad.PINS[name] = c["sha256"]
    for pinned in (True, False):
        try:
            if name == C4:
                bad.common(name, c, pinned)
                bad.check_c4(c, CERTS[C2], CERTS[C3])
            else:
                bad.verify_one(name, {name: c}, pinned)
        except bad.Reject:
            return False
    return True


def run(i):
    mid, name, fn, reseal = MUT[i]
    c = copy.deepcopy(CERTS[name])
    try:
        fn(c)
        if reseal:
            body = {k: v for k, v in c.items() if k != "sha256"}
            raw = json.dumps(body, sort_keys=True, separators=(",", ":")).encode("ascii")
            c["sha256"] = hashlib.sha256(raw).hexdigest()
        fingerprint = (name, c["sha256"], V.body_digest(c))
        if fingerprint[1:] == (V.PINS[name],) * 2:
            return mid, name, "NOOP", "NOOP", None, fingerprint
        un = attempt(name, c, False)
        pi = attempt(name, c, True)
        ab = None if mid not in FAULT_PROBES else un in FAULT_PROBES[mid] and fault_probe(mid, name, c)
        return mid, name, un, pi, ab, fingerprint
    except Exception as x:
        return mid, name, "CRASH " + type(x).__name__ + " " + str(x)[:60], "CRASH", None, None


def control(name):
    return attempt(name, CERTS[name], False), attempt(name, CERTS[name], True)


def dependency_controls():
    """Re-seal both ends of the C4 link, even replacing the pins in an isolated copy."""
    hits = 0
    for source, field, attack, expected in (
            (C2, "cert2_sha256", bump("brackets", 0, "safe", "V", 0, by=1), "BUS"),
            (C3, "cert3_sha256", drop("blocks", 0, "cells", 0), "COVERAGE")):
        checker = load_module("verify_aero_certs")
        bundle = dict(CERTS)
        bundle[C4], bundle[source] = copy.deepcopy(CERTS[C4]), copy.deepcopy(CERTS[source])
        attack(bundle[source])
        bundle[C4][field] = bundle[source]["sha256"] = checker.body_digest(bundle[source])
        bundle[C4]["sha256"] = checker.body_digest(bundle[C4])
        for n in (source, C4):
            checker.PINS[n] = bundle[n]["sha256"]
        for pinned in (True, False):
            try:
                checker.verify_one(C4, bundle, pinned)
            except checker.Reject as r:
                hits += r.code == expected
    return hits


def main():
    ids = [m[0] for m in MUT]
    if len(set(ids)) != len(ids):
        print("FAIL duplicate mutation ids")
        return 1
    procs = min(12, os.cpu_count() or 1)
    memoise_successes()
    ctl = [control(n) for n in V.FILES]      # also fills the step cache inherited by the workers
    with multiprocessing.get_context("fork").Pool(procs) as pool:
        res = pool.map(run, range(len(MUT)), 1)
    bad = 0
    for name, r in zip(V.FILES, ctl):
        ok = r == ("SURVIVED", "SURVIVED")
        bad += not ok
        print("control", name, "accepted in both modes" if ok else "FAILED %s %s" % r)
    codes, probes, distinct = {}, set(), set()
    ku = kp = 0
    for (mid, name, un, pi, ab, fingerprint), (_, _, _, reseal) in zip(res, MUT):
        semantic = un not in ("SURVIVED", "NOOP") and not un.startswith("CRASH") and (not reseal or un not in ("DIGEST", "PIN"))
        pinned_ok = pi not in ("SURVIVED", "NOOP", "CRASH")
        ku += semantic
        kp += pinned_ok
        codes[un] = codes.get(un, 0) + 1
        if ab is True:
            probes.add(mid)
        if "-v" in sys.argv or not (semantic and pinned_ok) or fingerprint in distinct or ab is False:
            print("%-44s unpinned=%s pinned=%s fault=%s" % (mid, un, pi, ab))
        distinct.add(fingerprint)
        bad += not (semantic and pinned_ok)
    print("mutations", len(MUT), "unpinned kills", ku, "pinned kills", kp)
    print("kill codes", " ".join("%s=%d" % x for x in sorted(codes.items())))
    print("distinct payloads", len(distinct), "re-signed", sum(m[3] for m in MUT),
          "engine faults", sum(m[0].startswith("physics-") for m in MUT))
    print("verifier fault probes", len(probes), "of", len(FAULT_PROBES), "both modes")
    hit, n_unit = unit_controls()
    print("direct guard controls", len(hit), "of", n_unit)
    deps = dependency_controls()
    print("re-signed dependency controls", deps, "of 4")
    with open(os.path.join(HERE, "verify_aero_certs.py"), encoding="ascii") as fh:
        declared = set(re.findall(r', "([A-Z_]{3,})"[,)]', fh.read()))
    missed = sorted(declared - set(codes) - set(hit) - {"PIN"})
    print("verifier reject codes", len(declared), "never exercised:", " ".join(missed) or "none")
    if (bad or missed or deps != 4 or len(hit) != n_unit or len(distinct) != len(MUT)
            or probes != set(FAULT_PROBES) or len(MUT) < 150):
        print("FAIL")
        return 1
    print("ALL MUTANTS KILLED IN BOTH MODES")
    return 0


if __name__ == "__main__":
    sys.exit(main())
