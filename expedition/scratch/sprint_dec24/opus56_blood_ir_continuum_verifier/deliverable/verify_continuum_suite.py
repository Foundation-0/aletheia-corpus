"""Benchmarks, false controls, forgery and tamper tests for blood-continuum-ai.

Run:  PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_continuum_suite.py
Writes certificates/*.json next to this file and prints a deterministic report. Exit 0 = all as expected.
"""
import copy
import json
import os
import random
import sys
from fractions import Fraction as Q
from itertools import count

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)                                  # -I drops the script directory from sys.path

import check_certificate                                   # noqa: E402
from abstract_domains import (Config, Dom, Solver, analyze, bound, eval_block, eval_slopes,  # noqa: E402
                              iv_inv, iv_join, iv_leq, round_out)
from blood_continuum_ir import (Block, IRInvalid, ProofInvalid, Program, inverse,  # noqa: E402
                                identity, rational, run_block, step, verify_structure)

CERTS = os.path.join(HERE, "certificates")


def q(*v): return [str(Q(x)) for x in v]
def mat(*rows): return [q(*r) for r in rows]
EYE2 = mat((1, 0), (0, 1))


def rng(reg, lo="-inf", hi="inf", block="loop", strict=False):
    return {"type": "range", "block": block, "reg": reg, "lo": str(lo), "hi": str(hi), "strict": strict}


def slope(reg, lo="-inf", hi="inf", param=0, block="loop", strict=False):
    return {**rng(reg, lo, hi, block, strict), "type": "slope", "param": param}


def quad(P, block="loop", **kw):
    return {"type": "quad", "block": block, "P": P,
            **{k: (str(Q(v)) if not isinstance(v, list) else v) for k, v in kw.items()}}


def nagumo(block="loop"): return {"type": "nagumo", "block": block}


def simple(name, kind, pre, body, needs=(), names=None):
    """One block: `body(blk, *regs)` returns the next state (map) or the derivative (flow)."""
    n = len(pre)
    blk = Block("loop", names or ["x", "y", "z"][:n], loop="loop" if kind == "map" else None)
    out = body(blk, *blk.regs())
    out = out if isinstance(out, (list, tuple)) else [out]
    blk.jump("loop", *out) if kind == "map" else blk.ret(*out)
    return Program(name, kind, pre, [blk], needs)


# ---------------------------------------------------------------- true theorems
def golden(k=1, pre=None, name="golden_cf"):
    def body(b, x):
        return b.name("next", k + 1 / x)
    return simple(name, "map", pre or [Q(2)], body, ["div"])


def golden_angle():
    return simple("golden_angle", "map", [(0, 1)], lambda b, u: b.name("next", 4 / b.name("den", 6 - u)), ["div"])


def ifs(shift=1):
    """Angle children f_i(x) = (x + e_i)/2 on the simplex, chosen nondeterministically."""
    b = Block("loop", ["x", "y", "z"], loop="loop")
    x, y, z = b.regs()
    b.name("sum", x + y + z)
    half = [b.name(n, r * Q(1, 2)) for n, r in (("hx", x), ("hy", y), ("hz", z))]
    e = b.lift(Q(shift, 2))
    b.choice(*[["loop", *[h + e if i == j else h for j, h in enumerate(half)]] for i in range(3)])
    start = [Q(1, 2), Q(1, 4), Q(1, 4)]
    return Program("sierpinski_ifs", "map", start, [b], ["nondet"])


IFS_W = [[Q(1), Q(0), Q(0)], [Q(0), Q(1), Q(0)], [Q(1), Q(1), Q(1)]]


def heptagon():
    """One period of the word f1 f2 f3; the fixed point is the heptagonal triangle (4, 2, 1)/7."""
    def body(b, x, y, z):
        s = [x, y, z]
        for i in (2, 1, 0):
            s = [(r + 1) * Q(1, 2) if i == j else r * Q(1, 2) for j, r in enumerate(s)]
        return s
    return simple("heptagon_cycle", "map", [(0, 1)] * 3, body)


def kleetope():
    """r = (3/5)^k, R_opp/R_adj = (6 S + 4)/(5 S + 3) with S = 1/r."""
    def body(b, r):
        top, den = 6 + 4 * r, b.name("den", 5 + 3 * r)
        b.name("above", 5 * top - 6 * den)                 # ratio >= 6/5 iff above >= 0 (den > 0)
        b.name("below", 5 * den - 4 * top)                 # ratio <= 5/4 iff below >= 0
        b.name("ratio", top / den)
        return r * Q(3, 5)
    return simple("kleetope_ratio", "map", [Q(1)], body, ["div"], ["r"])


def kleetope_unbounded():
    def body(b, s):
        b.name("excess", Q(2, 5) / (5 * s + 3))
        return s * Q(5, 3)
    return simple("kleetope_unbounded", "map", [Q(1)], body, ["div"], ["s"])


def count_min():
    return simple("count_min", "map", [Q(1, 8)], lambda b, m: m * Q(1, 6) + Q(1, 18), (), ["m"])


def cubic_descent():
    return simple("cubic_descent", "map", [(-1, 1)], lambda b, x: b.name("next", x - (x * x * x + x) * Q(1, 4)))


def grad_flow_map():
    """Explicit Euler, step 1/8, for grad of (x^2 + y^2)/2 + ((x - y)/2)^4."""
    def body(b, x, y):
        w = (x - y) * Q(1, 2)
        c = 2 * (w * w * w)
        return x - Q(1, 8) * (x + c), y - Q(1, 8) * (y - c)
    return simple("gradient_flow_map", "map", [(-1, 1)] * 2, body)


def grad_flow_ode():
    def body(b, x, y):
        w = (x - y) * Q(1, 2)
        c = 2 * (w * w * w)
        return -(x + c), -(y - c)
    return simple("gradient_flow_ode", "flow", [(-1, 1)] * 2, body)


def oscillator(c=Q(3, 2), h=Q(1, 2), name="damped_oscillator", pre=1):
    return simple(name, "map", [(-pre, pre)] * 2, lambda b, x, v: (x + h * v, v - h * (x + c * v)), (), ["x", "v"])


OSC_W = [[Q(1), Q(5, 4)], [Q(4, 3), Q(0)]]


def pendulum(damp=1):
    """x' = v, v' = -sin x - c v. sin x = x (1 - x^2/6 + t x^4/120) for some t in [0, 1], every real x."""
    def body(b, x, v):
        sq = x * x
        s = 1 - sq * (Q(1, 6) - b.input(0, 1) * (sq * Q(1, 120)))
        return v, -(x * b.name("sinc", s)) - damp * v
    return simple("damped_pendulum", "flow", [(-2, 2), (Q(-11, 5), Q(11, 5))], body, ["nondet"], ["x", "v"])


def van_der_pol(sign=-1, name="van_der_pol_reversed"):
    """sign=-1: x' = v, v' = -x - (1 - x^2) v (time-reversed van der Pol, stable origin)."""
    return simple(name, "flow", [(Q(-3, 4), Q(3, 4))] * 2,
                  lambda b, x, v: (v, sign * ((1 - x * x) * v) - x), (), ["x", "v"])


def lotka_logistic():
    return simple("lotka_volterra_logistic", "flow", [(Q(4, 5), Q(6, 5))] * 2,
                  lambda b, x, y: (x * (2 - x - y), y * (x - 1)))


def lotka_competition():
    return simple("lotka_volterra_competition", "flow", [(Q(1, 2), Q(3, 2))] * 2,
                  lambda b, x, y: (x * b.name("growth", 3 - 2 * x - y), y * (3 - x - 2 * y)))


def horizon():
    """d = r/r_s - 1. Lapse squared N2 = 1 - r_s/r = d/(1 + d); ingoing null ray dr/dt = -N2."""
    def body(b, d):
        den = b.name("den", 1 + d)
        b.name("N2_over_d", 1 / den)                       # N2 = d * N2_over_d
        return -b.name("N2", 1 - 1 / den)                  # = d / (1 + d)
    return simple("horizon_clock_rate", "flow", [(0, 1)], body, ["div"], ["d"])


def thermostat(gain=1, pre=Q(0), strict=False, name="thermostat"):
    """Guarded loop: heat below 1, always decay by 3/4; overheating above 2 (from 2 on if strict) traps."""
    a, hot, cold, t = Block("loop", ["x"], "loop"), Block("hot", ["x"], "loop"), Block("cool", ["x"], "loop"), Block("trap", ["x"])
    x, = a.regs()
    a.branch(x.lt(2) if strict else x.le(2), ["cool", x], ["trap", x])
    x, = cold.regs()
    cold.branch(x.le(1), ["hot", x], ["loop", x * Q(3, 4)])
    x, = hot.regs()
    hot.jump("loop", x * Q(3, 4) + gain)
    t.trap()
    return Program(name, "map", [pre], [a, cold, hot, t])


PEND_P, VDP_P = mat((Q(7, 6), Q(1, 2)), (Q(1, 2), 1)), mat((Q(19, 16), Q(1, 4)), (Q(1, 4), 1))
LV_P, OSC_P = mat((1, Q(1, 4)), (Q(1, 4), Q(5, 4))), mat((Q(43, 11), Q(18, 11)), (Q(18, 11), Q(28, 11)))
O2 = q(0, 0)


def theorems():
    s8, s12 = Config(split={"loop": [8, 8]}), Config(split={"loop": [12, 12]})
    return [
        ("T01", golden(), [rng("next", "3/2", 2), slope("next", "-4/9", "-1/4"), quad(mat((1,)), kappa=Q(16, 81))],
         None, "x -> 1+1/x traps [3/2,2], contracts V by 16/81"),
        ("T02", golden(2, name="silver_cf"), [rng("next", 2, "5/2"), quad(mat((1,)), kappa=Q(1, 16))],
         None, "x -> 2+1/x traps [2,5/2], contracts V by 1/16"),
        ("T03", golden_angle(), [rng("den", 5, 6, strict=False), slope("next", 0, strict=True), quad(mat((1,)), kappa=Q(16, 625))],
         None, "u^2-6u+4=0 has one root in [0,1]; u -> 4/(6-u) contracts to it"),
        ("T04", ifs(), [rng("sum", 1, 1), rng("x", 0, 1), rng("y", 0, 1), quad(mat((1, 0, 0), (0, 1, 0), (0, 0, 1)), kappa=Q(1, 4))],
         Config(basis={"loop": IFS_W}, thresholds=(0, 1)), "angle IFS keeps x+y+z=1 on every word, contracts V by 1/4"),
        ("T05", heptagon(), [quad(mat((1, 0, 0), (0, 1, 0), (0, 0, 1)), at=q(Q(4, 7), Q(2, 7), Q(1, 7)), gamma=Q(63, 64))],
         None, "period-3 word decays to (4,2,1)/7 with dV = -(63/64)|e|^2"),
        ("T06", kleetope(), [rng("den", 5, 8), rng("above", 0, 2), rng("below", 0, 1), slope("ratio", 0, strict=True)],
         Config(thresholds=(0,), split={"loop": [4]}), "R_opp/R_adj stays in [6/5,5/4], strictly increasing in r"),
        ("T07", kleetope_unbounded(), [rng("s", 1), rng("excess", 0, "1/20")],
         None, "same recurrence with S unbounded above (widening to +inf)"),
        ("T08", count_min(), [rng("m", "1/18", "1/8"), quad(mat((1,)), at=q(Q(1, 15)), gamma=Q(35, 36))],
         Config(thresholds=(0,), narrow=1), "E[min] recurrence tends to 1/15 with dV = -(35/36)e^2"),
        ("T09", cubic_descent(), [rng("next", "-3/4", "3/4"), quad(mat((1,)), at=q(0), gamma=Q(7, 16))],
         Config(split={"loop": [4]}), "x - (x^3+x)/4 traps [-1,1], dV <= -(7/16)x^2"),
        ("T10", grad_flow_map(), [quad(EYE2, kappa=Q(5, 6)), quad(EYE2, at=O2, gamma=Q(1, 6))],
         s12, "Euler step of a convex quartic gradient flow: traps, contracts V by 5/6"),
        ("T11", grad_flow_ode(), [nagumo(), quad(EYE2, gamma=Q(3, 2))],
         s12, "the continuous-time flow itself: box invariant, d|e|^2/dt <= -(3/2)|e|^2"),
        ("T12", oscillator(), [rng("x", "-9/4", "9/4"), quad(OSC_P, at=O2, gamma=1)],
         Config(basis={"loop": OSC_W}, thresholds=(-2, 2, -3, 3)), "damped oscillator: orbit bounded, dV = -|e|^2 exactly"),
        ("T13", pendulum(), [rng("sinc", "1/3", 1), quad(PEND_P, at=O2, gamma=Q(1, 20), level=Q(18, 5))],
         Config(split={"loop": [16, 1]}), "pendulum with true sine: dV/dt <= -|e|^2/20, basin {V<=18/5}"),
        ("T14", van_der_pol(), [quad(VDP_P, at=O2, gamma=Q(1, 10), level=Q(1, 2))],
         s8, "van der Pol (reversed time): dV/dt <= -|e|^2/10, basin {V<=1/2}"),
        ("T15", lotka_logistic(), [quad(LV_P, at=q(1, 1), gamma=Q(1, 20), level=Q(7, 200))],
         s8, "predator-prey with logistic prey: equilibrium (1,1) attracts {V<=7/200}"),
        ("T16", lotka_competition(), [nagumo(), quad(EYE2, at=q(1, 1), gamma=Q(4, 5))],
         s8, "competition: [1/2,3/2]^2 invariant and attracted to (1,1)"),
        ("T17", horizon(), [rng("den", 1, 2), rng("N2", 0, "1/2"), rng("N2_over_d", "1/2", 1), slope("N2", "1/4", 1),
                            nagumo(), quad(mat((1,)), at=q(0), gamma=1)],
         Config(split={"loop": [4]}), "lapse^2 in [d/2,d], strictly increasing, no singular denominator"),
        ("T18", thermostat(), [rng("x", 0, "7/4")], None, "guarded loop stays in [0,7/4]; overheating trap unreachable"),
    ]


# ---------------------------------------------------------------- false claims, each with an exact refutation
def controls():
    """(id, program, claims, config, why, witness). A witness is (kind, data) checked by `refute`."""
    one = mat((1,))
    tiny = 1 + Q(1, 2 ** 60)
    return [
        ("F01", simple("unstable_map", "map", [(-1, 1)], lambda b, x: x * Q(3, 2)), [rng("x", -1, 1)], None,
         "unstable map", ("orbit", [1], 1)),
        ("F02", simple("escaping_orbit", "map", [Q(0)], lambda b, x: x * x + 1), [rng("x", 0, 100)], None,
         "escaping orbit", ("orbit", [0], 6)),
        ("F03", simple("pole", "map", [(-1, 1)], lambda b, x: 1 / x, ["div"]), [], None,
         "division by zero", ("orbit", [0], 1)),
        ("F04", simple("hidden_pole", "map", [(0, 3)], lambda b, x: x + 1 / (x * x - 2 * x + 1) * 0, ["div"]), [], None,
         "double-root pole at x=1", ("orbit", [1], 1)),
        ("F05", golden(pre=[(Q(3, 2), 2)]), [quad(one, kappa=Q(1, 10))], None,
         "over-claimed contraction constant", ("pair", [Q(3, 2)], [Q(8, 5)])),
        ("F06", pendulum(), [quad(PEND_P, at=O2, gamma=2)], Config(split={"loop": [16, 1]}),
         "over-claimed dissipation rate", ("pair", [0, 1], [0, 0])),
        ("F07", pendulum(0), [quad(PEND_P, at=O2, gamma=Q(1, 20))], Config(split={"loop": [16, 1]}),
         "undamped pendulum claimed dissipative", ("pair", [0, 1], [0, 0])),
        ("F08", oscillator(0, Q(1, 4), "undamped_euler"), [rng("x", -8, 8)], Config(thresholds=(-8, 8)),
         "Euler steps of an undamped oscillator claimed bounded", ("orbit", [1, 1], 100)),
        ("F09", van_der_pol(1, "van_der_pol_forward"), [quad(VDP_P, at=O2, gamma=Q(1, 10))], Config(split={"loop": [8, 8]}),
         "forward van der Pol origin claimed attracting", ("pair", [0, Q(1, 10)], [0, 0])),
        ("F10", horizon(), [rng("N2", "1/10")], Config(split={"loop": [4]}),
         "clock rate claimed bounded away from 0 at the horizon", ("orbit", [0], 1)),
        ("F11", lotka_competition(), [quad(EYE2, at=q(1, Q(11, 10)), gamma=Q(1, 2))], Config(split={"loop": [8, 8]}),
         "wrong equilibrium", ("fixed", [1, Q(11, 10)])),
        ("F12", simple("slow_leak", "map", [(-1, 1)], lambda b, x: x * tiny), [rng("x", -1, 1)], None,
         "growth rate 1+2^-60, invisible to floats", ("orbit", [1], 1)),
        ("F13", ifs(2), [rng("sum", 1, 1)], Config(basis={"loop": IFS_W}, thresholds=(0, 1)),
         "IFS with wrong shift claimed to keep the angle sum", ("orbit", [Q(1, 2), Q(1, 4), Q(1, 4)], 1)),
        ("F14", thermostat(2), [], None, "overheating trap claimed unreachable", ("orbit", [0], 20)),
        ("F15", lotka_competition(), [slope("growth", 0, strict=True)], None,
         "wrong monotonicity sign", ("slope", [Q(1, 2), 1], Q(1, 2))),
        ("F16", simple("nagumo_leak", "flow", [(-1, 1)] * 2, lambda b, x, y: (y, -x)),
         [nagumo(), rng("x", -1, 1), rng("y", -1, 1)], None,
         "rotation claimed to keep a square invariant", ("face", [1, Q(1, 2)])),
        ("F17", thermostat(pre=(0, 2), strict=True, name="guard_at_equality"), [], None,
         "trap at x = 2 reached exactly on the guard", ("orbit", [2], 1)),
        ("F18", simple("pole_at_endpoint", "map", [(0, 1)], lambda b, x: x + 0 * (1 / x), ["div"]), [], None,
         "pole exactly at the end of the box", ("orbit", [0], 1)),
        ("F19", simple("noisy_map", "map", [(-2, 2)], lambda b, x: x * Q(1, 2) + b.input(-1, 1), ["nondet"]),
         [quad(one, kappa=Q(1, 2))], None, "contraction claimed although the two copies get different inputs",
         ("pair", [0], [0], [1], [-1])),
        ("F20", golden(), [rng("next", "3/2", 2, strict=True)], None,
         "strict bound claimed at a value that is attained", ("orbit", [2], 1)),
        ("F21", simple("reciprocal_dip", "map", [(1, 2)], lambda b, x: x + 0 * b.name("dip", 1 / x + x * Q(1, 2)), ["div"]),
         [rng("dip", "29/20")], None, "both ends of the box give 3/2 but the interior dips to sqrt 2", ("orbit", [Q(7, 5)], 1)),
    ]


def structural_controls():
    undeclared = golden()
    undeclared.needs = []
    twice = golden()
    twice.blocks[0].insts.append(list(twice.blocks[0].insts[-1]))
    undef = golden()
    undef.blocks[0].insts[0:0] = [["bad", "add", "x", "ghost"]]
    indefinite, undeclared_loop = golden(), golden()
    undeclared_loop.blocks[0].loop = None
    return [("S01", undeclared, [], "undeclared div effect"), ("S02", twice, [], "register assigned twice"),
            ("S03", undef, [], "undefined operand"),
            ("S04", indefinite, [quad(mat((-1,)), kappa=0)], "Lyapunov form not positive definite"),
            ("S05", indefinite, [quad(mat((1,)), kappa=1)], "claim with no strict decrease"),
            ("S06", undeclared_loop, [], "back edge outside a loop region")]


def transfer_guards():
    """Check individual operations before a fault can disrupt worklist convergence."""
    point = (Q(-1, 97), Q(1, 97))
    yield "outward rounding", iv_leq(point, round_out(point, 5))
    yield "join contains both arguments", iv_join((0, 1), (-1, 2)) == (-1, 2)
    s = Solver(thermostat(), Config())
    yield "widening contains the new image", iv_leq((0, 2), s.widen([(0, 1)], [(0, 2)])[0])
    yield "guard excludes equality on the else edge", [t for t, _ in s.out_edges("loop", [(Q(2), Q(2))])] == ["cool"]
    try:
        iv_inv((Q(0), Q(1)), Q(1))
    except ProofInvalid:
        yield "endpoint pole refused before division", True
    except ZeroDivisionError:
        yield "endpoint pole refused before division", False
    else:
        yield "endpoint pole refused before division", False
    for sid, prog, _, why in structural_controls():
        if sid in ("S04", "S05"):
            continue  # numerical claims, exercised by analyze
        try:
            verify_structure(prog)
        except IRInvalid:
            yield why, True
        else:
            yield why, False


def solver_guards():
    """Direct tests of the solver's own safety net: (label, held)."""
    s = Solver(thermostat(pre=(0, 2)), Config())           # x <= 2 with equality attained: a true boundary case
    s.solve()
    edge = check_certificate.verdict(json.dumps(s.certificate([rng("x", 0, 2)])))[0] and s.state["trap"] is None
    s = Solver(golden(), Config())
    s.state = {"loop": [(Q(3, 2), Q(7, 4))]}
    try:
        s.check_post_fixpoint()
        caught = False
    except ProofInvalid:
        caught = True
    s = Solver(golden(), Config())
    s.solve()
    before, honest, calls = dict(s.state), s.f_sharp, count()
    s.f_sharp = lambda: {"loop": [(Q(2), Q(2))]} if next(calls) == 0 else honest()
    restored = not s.narrow_once() and s.state == before   # a wrong image must not survive narrowing
    results = [("guard boundary attained but trap unreachable", edge), ("non-inductive state refused", caught),
               ("bad narrowing step rolled back", restored)]
    for split in ([0], [-1], [True], [], [1, 1]):
        for domain in ("affine", "interval"):
            outcome = analyze(golden(pre=[(-1, 1)]), [rng("x", 42, 42)], Config(split={"loop": split}), domain)
            results.append((f"{domain} refuses split {split}", not outcome[0] and outcome[1] == "bad cell cover"))
    bad = golden()
    bad.blocks[0].term = ["halt"]
    noisy = golden()
    noisy.blocks[0].input(3, 1)
    noisy.needs.append("nondet")
    for label, p, cs in [
            ("inverted precondition", golden(pre=[(2, 1)]), []), ("unknown terminator", bad, []),
            ("empty input", noisy, []), ("negative slope index", golden(), [slope("next", -1, 0, param=-1)]),
            ("flow with kappa", horizon(), [quad([["1"]], at=q(0), gamma=1, kappa=0)]),
            ("level without centre", golden(), [quad([["1"]], kappa=Q(1, 2), level=1)]),
            ("float bound", golden(), [dict(rng("x"), hi=2.0)])]:
        ok, why, _, _ = analyze(p, cs)
        results.append((f"refused {label}", not ok and (bool(cs) or why.startswith("structural:"))))
    for label, fn in [("float constant", lambda: Dom().const(0.1)), ("float span", lambda: Dom().span(0.1, 1)),
                      ("foreign register", lambda: Block("a", ["x"]).regs()[0] + Block("b", ["x"]).regs()[0])]:
        try:
            fn()
        except IRInvalid:
            results.append((f"refused {label}", True))
        else:
            results.append((f"refused {label}", False))
    mid, terms = Dom().span(0, 1)[1]
    results.append(("integer span stays rational", type(mid) is Q and type(terms[1]) is Q))
    form = check_certificate.var(0, 1, count(1))[2]
    results.append(("checker integer span stays rational", all(type(c) is Q for c in form.values())))
    results.append(("out-of-domain pair refused", not refute(golden(), [quad([["1"]], kappa="1/10")],
                                                              ("pair", [2], [1]))))
    return results


def qform(P, e): return sum(Q(P[i][j]) * a * b for i, a in enumerate(e) for j, b in enumerate(e))


def refute(prog, claims, witness):
    """True iff the witness shows, in exact arithmetic, that the program or one claim is false."""
    kind, data = witness[0], witness[1:]
    first = prog.blocks[0]
    def member(point):
        if len(point) != len(first.params):
            return False
        return all(lo <= sum(a * rational(b) for a, b in zip(row, point)) <= hi
                   for row, (lo, hi) in zip(inverse(prog.pre_basis), prog.pre_box))
    if not member(data[0]):
        return False
    if kind == "orbit":
        bid, x = first.id, [Q(v) for v in data[0]]
        for _ in range(data[1] + 1):
            blk = prog.by_id[bid]
            try:
                env = run_block(blk, x)
                hit = [c for c in claims if c["type"] == "range" and c["block"] == bid
                       and not (bound(c["lo"]) < env[c["reg"]] < bound(c["hi"]) if c["strict"]
                                else bound(c["lo"]) <= env[c["reg"]] <= bound(c["hi"]))]
                if hit:
                    return True
                bid, x = step(blk, env, 0)
            except (ZeroDivisionError, ProofInvalid):
                return True
            if bid is None:
                return False
        return False
    if not claims or claims[0]["block"] != first.id:
        return False
    c, x = claims[0], [rational(v) for v in data[0]]
    if kind == "slope":                                    # deterministic polynomial on the whole segment
        if c["type"] != "slope" or prog.needs or not data[1]:
            return False
        y = x.copy()
        y[c["param"]] += rational(data[1])
        if not member(y):
            return False
        reg = c["reg"]
        secant = (run_block(first, y)[reg] - run_block(first, x)[reg]) / data[1]
        lo, hi = bound(c["lo"]), bound(c["hi"])
        return not (lo < secant < hi if c["strict"] else lo <= secant <= hi)
    if kind == "face":
        return (prog.kind == "flow" and c["type"] == "nagumo" and prog.pre_basis == identity(len(x))
                and all(rng(name, lo, hi, first.id) in claims for (name, _), (lo, hi) in zip(first.params, prog.pre_box))
                and x[0] == prog.pre_box[0][1] and step(first, run_block(first, x))[1][0] > 0)
    if c["type"] != "quad" or kind not in ("pair", "fixed"):
        return False
    feeds = data[2:] or ((), ())
    fx = step(first, run_block(first, x, feeds[0]))[1]
    if kind == "fixed":
        return c["at"] == q(*x) and fx != ([0] * len(x) if prog.kind == "flow" else x)
    y = [rational(v) for v in data[1]]
    if not member(y) or ("at" in c and c["at"] != q(*y)):
        return False
    fy = step(first, run_block(first, y, feeds[1]))[1]
    e, d = [a - b for a, b in zip(x, y)], [a - b for a, b in zip(fx, fy)]
    drop = Q(c.get("gamma", 0)) * sum(v * v for v in e)
    if prog.kind == "flow":
        return 2 * sum(Q(c["P"][i][j]) * a * b for i, a in enumerate(e) for j, b in enumerate(d)) > -drop
    return qform(c["P"], d) > Q(c.get("kappa", 1)) * qform(c["P"], e) - drop


# ---------------------------------------------------------------- certificate-level attacks
def forge(prog, claims, cfg):
    """The certificate a dishonest prover would ship: initial set presented as the invariant."""
    out = []
    for mode in ("pre", "solver"):
        try:
            s = Solver(copy.deepcopy(prog), cfg or Config())
        except IRInvalid:
            s = Solver.__new__(Solver)
            s.prog, s.cfg = prog, cfg or Config()
            n = len(prog.blocks[0].params)
            eye = [[Q(int(i == j)) for j in range(n)] for i in range(n)]
            s.W = {b.id: eye for b in prog.blocks}
            s.Winv, s.state = s.W, {b.id: prog.pre_box for b in prog.blocks}
        else:
            if mode == "solver":
                try:
                    s.solve()
                except ProofInvalid:
                    pass                                   # ship whatever state it had reached
            else:
                s.state = {b.id: s.pre_image() for b in prog.blocks}
        cert = s.certificate(claims)
        for bid, st in cert["states"].items():
            if st and prog.by_id[bid].term[0] == "trap":
                cert["states"][bid] = None
        out.append(cert)
    return out


def tampered(cert):
    """Edits that must each invalidate any certificate of a true theorem."""
    first = cert["program"]["blocks"][0]["id"]

    def edit(fn):
        c = copy.deepcopy(cert)
        fn(c)
        return c

    def shrink(c):
        c["states"][first]["box"] = [[hi, hi] if hi != "inf" else [str(Q(lo) + 1), hi] for lo, hi in c["states"][first]["box"]]
        c["program"]["pre"]["box"] = [[str(Q(lo) - 1), hi] for lo, hi in c["program"]["pre"]["box"]]

    def swap(c): c["states"][first]["Winv"][0][0] = str(Q(c["states"][first]["Winv"][0][0]) + 1)
    def bottom(c): c["states"][first] = None
    def empty(c): c["states"][first]["split"] = [0] * len(c["states"][first]["split"])
    def invert(c): c["states"][first]["box"][0] = ["1", "0"]
    def effect(c): c["program"]["needs"] = sorted(set(c["program"]["needs"]) ^ {"div"})
    def unknown(c): c["claims"].append({"type": "trust_me", "block": first})
    def floaty(c): c["states"][first]["box"][0][1] = 0.1
    return [("shrunk invariant", edit(shrink)), ("wrong inverse", edit(swap)), ("reachable block marked dead", edit(bottom)),
            ("empty cell cover", edit(empty)), ("inverted box", edit(invert)), ("effect list edited", edit(effect)),
            ("unknown claim type", edit(unknown)), ("float literal", edit(floaty))]


def probes(certs):
    """One minimal bad certificate per checker obligation: (label, certificate, expected reason).

    Each must be rejected for the stated reason, so that no obligation hides behind another one."""
    def rng_claim(**kw): return lambda c: c["claims"].append({"type": "range", "block": "loop", **kw})
    def prog(fn): return lambda c: fn(c["program"], c["program"]["blocks"][0])
    def claim(i, **kw): return lambda c: c["claims"][i].update(kw)
    def also(**kw): return lambda c: c["claims"].append({"block": "loop", **kw})
    def st(**kw): return lambda c: c["states"]["loop"].update(kw)
    def put(obj, key, val): obj[key] = val
    def trap_state(c): c["states"]["trap"] = dict(c["states"]["loop"], box=[["3", "4"]])
    def two_blocks(p, b): p["blocks"].append(dict(b, id="extra"))
    rows = [
        ("claim bound at +inf from below", "T01", rng_claim(reg="next", lo="inf"), "misplaced infinity"),
        ("claim bound at -inf from above", "T01", rng_claim(reg="next", hi="-inf"), "misplaced infinity"),
        ("state bound at -inf from above", "T07", st(box=[["1", "-inf"]]), "misplaced infinity"),
        ("strict bound that is attained", "T01", rng_claim(reg="next", lo="3/2", strict=True), "range of next fails"),
        ("strict upper bound that is attained", "T07", rng_claim(reg="excess", hi="1/20", strict=True), "range of excess fails"),
        ("finite bound on an unbounded register", "T07", rng_claim(reg="s", hi="1000"), "range of s fails"),
        ("negative parameter index", "T01", also(type="slope", reg="next", param=-1), "bad claim"),
        ("slope in a branching block", "T18", also(type="slope", reg="x", param=0), "bad claim"),
        ("slope through an input", "T13", also(type="slope", reg="sinc", param=0), "no derivative"),
        ("unknown format", "T01", lambda c: c.update(format="other"), "unknown format"),
        ("asymmetric P", "T12", claim(1, P=mat((4, 1), (2, 3))), "P not positive definite"),
        ("indefinite P, positive diagonal", "T12", claim(1, P=mat((1, 2), (2, 1))), "P not positive definite"),
        ("semidefinite P", "T12", claim(1, P=mat((1, 1), (1, 1))), "P not positive definite"),
        ("P of the wrong shape", "T12", claim(1, P=mat((1,))), "bad matrix shape"),
        ("negative gamma", "T08", claim(1, gamma="-1", kappa="1/2"), "no strict decrease"),
        ("kappa above 1", "T08", claim(1, kappa="2"), "no strict decrease"),
        ("negative kappa", "T08", claim(1, kappa="-1"), "no strict decrease"),
        ("map claim with kappa = 1, gamma = 0", "T01", claim(2, kappa="1"), "no strict decrease"),
        ("flow claim with gamma = 0", "T11", claim(1, gamma="0"), "no strict decrease"),
        ("flow claim with a kappa", "T11", claim(1, kappa="1/2"), "no strict decrease"),
        ("contraction of a branching block", "T18", also(type="quad", P=mat((1,)), kappa="9/10"), "needs an unguarded"),
        ("contraction without a self-loop", "T18", also(type="quad", P=mat((1,)), kappa="9/10", block="hot"), "needs an unguarded"),
        ("quadratic claim through an input", "T13", also(type="quad", P=PEND_P, gamma="1/20"), "no slope form"),
        ("point that is not fixed by the map", "T08", claim(1, at=q(Q(1, 14))), "not an equilibrium"),
        ("point where the field does not vanish", "T16", claim(1, at=q(1, Q(3, 4))), "not an equilibrium"),
        ("equilibrium outside the state", "T16", claim(1, at=q(0, 0)), "x* outside"),
        ("map rate just above the true one", "T12", claim(1, gamma=str(1 + Q(1, 10 ** 6))), "matrix inequality"),
        ("map contraction just below the true one", "T04", claim(3, kappa=str(Q(1, 4) - Q(1, 10 ** 6))), "matrix inequality"),
        ("flow rate above the true one", "T17", claim(5, gamma=str(1 + Q(1, 10 ** 6))), "matrix inequality"),
        ("wrong inverse of P", "T13", claim(1, Pinv=mat((0, 0), (0, 0))), "sublevel set"),
        ("sublevel set too large", "T13", claim(1, level="4"), "sublevel set"),
        ("empty sublevel set", "T13", claim(1, level="0"), "sublevel set"),
        ("trapping faces claimed for a map", "T01", also(type="nagumo"), "deterministic flow"),
        ("trapping faces claimed with an input", "T13", also(type="nagumo"), "deterministic flow"),
        ("undeclared input", "T13", prog(lambda p, b: p.update(needs=[])), "effect"),
        ("undeclared choice", "T04", prog(lambda p, b: p.update(needs=[])), "effect"),
        ("reachable trap", "T18", trap_state, "trap reachable"),
        ("denominator range ends at 0", "T03", prog(lambda p, b: p["pre"].update(box=[["0", "6"]])), "F#(X) <= X"),
        ("denominator vanishes at an endpoint", "T17", lambda c: (st(box=[["-1", "1"]])(c)), "denominator"),
        ("denominator negative up to 0", "T17", lambda c: (st(box=[["-2", "-1"]])(c), c["program"]["pre"].update(box=[["-2", "-1"]])), "denominator"),
        ("initial set outside the state", "T08", prog(lambda p, b: p["pre"].update(box=[["1/8", "1/7"]])), "F#(X) <= X"),
        ("state too small at one end", "T08", st(box=[["1/14", "1/8"]]), "F#(X) <= X"),
        ("cell count is a boolean", "T01", st(split=[True]), "bad state shape"),
        ("negative cell count", "T01", st(split=[-1]), "bad state shape"),
        ("missing cell count", "T12", st(split=[1]), "bad state shape"),
        ("state box too short", "T12", st(box=[["-2", "2"]]), "bad state shape"),
        ("basis of the wrong shape", "T12", st(W=mat((1, 0))), "bad matrix shape"),
        ("wrong basis inverse", "T01", st(Winv=mat((2,))), "W Winv"),
        ("unknown program kind", "T01", prog(lambda p, b: p.update(kind="flux")), "bad program header"),
        ("duplicate block id", "T18", prog(lambda p, b: p["blocks"].append(copy.deepcopy(b))), "bad program header"),
        ("duplicate parameter", "T12", prog(lambda p, b: b["params"].append(["x", "R"])), "bad block header"),
        ("boolean parameter", "T01", prog(lambda p, b: put(b["params"], 0, ["x", "B"])), "bad block header"),
        ("reserved block name", "T18", prog(lambda p, b: p["blocks"].append(dict(copy.deepcopy(b), id="pre"))), "bad block header"),
        ("unknown instruction", "T01", prog(lambda p, b: b["insts"].append(["w", "sqrt", "x"])), "malformed or repeated"),
        ("wrong instruction arity", "T01", prog(lambda p, b: b["insts"].append(["w", "add", "x"])), "malformed or repeated"),
        ("register assigned twice", "T01", prog(lambda p, b: b["insts"].append(["x", "const", "1"])), "malformed or repeated"),
        ("arithmetic on a boolean", "T18", prog(lambda p, b: b["insts"].append(["w", "neg", b["term"][1]])), "undefined operand"),
        ("inverted input range", "T13", prog(lambda p, b: b["insts"].append(["w", "input", "1", "0"])), "empty range"),
        ("unknown terminator", "T01", prog(lambda p, b: put(b, "term", ["halt"])), "bad terminator"),
        ("branch on a real", "T18", prog(lambda p, b: put(b["term"], 1, "x")), "branch needs a boolean"),
        ("branch with one arm", "T18", prog(lambda p, b: b["term"].pop()), "bad terminator"),
        ("edge with a missing argument", "T01", prog(lambda p, b: put(b["term"], 1, ["loop", []])), "bad edge or return"),
        ("edge passes a boolean", "T18", prog(lambda p, b: put(b["term"][2], 1, [b["term"][1]])), "bad edge or return"),
        ("return of an undefined register", "T16", prog(lambda p, b: put(b["term"][1], 0, "ghost")), "bad edge or return"),
        ("flow with two blocks", "T16", prog(two_blocks), "bad flow"),
        ("flow without a return", "T16", prog(lambda p, b: put(b, "term", ["trap"])), "bad flow"),
        ("flow with a missing derivative", "T16", prog(lambda p, b: b["term"][1].pop()), "bad flow"),
    ]
    def self_branch(c):                                    # cool: x <= 1 -> hot, else back to cool
        c["program"]["blocks"][1]["term"][3][0] = "cool"
        c["program"]["blocks"][1]["loop"] = "cool"
        c["claims"].append({"type": "quad", "block": "cool", "P": mat((1,)), "kappa": "9/10"})

    def touch(c):                                          # x < 2 else trap, with x = 2 in the state
        c["program"]["blocks"][0]["insts"][-1][1] = "lt"
        c["program"]["pre"]["box"] = [["0", "2"]]
        for bid in ("loop", "cool"):
            c["states"][bid]["box"] = [["0", "2"]]
        c["claims"] = []
    rows += [
        ("missing loop annotation", "T01", prog(lambda p, b: b.update(loop=None)), "undeclared back edge"),
        ("empty choice", "T04", prog(lambda p, b: b.update(term=["choice"])), "empty choice"),
        ("claim on pseudo-entry", "T01", claim(0, reg="x", block="pre"), "bad claim block"),
        ("boolean parameter index", "T01", claim(1, param=False), "bad bound fields"),
        ("boolean bound", "T01", claim(1, hi=False), "expected rational literal"),
        ("unrecognized bound field", "T01", claim(0, upper="0"), "bad bound fields"),
        ("numeric strictness", "T01", claim(0, strict=0), "bad bound fields"),
        ("comparison used as real", "T18", rng_claim(reg="%1"), "bad bound fields"),
        ("invalid state key", "T01", lambda c: c["states"].update(extra=None), "wrong state keys"),
        ("nonfinite literal", "T01", prog(lambda p, b: p.update(name=float("nan"))), "nonfinite literal"),
        ("level without centre", "T01", claim(2, level="1", Pinv=[["1"]]), "bad quadratic claim"),
        ("inverted state", "T01", st(box=[["2", "1"]]), "empty range"),
        ("wrong basis inverse off the diagonal", "T16", st(Winv=mat((1, 1), (0, 1))), "W Winv"),
        ("contraction of a branching self-loop", "T18", self_branch, "needs an unguarded"),
        ("indefinite only through a 2x2 minor", "T16", claim(1, P=mat((1, 0), (0, 20)), gamma="1/100"), "fails at minor (0, 1)"),
        ("field leaves only through an upper face", "T17", prog(lambda p, b: put(b["term"], 1, ["N2"])), "field may leave a face"),
        ("unknown claim shaped like a slope", "T01", also(type="trust_me", reg="next", param=0), "bad claim"),
        ("trap reached exactly at guard equality", "T18", touch, "F#(X) <= X fails at trap"),
        ("harmless value written as a float", "T01", claim(0, hi=2.0), "float literal"),
    ]
    out = []
    for label, tid, edit, why in rows:
        c = copy.deepcopy(certs[tid])
        edit(c)
        out.append((f"{tid} {label}", c, why))
    return out


def raw_probes(certs):
    encoded = json.dumps(certs["T01"])
    return [("duplicate object key", '{"claims": [], ' + encoded[1:], "duplicate object key"),
            ("truncated JSON", encoded[:-1], "malformed certificate")]


def sample_soundness(rand, rounds):
    """Random exact points through random programs must land in every abstract value of the solver and
    of the checker; one-variable secants must land in both slope enclosures."""
    checked = 0
    for _ in range(rounds):
        b = Block("b", ["x", "y"])
        regs = b.regs()
        for _ in range(7):
            u, v = rand.choice(regs), rand.choice(regs)
            regs.append(rand.choice([lambda: u + v, lambda: u - v, lambda: u * v, lambda: u * u, lambda: -u,
                                     lambda: u / (v * v + 1), lambda: b.input(-1, 2), lambda: u * Q(rand.randint(-3, 3), 2)])())
        guard = regs[-1].le(regs[-2])
        b.ret(*regs[:2])
        box = [(Q(rand.randint(-4, 0), 2), Q(rand.randint(1, 4), 2)) for _ in "xy"]
        for v in box:                                      # outward rounding never cuts a value off
            fine = (v[0] / 7, v[1] / 7)
            if not iv_leq(fine, round_out(fine, 5)):
                raise ProofInvalid("UNSOUND rounding")
        points = [([lo + (hi - lo) * Q(rand.randint(0, 6), 6) for lo, hi in box], [Q(rand.randint(-4, 8), 4) for _ in range(9)])
                  for _ in range(6)]
        names = [r.name for r in regs]
        view = {"params": b.params, "insts": b.insts}
        for engine in ("affine", "interval", "checker"):
            if engine == "checker":
                new = count(1)
                raw = check_certificate.run(view, [check_certificate.var(*v, new) for v in box], new)
                strict, left, right = raw[guard.name]
                live = check_certificate.assume_le(left, right, strict, [raw[n] for n in names])
                env, live = {n: [raw[n]] for n in names}, live and [[v] for v in live]
            else:
                dom = Dom(engine == "affine")
                env = eval_block(dom, b, [dom.span(*v) for v in box])
                left, right, strict = env[guard.name]
                live = dom.assume_le(left, right, strict, [env[n] for n in names])
            for x, feed in points:
                conc = run_block(b, x, feed)
                for n in names:
                    if not env[n][0][0] <= conc[n] <= env[n][0][1]:
                        raise ProofInvalid(f"UNSOUND transfer at {n}")
                if conc[guard.name]:
                    if live is None or any(not v[0][0] <= conc[n] <= v[0][1] for v, n in zip(live, names)):
                        raise ProofInvalid("UNSOUND guard refinement")
                checked += len(names)
        b = Block("b", ["x"])
        regs = b.regs()
        for _ in range(6):
            u, v = rand.choice(regs), rand.choice(regs)
            regs.append(rand.choice([lambda: u + v, lambda: u - v, lambda: u * v, lambda: u / (v * v + 1), lambda: -u + 1])())
        (lo, hi), y = box[0], Q(rand.randint(-2, 2), 2)
        dom, new, view = Dom(), count(1), {"params": b.params, "insts": b.insts}
        ours = eval_slopes(dom, b, eval_block(dom, b, [dom.span(lo, hi)]), eval_block(dom, b, [dom.const(y)]))
        theirs = check_certificate.slopes(view, check_certificate.run(view, [check_certificate.var(lo, hi, new)], new),
                                          check_certificate.run(view, [check_certificate.con(y)], new), new)
        at_y = run_block(b, [y])
        for x in (lo + (hi - lo) * Q(i, 7) for i in range(8)):
            at_x = run_block(b, [x])
            if x == y:
                continue
            for r in regs:
                for s in (ours[r.name][0][0], theirs[r.name][0]):
                    if not s[0] <= (at_x[r.name] - at_y[r.name]) / (x - y) <= s[1]:
                        raise ProofInvalid("UNSOUND slope")
                    checked += 1
    return checked


def ablation():
    """What rescues the interval domain, and what the affine domain needs, on the programs intervals fail."""
    print("== ablation on the interval failures (same claims) ==")
    print(f"{'id':4}{'affine cells/axis':19}{'interval passes at cells/axis':39}{'affine, identity basis':24}{'affine, no split'}")
    for tid, prog, claims, cfg, _ in theorems():
        if tid not in ("T04", "T06", "T09", "T10", "T11", "T12", "T16"):
            continue
        cfg, n = cfg or Config(), len(prog.blocks[0].params)
        base = cfg.split.get("loop", [1])[0]
        tried = [base * m for m in ((1, 4) if n == 3 else (1, 2, 4))]
        first = next((k for k in tried if analyze(prog, claims, Config(split={"loop": [k] * n}, thresholds=cfg.thresholds),
                                                  "interval")[0]), None)
        plain = analyze(prog, claims, Config(split=cfg.split, thresholds=cfg.thresholds))[0]
        whole = analyze(prog, claims, Config(basis=cfg.basis, thresholds=cfg.thresholds))[0]
        print(f"{tid:4}{base:<19}{str(first) if first else 'none of ' + ', '.join(map(str, tried)):39}{yes(plain):24}{yes(whole)}")


def yes(b): return "PASS" if b else "fail"


def main():
    bad = []
    for items, prefix, size in [(theorems(), "T", 18), (controls(), "F", 21), (structural_controls(), "S", 6)]:
        if [row[0] for row in items] != [f"{prefix}{i:02}" for i in range(1, size + 1)]:
            raise ProofInvalid("missing or duplicate benchmark")
    os.makedirs(CERTS, exist_ok=True)
    print("== true theorems ==")
    print(f"{'id':4}{'program':28}{'interval':10}{'affine':8}{'float':7}{'checker':9}{'visits':>7}{'widen':>6}{'narrow':>7}")
    certs, wins, floats = {}, 0, {}
    for tid, prog, claims, cfg, text in theorems():
        ok, why, cert, st = analyze(prog, claims, cfg)
        iv, iv_why, _, _ = analyze(prog, claims, cfg, "interval")
        fl, fl_why, _, _ = analyze(prog, claims, cfg, "float")
        text_json = json.dumps(cert, indent=1, sort_keys=True) + "\n"
        got, info = check_certificate.verdict(text_json) if ok else (False, "no certificate")
        print(f"{tid:4}{prog.name:28}{yes(iv):10}{yes(ok):8}{yes(fl):7}{'ACCEPT' if got else 'REJECT':9}"
              f"{st.get('visits', 0):7}{st.get('widened', 0):6}{st.get('narrowed', 0):7}")
        if not (ok and got and info == len(claims)):
            bad.append(f"{tid}: {why} / {info}")
            continue
        certs[tid] = cert
        with open(os.path.join(CERTS, f"{tid}_{prog.name}.json"), "w", encoding="utf-8", newline="\n") as fh:
            fh.write(text_json)
        print(f"      {text}")
        if not iv:
            wins += 1
            print(f"      interval: {iv_why}")
        if not fl:
            print(f"      float: {fl_why}")
    ablation()
    print("== false controls ==")
    print(f"{'id':4}{'program':28}{'refuted':9}{'affine':8}{'interval':10}{'float':8}{'forged certificates'}")
    fooled = []
    for fid, prog, claims, cfg, text, witness in controls():
        false = refute(prog, claims, witness)
        ok, why, _, _ = analyze(prog, claims, cfg)
        iv = analyze(prog, claims, cfg, "interval")[0]
        fl = analyze(prog, claims, cfg, "float")[0]
        forged = [check_certificate.verdict(json.dumps(c)) for c in forge(prog, claims, cfg)]
        print(f"{fid:4}{prog.name:28}{'exact' if false else 'NO':9}{'ACCEPT' if ok else 'reject':8}{'ACCEPT' if iv else 'reject':10}"
              f"{'ACCEPT' if fl else 'reject':8}{' '.join('ACCEPT' if f[0] else 'reject' for f in forged)}")
        print(f"      {text}: {why}")
        print(f"      checker: {'; '.join(f[1] if not f[0] else '-' for f in forged)}")
        if fl:
            fooled.append(fid)
        if not false or ok or iv or len(forged) != 2 or any(f[0] for f in forged):
            bad.append(fid)
    for sid, prog, claims, text in structural_controls():
        ok, why, _, _ = analyze(prog, claims)
        forged = [check_certificate.verdict(json.dumps(c)) for c in forge(prog, claims, None)]
        print(f"{sid:4}{text:37}{'ACCEPT' if ok else 'reject':8}checker: {'; '.join(f[1] if not f[0] else 'ACCEPT' for f in forged)}")
        if ok or analyze(prog, claims, domain="interval")[0] or len(forged) != 2 or any(f[0] for f in forged):
            bad.append(sid)
    print("== solver safety net ==")
    for label, held in [*transfer_guards(), *solver_guards()]:
        print(f"{label}: {'yes' if held else 'NO'}")
        if not held:
            bad.append(label)
    print("== tampered certificates ==")
    caught = total = 0
    for tid, cert in certs.items():
        for label, c in tampered(cert):
            total += 1
            got, info = check_certificate.verdict(json.dumps(c))
            caught += not got
            if got:
                bad.append(f"{tid} tamper: {label}")
    print(f"rejected {caught}/{total}")
    print("== obligation probes (each must be rejected for its own reason) ==")
    hit, rows = 0, []
    if len(certs) == len(theorems()):
        rows = [(label, json.dumps(c), why) for label, c, why in probes(certs)] + raw_probes(certs)
    for label, encoded, why in rows:
        got, info = check_certificate.verdict(encoded)
        if got or why not in str(info):
            bad.append(f"probe {label}: {info}")
        hit += not got and why in str(info)
    print(f"rejected for the expected reason {hit}/{len(rows)}")
    if not rows:
        bad.append("probes not run")
    print("== sampled soundness of the transfer functions (solver and checker) ==")
    print(f"exact point checks: {sample_soundness(random.Random(20261224), 150)}, violations: 0")
    print("== summary ==")
    n = len(theorems())
    print(f"certified and independently accepted: {len(certs)}/{n}; interval domain with the same splits: {n - wins}/{n}")
    print(f"false claims accepted by the exact verifier or checker: {sum(1 for b in bad if b[:2] in ("F0", "F1", "F2", "S0"))}; by naive floats: {fooled}")
    print("RESULT", "PASS" if not bad else f"FAIL {bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
