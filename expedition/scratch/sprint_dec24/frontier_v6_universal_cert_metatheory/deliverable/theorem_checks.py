#!/usr/bin/env python3
"""Exact checks of the three limits stated in the theorem document.

Limit 1: rotation. A tube built from interval bounds must widen like exp(t)
although the true motion never leaves its circle.
Limit 2: threshold. No cell with the critical parameter inside it can carry
either label, so a certified bracket never closes to a point.
Limit 3: dual gap. A switching control that a ceiling must cover can beat the
best constant control, so a ceiling bounds all controls, never only smooth ones.
Everything here uses integers and Fraction.
"""
import importlib.util
import json
import os
import sys
from fractions import Fraction as F


def load_local(here, name):
    path = os.path.join(here, name+".py")
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def rotation_spec(horizon):
    half = F(1, 16)
    box = [str(-half), str(half)]
    limit = {"lower": {"value": "-1", "role": "safety"}, "upper": {"value": "1", "role": "safety"}}
    return {"schema": "universal-cert-ir/1", "title": "rotation",
            "states": [dict(name="x", initial="a", **limit), dict(name="y", initial="b", **limit)],
            "parameters": [{"name": "a", "nominal": "0", "box": box}, {"name": "b", "nominal": "0", "box": box}],
            "controls": [], "latches": [], "definitions": {},
            "dynamics": {"x": "y", "y": ["neg", "x"]}, "naive_dynamics": {"x": "y", "y": ["neg", "x"]},
            "safety": [], "objective": {"running": "0", "terminal": "0"}, "laws": {"none": {}},
            "horizon": str(horizon)}


def rotation(compiler):
    """Any tube has (wx + wy)' >= wx + wy. The start width sum is 1/4."""
    out = {}
    for horizon in (1, 4):
        # Partial sums of exp are lower bounds, so this bound is one sided and exact.
        term, floor = F(1), F(0)
        for k in range(1, 30):
            floor += term
            term = term * horizon / k
        width = F(1, 4) * floor
        loop = compiler.ClosedLoop(compiler.Spec(rotation_spec(horizon)), "none")
        try:
            tube = compiler.tube(loop, [(F(-1, 16), F(1, 16))] * 2, "safe", (12, 18))
            _, lo, hi = tube.finish
            got = F(sum(b - a for a, b in zip(lo[:2], hi)), 1 << compiler.GRID)
            if got < width:
                return False, "a tube is thinner than the lower bound"
            out[horizon] = "certified, final width sum above roughly " + str(width.limit_denominator(1000))
        except compiler.TubeFailure:
            # Safe tubes fit inside [-1, 1], so their width sum is at most 4.
            if width <= 4:
                return False, "the compiler failed although the bound allows a tube"
            out[horizon] = "impossible, width sum would exceed 4 (lower bound near " + str(width.limit_denominator(1000)) + ")"
    # x*x + y*y is constant: its derivative 2*x*y + 2*y*(-x) has coefficient 2 - 2.
    radius_squared = 2 * F(1, 16) ** 2
    if radius_squared >= 1 or "certified" not in out[1] or "impossible" not in out[4]:
        return False, str(out)
    return True, "horizon 1 " + out[1] + "; horizon 4 " + out[4] + "; true radius squared " + str(radius_squared)


def threshold(compiler):
    """x' = theta on [0, 1] with limit 1 has its threshold at theta = 1."""
    raw = rotation_spec(1)
    raw["states"] = [{"name": "x", "initial": "0", "lower": {"value": "-1", "role": "invariant"},
                      "upper": {"value": "1", "role": "safety"}}]
    raw["parameters"] = [{"name": "theta", "nominal": "1", "box": ["0", "2"]}]
    raw["dynamics"] = raw["naive_dynamics"] = {"x": "theta"}
    loop = compiler.ClosedLoop(compiler.Spec(raw), "none")

    def label(a, b):
        found = []
        for goal in ("safe", "unsafe"):
            try:
                compiler.tube(loop, [(a, b)], goal, (20,))
                found.append(goal)
            except compiler.TubeFailure:
                pass
        return found

    tiny = F(1, 1024)
    seen = [label(1 - 2 * tiny, 1 - tiny), label(1 - tiny, 1 + tiny), label(F(1), F(1)), label(1 + tiny, 1 + 2 * tiny)]
    return seen == [["safe"], [], [], ["unsafe"]], "labels around the threshold " + json.dumps(seen)


def switching():
    """A bang-bang control attains the ceiling and no constant control does.

    x' = u, x(0) = 0, |u| <= 1, reward integral of u*(1 - 2*t) on [0, 1].
    V(t, x) = c(t) with c' = -|1 - 2*t| gives the ceiling 1/2. The control that
    switches sign at t = 1/2 attains it and every constant control earns 0.
    """
    ceiling = 2 * (F(1, 2) - F(1, 4))
    switch = (F(1, 2) - F(1, 4)) - ((1 - 1) - (F(1, 2) - F(1, 4)))
    constant = max(u * (1 - 1) for u in (F(-1), F(0), F(1)))
    return ceiling == switch == F(1, 2) and constant == 0, "ceiling 1/2, switching control 1/2, best constant 0"


def arithmetic(compiler, verifier, audit):
    """Test the arithmetic engines against exact Taylor and endpoint bounds."""
    units = (compiler.ONE, verifier.UNIT, audit.S)
    count = 0

    def encloses(lo, hi, intervals, scales=units):
        return all(a <= lo*s and hi*s <= b for (a, b), s in zip(intervals, scales))

    # Lagrange remainder. Use |sin|, |cos| <= 1 and exp(64) < 3^64.
    for x in [F(i, 4) for i in range(-32, 33)]+[F(-64), F(64)]:
        term, exp, sine, cosine = F(1), F(0), F(0), F(0)
        for k in range(381 if abs(x) > 8 else 121):
            exp += term
            sine += (0, 1, 0, -1)[k % 4]*term
            cosine += (1, 0, -1, 0)[k % 4]*term
            term *= x/(k+1)
        a, b, c = [int(x*s) for s in units]
        vals = [compiler.exp_point(a), verifier.exp_at(b)]
        far = abs(x) > 8
        if not far:
            vals.append(audit.transcend("exp", (c, c)))
        e = abs(term)*3**(64 if far else 8)
        if not encloses(exp-e, exp+e, vals, units[:len(vals)]):
            return False, "exponential at " + str(x)
        count += len(vals)
        if far:
            continue
        for i, (name, base) in enumerate((("sin", sine), ("cos", cosine))):
            vals = [compiler.trig_point(a)[i], verifier.sincos_at(b)[i], audit.transcend(name, (c, c))]
            if not encloses(base-abs(term), base+abs(term), vals):
                return False, name+" at "+str(x)
            count += len(vals)
    # All extrema of each function in the supported angular range.
    for k in range(-5, 6):
        left, right = sorted((F(314*k, 200), F(315*k, 200)))
        which = int(k % 2 == 0)
        sign = 1 if k % 4 in (0, 1) else -1
        a, b, c = [((left*s)//1, -((-right*s)//1)) for s in units]
        vals = [compiler.trig_interval(*a, which), verifier.sincos_range(*b)[which],
                audit.transcend(("sin", "cos")[which], c)]
        if not encloses(sign, sign, vals):
            return False, "extremum " + str(k)
        count += len(vals)

    g = compiler.Graph()
    x, y = g.var(0), g.var(1)
    division = compiler.IntervalProgram(g, [g.div(x, y)])
    degrees = range(7)
    powers = compiler.IntervalProgram(g, [g.ipow(x, n) for n in degrees])
    for p, q in ((-3, -1), (-3, 0), (-2, 3), (0, 2), (1, 3)):
        a, b, c = [(p*s, q*s) for s in units]
        compiled = powers.run([a[0]], [a[1]])
        for n in degrees:
            points = [p**n, q**n]+([0**n] if p <= 0 <= q else [])
            vals = [compiled[n], verifier.power(b, n), audit.power(c, n)]
            if not encloses(min(points), max(points), vals):
                return False, "power " + str(n)
            count += len(vals)
        for low, high in ((-7, -2), (2, 7)):
            d, e, f = [(low*s, high*s) for s in units]
            points = [F(i, j) for i in (p, q) for j in (low, high)]
            vals = [division.run([a[0], d[0]], [a[1], d[1]])[0],
                    verifier.times(b, verifier.inverse(e)), audit.mul(c, audit.reciprocal(f))]
            if not encloses(min(points), max(points), vals):
                return False, "signed division"
            count += len(vals)
    for p, q in ((-1, 0), (0, 0), (0, 1), (-1, 1)):
        for s, op, err in zip(units, (lambda z: division.run([compiler.ONE, z[0]], [compiler.ONE, z[1]]),
                                      verifier.inverse, audit.reciprocal),
                              (compiler.TubeFailure, verifier.Reject, audit.Invalid)):
            try:
                op((p*s, q*s))
            except err:
                count += 1
            else:
                return False, "division through zero"
    return True, str(count)+" exact boundary checks"


def control_regression(here, verifier):
    """Reproduce an outward-rounded admissibility bug at sub-grid distances."""
    for letter in "abc":
        base = "domain_"+letter
        s = verifier.read_json(os.path.join(here, "specs", base+".json"))
        c = verifier.read_json(os.path.join(here, "certs", base+".cert.json"))
        ctrl = s["controls"][0]
        v = F(s["laws"][s["tasks"]["cliff"]["law"]][ctrl["name"]])
        ctrl["range"][1] = str(v-F(1, 2**150))
        verifier.reseal(s, c)
        case = verifier.Case(s, c)
        case.check_shape()
        try:
            case.check_tube("cliff", "safe_tube")
        except verifier.Reject as exc:
            if exc.args[0] == "control":
                continue
            raise
        return False, "unsafe control accepted on "+base
    return True, "all three reject a constant exceeding its limit by 2^-150"


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    compiler = load_local(here, "universal_cert_compiler")
    verifier = load_local(here, "independent_verifier")
    audit = load_local(here, "r2_independent_audit")
    good = True
    for name, (ok, note) in (("rotation", rotation(compiler)), ("threshold", threshold(compiler)),
                             ("switching", switching()), ("arithmetic", arithmetic(compiler, verifier, audit)),
                             ("control regression", control_regression(here, verifier))):
        good = good and ok
        print(("ok   " if ok else "FAIL ") + name + ": " + note)
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
