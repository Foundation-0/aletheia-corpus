#!/usr/bin/env python3
"""Check compiled certificates from the specification and certificate alone.

This program shares no code with the compiler and never imports it. It uses a
different proof method for every obligation: Taylor models with a posteriori
residual bounds for the tubes, forward interval derivatives for the slope
signs, and an expanded polynomial normal form for the ceiling inequality.
Fixed-point numbers are integers v that denote v / 2**P, rounded outward.
"""
import argparse
import copy
import hashlib
import json
import math
import multiprocessing
import os
import re
import sys
from fractions import Fraction
from functools import lru_cache

P = 80
UNIT = 1 << P
DEG = 6
RATIO = re.compile(r"-?[0-9]+(/[1-9][0-9]*)?\Z")


class Reject(Exception):
    """An obligation failed. The first argument is a short reason code."""


def need(ok, code, note=""):
    if not ok:
        raise Reject(code, note)


def refuse_decimal(token):
    raise Reject("number", "decimal literal " + token)


def unique_pairs(pairs):
    data = dict(pairs)
    need(len(pairs) == len(data), "duplicate", "duplicate JSON key")
    return data


def read_json(path):
    with open(path, encoding="utf-8") as handle:
        return json.loads(handle.read(), parse_float=refuse_decimal, parse_constant=refuse_decimal,
                          object_pairs_hook=unique_pairs)


def q(value):
    if type(value) is int:
        return Fraction(value)
    need(type(value) is str and RATIO.match(value) is not None, "number", repr(value))
    return Fraction(value)


def whole(value):
    need(type(value) is int, "number", repr(value))
    return value


def seal(value):
    packed = json.dumps(value, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(packed.encode()).hexdigest()


def down(x):
    return math.floor(x * UNIT)


def up(x):
    return math.ceil(x * UNIT)


# ------------------------------------------------------------- real functions

def _pi():
    def arctan_inverse(n):
        total, k = Fraction(0), 0
        while k < 90:
            total += Fraction((-1) ** k, (2 * k + 1) * n ** (2 * k + 1))
            k += 1
        return total, Fraction(1, (2 * k + 1) * n ** (2 * k + 1))
    a, ea = arctan_inverse(5)
    b, eb = arctan_inverse(239)
    return 16 * a - 4 * b, 16 * ea + 4 * eb


_centre, _error = _pi()
HALF_TURNS = [(k, down((_centre * k - 9 * _error) / 2), up((_centre * k + 9 * _error) / 2)) for k in range(-7, 8)]
WIDE = P + 40
_powers = {}


def _unit_exp(f):
    """Bounds for exp(f / 2**WIDE) with 0 <= f <= 2**WIDE, at scale WIDE."""
    term, total, k = 1 << WIDE, 0, 0
    while term:
        total += term
        k += 1
        term = term * f // (k << WIDE)
    # Each floor loses less than one unit, amplified by less than e in total.
    return total, total + 4 * k + 4


def _e_power(n):
    if n not in _powers:
        lo, hi = _unit_exp(1 << WIDE)
        a, b = 1 << WIDE, 1 << WIDE
        for _ in range(abs(n)):
            a, b = a * lo >> WIDE, (b * hi >> WIDE) + 1
        if n < 0:
            a, b = (1 << 2 * WIDE) // b, (1 << 2 * WIDE) // a + 1
        _powers[n] = a, b
    return _powers[n]


@lru_cache(maxsize=8192)
def exp_at(v):
    n = v >> P
    need(abs(n) < 90, "range", "exponent too large")
    a, b = _unit_exp((v - (n << P)) << (WIDE - P))
    c, d = _e_power(n)
    shift = 2 * WIDE - P
    return a * c >> shift, (b * d >> shift) + 1


@lru_cache(maxsize=8192)
def sincos_at(v):
    """Bounds ((sin lo, sin hi), (cos lo, cos hi)) for |x| <= 8."""
    need(abs(v) <= 8 * UNIT, "range", "angle too large")
    x = v << (WIDE - P)
    square = x * x
    out = []
    for term, k in ((x, 1), (1 << WIDE, 0)):
        total = term
        while abs(term) > 1 or k < 24:
            need(k < 128, "range", "trigonometric series")
            term = -(term * square) // (((k + 1) * (k + 2)) << (2 * WIDE))
            total += term
            k += 2
        # Rounding is below one unit per operation, amplified by at most e**8.
        slack = 1 << 24
        out.append((max(-UNIT, total - slack >> WIDE - P), min(UNIT, (total + slack >> WIDE - P) + 1)))
    return out


@lru_cache(maxsize=8192)
def sincos_range(lo, hi):
    a, b = sincos_at(lo), sincos_at(hi)
    out = []
    for which in (0, 1):
        low, high = min(a[which][0], b[which][0]), max(a[which][1], b[which][1])
        for k, left, right in HALF_TURNS:
            if (k & 1) != which and right >= lo and left <= hi:
                # sin peaks at odd multiples of pi/2, cos at even multiples.
                crest = k % 4 == (1 if which == 0 else 0)
                low, high = (low, UNIT) if crest else (-UNIT, high)
        out.append((low, high))
    return out


# --------------------------------------------------------- interval operations

def times(x, y):
    a, b = x
    c, d = y
    products = (a * c, a * d, b * c, b * d)
    return min(products) >> P, -(-max(products) >> P)


def inverse(x):
    a, b = x
    need(a > 0 or b < 0, "range", "division by an interval holding zero")
    return (UNIT << P) // b, -(-(UNIT << P) // a)


def power(x, n):
    if not n:
        return UNIT, UNIT
    a, b = x
    if n % 2 == 0:
        if b <= 0:
            a, b = -b, -a
        elif a < 0:
            return 0, power((0, max(-a, b)), n)[1]
    low, high = (UNIT, UNIT), (UNIT, UNIT)
    for _ in range(n):
        low, high = times(low, (a, a)), times(high, (b, b))
    return low[0], high[1]


# ------------------------------------------------- straight-line formula tapes

class Tape:
    """Formulas as a list of operations, with interval and Taylor semantics."""

    def __init__(self):
        self.ops = []
        self.seen = {}

    def put(self, *op):
        if op not in self.seen:
            self.seen[op] = len(self.ops)
            self.ops.append(op)
        return self.seen[op]

    def constant(self, value):
        return self.put("c", down(value), up(value))

    def read(self, tree, names):
        """names maps a symbol to a tape position or to another JSON formula."""
        if type(tree) is int or (type(tree) is str and RATIO.match(tree)):
            return self.constant(q(tree))
        if type(tree) is str:
            need(tree in names, "spec", "unknown symbol " + tree)
            target = names[tree]
            if type(target) is tuple:
                return target[0]
            inner = {k: v for k, v in names.items() if k != tree}
            return self.read(target, inner)
        need(type(tree) is list and len(tree) > 1, "spec", "malformed formula")
        head, rest = tree[0], tree[1:]
        if head == "pow":
            need(len(rest) == 2 and 0 <= whole(rest[1]) <= 64, "spec", "bad exponent")
            return self.put("^", self.read(rest[0], names), rest[1])
        parts = [self.read(t, names) for t in rest]
        if head in ("+", "*"):
            total = parts[0]
            for part in parts[1:]:
                total = self.put(head, total, part)
            return total
        if head in ("-", "/"):
            need(len(parts) == 2, "spec", "two operands expected")
            return self.put(head, parts[0], parts[1])
        need(len(parts) == 1 and head in ("neg", "exp", "sin", "cos"), "spec", "unknown operator")
        if head == "neg":
            return self.put("-", self.constant(Fraction(0)), parts[0])
        return self.put(head, parts[0])

    def spread(self, box, slopes=True):
        """Interval value and interval gradient of every operation on a box."""
        val, der = [], []
        for op in self.ops:
            kind = op[0]
            if kind == "c":
                val.append((op[1], op[2]))
                der.append({})
                continue
            if kind == "v":
                val.append(box[op[1]])
                der.append({op[1]: (UNIT, UNIT)})
                continue
            i = op[1]
            x, dx, d = val[i], der[i], {}
            if kind in "+-":
                y, dy = val[op[2]], der[op[2]]
                if kind == "+":
                    v = x[0] + y[0], x[1] + y[1]
                else:
                    v = x[0] - y[1], x[1] - y[0]
                if slopes:
                    d = dict(dx)
                    for j, (a, b) in dy.items():
                        c, e = d.get(j, (0, 0))
                        d[j] = (c + a, e + b) if kind == "+" else (c - b, e - a)
            elif kind in "*/":
                y, dy = val[op[2]], der[op[2]]
                if kind == "*":
                    v = power(x, 2) if i == op[2] else times(x, y)
                    left, right = y, x
                else:
                    left = inverse(y)
                    v = times(x, left)
                    right = times((-v[1], -v[0]), left)
                if slopes:
                    d = {j: times(left, g) for j, g in dx.items()}
                    for j, g in dy.items():
                        a, b = times(right, g)
                        c, e = d.get(j, (0, 0))
                        d[j] = c + a, e + b
            else:
                if kind == "^":
                    v = power(x, op[2])
                    if slopes and dx:
                        a, b = power(x, op[2] - 1) if op[2] else (0, 0)
                        rate = a * op[2], b * op[2]
                elif kind == "exp":
                    v = rate = exp_at(x[0])[0], exp_at(x[1])[1]
                else:
                    s, c = sincos_range(*x)
                    v, rate = (s, c) if kind == "sin" else (c, (-s[1], -s[0]))
                if slopes:
                    d = {j: times(rate, g) for j, g in dx.items()}
            val.append(v)
            der.append(d)
        return val, der

    def curve(self, inputs):
        """Taylor model of every operation along polynomial inputs."""
        out = []
        for op in self.ops:
            kind = op[0]
            if kind == "c":
                out.append(([op[1]], 0, op[2] - op[1]))
            elif kind == "v":
                out.append(inputs[op[1]])
            elif kind in "+-":
                out.append(tm_add(out[op[1]], out[op[2]], 1 if kind == "+" else -1))
            elif kind == "*":
                out.append(tm_mul(out[op[1]], out[op[2]]))
            elif kind == "/":
                out.append(tm_div(out[op[1]], out[op[2]]))
            elif kind == "^":
                model = ([UNIT], 0, 0)
                for _ in range(op[2]):
                    model = tm_mul(model, out[op[1]])
                out.append(model)
            elif kind == "exp":
                out.append(tm_exp(out[op[1]]))
            else:
                out.append(tm_sincos(out[op[1]])[0 if kind == "sin" else 1])
        return out


# ---------------------------------------- Taylor models on the unit interval
#
# A model (c, r, e) encloses every function f on [0, 1] with
# |f(t) - sum c[k] t**k| <= r t**(DEG + 1) + e. Truncation goes into r and
# rounding into e, so the behaviour near t = 0 is not lost.

def size(model):
    return sum(map(abs, model[0])) + model[1] + model[2]


def tm_add(a, b, sign):
    x, y = a[0], b[0]
    n = max(len(x), len(y))
    return ([(x[k] if k < len(x) else 0) + sign * (y[k] if k < len(y) else 0) for k in range(n)],
            a[1] + b[1], a[2] + b[2])


def tm_mul(a, b):
    x, y = a[0], b[0]
    full = [0] * (len(x) + len(y) - 1)
    for i, s in enumerate(x):
        for j, t in enumerate(y):
            full[i + j] += s * t
    sa, sb = size(a), size(b)
    tail = sum(map(abs, full[DEG + 1:])) + a[1] * sb + b[1] * sa
    return [v >> P for v in full[:DEG + 1]], (tail >> P) + 1, (a[2] * sb + b[2] * sa >> P) + DEG + 2


def tm_div(a, b):
    x, y = a[0], b[0]
    floor = 2 * abs(y[0]) - size(b)
    need(floor > 0, "range", "denominator may vanish along a curve")
    n = 1 if len(x) == len(y) == 1 else DEG + 1
    out = []
    for k in range(n):
        top = (x[k] if k < len(x) else 0) << P
        for s in range(1, min(k, len(y) - 1) + 1):
            top -= y[s] * out[k - s]
        out.append(top // y[0])
    poly, r, e = tm_add(a, tm_mul(b, (out, 0, 0)), -1)
    return out, (r << P) // floor + 1, (sum(map(abs, poly)) + e << P) // floor + 1


def rate_of(poly):
    return [k * v for k, v in enumerate(poly)][1:] or [0]


def integrated(defect):
    """Remainder pair for the running integral of the size of a defect."""
    poly, r, e = defect
    return (abs(poly[DEG]) if len(poly) > DEG else 0) + r, sum(map(abs, poly[:DEG])) + e


def tm_exp(a):
    x, r, e = a
    lo, hi = exp_at(x[0])
    out, far, near = [lo], 0, 0
    if len(x) > 1:
        for k in range(1, DEG + 1):
            out.append((sum(s * x[s] * out[k - s] for s in range(1, min(k, len(x) - 1) + 1)) >> P) // k)
        # The defect y' - p'y bounds the distance to the exponential (Gronwall).
        far, near = integrated(tm_add((rate_of(out), 0, 0), tm_mul((rate_of(x), 0, 0), (out, 0, 0)), -1))
    swing = exp_at(2 * sum(map(abs, x[1:])))[1]
    far, near = (far * swing >> P) + 1, ((near + hi - lo) * swing >> P) + 1
    need(r + e < UNIT, "range", "exponent remainder too large")
    bulk = 2 * size((out, far, near))
    return out, far + (bulk * r >> P) + 1, near + (bulk * e >> P) + 1


def tm_sincos(a):
    x, r, e = a
    (s0, s1), (c0, c1) = sincos_at(x[0])
    s, c = [s0], [c0]
    far, near = 0, s1 - s0 + c1 - c0
    if len(x) > 1:
        for k in range(1, DEG + 1):
            span = range(1, min(k, len(x) - 1) + 1)
            s.append((sum(m * x[m] * c[k - m] for m in span) >> P) // k)
            c.append(-(sum(m * x[m] * s[k - m] for m in span) >> P) // k)
        slope = (rate_of(x), 0, 0)
        for one, two, sign in ((s, c, -1), (c, s, 1)):
            f, g = integrated(tm_add((rate_of(one), 0, 0), tm_mul(slope, (two, 0, 0)), sign))
            far, near = far + f, near + g
    # The error obeys a rotation driven by the two defects, so it never grows.
    return (s, far + r + 1, near + e + 1), (c, far + r + 1, near + e + 1)


def least(model):
    """Lower bound on [0, 1] by nesting, since t x >= min(0, x) there."""
    poly, r, e = model
    bound = -r
    for v in reversed(poly + [0] * (DEG + 1 - len(poly))):
        bound = v + min(0, bound)
    return bound - e


# --------------------------------------------------------------- specification

class Model:
    """The parts of a specification that several obligations share."""

    def __init__(self, raw):
        need(raw.get("schema") == "universal-cert-ir/1", "spec", "schema")
        self.raw = raw
        self.states = [s["name"] for s in raw["states"]]
        self.params = [s["name"] for s in raw["parameters"]]
        self.latches = [s["name"] for s in raw["latches"]]
        self.controls = [s["name"] for s in raw["controls"]]
        self.n, self.k, self.m = len(self.states), len(self.params), len(self.latches)
        self.symbols = self.states + self.params + self.latches
        clash = self.symbols + self.controls + list(raw["definitions"])
        need(len(set(clash)) == len(clash), "spec", "duplicate symbol")
        self.horizon = q(raw["horizon"])
        self.nominal = [[q(p["nominal"])] * 2 for p in raw["parameters"]]
        self.theta = [[q(a) for a in p["box"]] for p in raw["parameters"]]
        self.ranges = [[q(a) for a in c["range"]] for c in raw["controls"]]
        self.domain = [[q(s["lower"]["value"]), q(s["upper"]["value"])] for s in raw["states"]]
        self.delays = [q(e["delay"]) for e in raw["latches"]]
        need(self.horizon > 0 and all(d >= 0 for d in self.delays), "spec", "times")
        for a, b in self.theta + self.ranges + self.domain:
            need(a <= b, "spec", "reversed interval")
        need(all(type(k) is str and re.fullmatch("[A-Za-z_][A-Za-z_0-9]*", k) for k in clash),
             "spec", "invalid identifier")
        need(all(a < b and a <= v <= b for (a, b), (v, _) in zip(self.theta, self.nominal)),
             "spec", "parameter range")
        # Parse each expression in its actual scope. A guard cannot refer to
        # its own latch. An initial value cannot read an uninitialised state.
        def validate(names, trees):
            tape = Tape()
            env = {k: (tape.put("v", i),) for i, k in enumerate(names)}
            env.update(raw["definitions"])
            for tree in trees:
                tape.read(tree, env)

        validate(self.params, [s["initial"] for s in raw["states"]])
        plain = self.states + self.params
        validate(plain, self.safety() + [e["guard"] for e in raw["latches"]]
                 + [raw["objective"]["terminal"]])
        for law in raw["laws"].values():
            need(set(law) == set(self.controls), "spec", "control law has the wrong keys")
            validate(plain, law.values())
        for name in ("dynamics", "naive_dynamics"):
            need(set(raw[name]) == set(self.states), "spec", "field has the wrong keys")
        words = raw["tasks"]["ceiling"]["template"]
        need(words and words[0] == [] and all(type(w) is list and all(s in self.states for s in w) for w in words),
             "spec", "ceiling basis")
        self.systems = {}

    def safety(self):
        """Formulas that must stay nonnegative."""
        out = []
        for s in self.raw["states"]:
            for side in ("lower", "upper"):
                need(s[side]["role"] in ("invariant", "safety"), "spec", "role")
                if s[side]["role"] == "safety":
                    pair = [s["name"], s[side]["value"]]
                    out.append(["-"] + (pair if side == "lower" else pair[::-1]))
        return out + [e["expr"] for e in self.raw["safety"]]

    def system(self, law, naive):
        """Tape and output positions for one closed loop."""
        if (law, naive) not in self.systems:
            need(law in self.raw["laws"], "spec", "unknown law")
            t = Tape()
            plain = {s: (t.put("v", j),) for j, s in enumerate(self.symbols)}
            plain.update(self.raw["definitions"])
            env = dict(plain)
            env.update(self.raw["laws"][law])
            source = self.raw["naive_dynamics" if naive else "dynamics"]
            field = [t.read(source[s], env) for s in self.states]
            field.append(t.constant(Fraction(0)) if naive else t.read(self.raw["objective"]["running"], env))
            guards = [t.read(e["guard"], plain) for e in self.raw["latches"]]
            safe = [t.read(e, plain) for e in self.safety()]
            controls = [t.read(self.raw["laws"][law][c], plain) for c in self.controls]
            self.systems[law, naive] = t, field, guards, safe, controls
        return self.systems[law, naive]

    def scalar(self, tree):
        t = Tape()
        names = {s: (t.put("v", j),) for j, s in enumerate(self.symbols)}
        names.update(self.raw["definitions"])
        return t, t.read(tree, names)


def sharp(tape, node, box):
    """Range of one tape position, using the sign of each slope on the box."""
    val, der = tape.spread(box)
    low, high = val[node]
    a, b = list(box), list(box)
    for j, (dl, dh) in der[node].items():
        x, y = box[j]
        if dl >= 0:
            a[j], b[j] = (x, x), (y, y)
        elif dh <= 0:
            a[j], b[j] = (y, y), (x, x)
    return max(low, tape.spread(a, False)[0][node][0]), min(high, tape.spread(b, False)[0][node][1])


# ----------------------------------------------------------------------- tubes

def hull(poly, bits, piece=0, pieces_log=0):
    """Range of an integer polynomial on one dyadic piece of [0, 1]."""
    if pieces_log:
        n = len(poly) - 1
        scaled = [v << (pieces_log * (n - i)) for i, v in enumerate(poly)]
        poly = [sum(math.comb(i, k) * scaled[i] * piece ** (i - k) for i in range(k, n + 1)) for k in range(n + 1)]
        bits += pieces_log * n
    spread = sum(i * abs(v) for i, v in enumerate(poly) if i > 1)
    start, end = poly[0], sum(poly)
    if abs(poly[1]) >= spread:
        low, high = min(start, end), max(start, end)
    else:
        low = start + sum(v for v in poly[1:] if v < 0)
        high = start + sum(v for v in poly[1:] if v > 0)
    return (low << P) >> bits, -((-high << P) >> bits)


def check_tube(model, bundle, tube, law, goal, naive, box):
    """Validate one enclosure. Returns the certified objective range."""
    n, k, m = model.n, model.k, model.m
    grid, off_bits, total = bundle["grid_bits"], bundle["offset_bits"], bundle["ticks"]
    degree, lift = bundle["order"], P - bundle["grid_bits"]
    need(tube["law"] == law and tube["goal"] == goal, "claim", "law or goal differs from the task")
    need(tube["field"] == ("naive" if naive else "coupled"), "claim", "wrong vector field")
    need([[q(a), q(b)] for a, b in tube["box"]] == [list(e) for e in box], "claim", "wrong parameter box")
    tape, field, guards, safe, controls = model.system(law, naive)
    theta = [(down(a), up(b)) for a, b in box]
    ends = [(([down(a)], 0, 1), ([down(b)], 0, 1)) for a, b in box]
    lo, hi = ([whole(v) for v in side] for side in tube["start"])
    need(len(lo) == len(hi) == n + 1, "shape", "start size")
    need(lo[n] <= 0 <= hi[n], "initial", "objective must start at zero")
    for i, s in enumerate(model.raw["states"]):
        t, node = model.scalar(s["initial"])
        a, b = sharp(t, node, [(0, 0)] * n + theta + [(0, 0)] * m)
        need(lo[i] << lift <= a and b <= hi[i] << lift, "initial", s["name"] + " starts outside the tube")
    delays = [d / model.horizon * total for d in model.delays]
    clear, latched = [0] * m, [None] * m
    quiet = [True] * m
    now = 0

    def hold(step_box, nodes, sound, code):
        """Require a predicate on the step, refining in time when needed."""
        val = tape.spread(step_box(0, 0), False)[0]
        for which, node in enumerate(nodes):
            if sound(which, val[node]) or sound(which, sharp(tape, node, step_box(0, 0))):
                continue
            for piece in range(8):
                if not sound(which, sharp(tape, node, step_box(piece, 3))):
                    raise Reject(code, "fails near tick " + str(now))

    need(tube["steps"], "horizon", "empty tube")
    for record in tube["steps"]:
        ticks, status, index, extra, coeffs = record
        need(whole(ticks) > 0 and now + ticks <= total, "horizon", "step lengths")
        need(type(status) is str and len(status) == m and set(status) <= set("01*"), "shape", "status")
        need(len(coeffs) == 2 * (n + 1) * degree, "shape", "coefficient count")
        need(0 <= whole(index) < len(tube["patterns"]), "shape", "pattern index")
        flat = [whole(v) for v in coeffs]
        low = [[lo[i]] + flat[2 * i * degree:(2 * i + 1) * degree] for i in range(n + 1)]
        high = [[hi[i]] + flat[(2 * i + 1) * degree:(2 * i + 2) * degree] for i in range(n + 1)]
        need(all(a <= b for a, b in zip(lo, hi)), "order", "lower bound above upper bound")
        # Polynomial widths must stay nonnegative even between nodes.
        # Multiply each Bernstein coefficient by degree! to keep integers.
        for left, right in zip(low, high):
            width = [b - a for a, b in zip(left, right)]
            need(all(sum(math.comb(j, k) * math.factorial(k) * math.factorial(degree - k) * width[k]
                         for k in range(j + 1)) >= 0 for j in range(degree + 1)),
                 "defect", "negative width bound at tick " + str(now))
        switch = [(UNIT if s == "1" else 0, 0 if s == "0" else UNIT) for s in status]

        def step_box(piece, log):
            return [(hull(a, grid, piece, log)[0], hull(b, grid, piece, log)[1])
                    for a, b in zip(low[:n], high)] + theta + switch

        after = now + ticks
        # Latch timeline: off needs no crossing yet, on needs a certain crossing.
        for j in range(m):
            if naive:
                need(status[j] == "0", "latch", "the simplified model has no latch")
                continue
            if quiet[j]:
                try:
                    hold(step_box, [guards[j]], lambda _, r: r[1] < 0, "latch")
                    clear[j] = after
                except Reject:
                    quiet[j] = False
            if status[j] == "0":
                need(after <= clear[j] + delays[j], "latch", "claimed off after a possible crossing")
            elif status[j] == "1":
                need(latched[j] is not None and now >= latched[j] + delays[j], "latch",
                     "claimed on before a certain crossing")
        # Slope claims on the whole step.
        slopes = tape.spread(step_box(0, 0))[1]
        letters_of = tube["patterns"][index]
        need(len(letters_of) == 2 * (n + 1), "shape", "pattern size")
        wide = [[(b - a) << lift for a, b in zip(low[j], high[j])] for j in range(n)]
        wide += [[b - a + 1] for a, b in theta + switch]
        curves = [(([v << lift for v in low[j]], 0, 0), ([v << lift for v in high[j]], 0, 0)) for j in range(n)]
        curves += ends + [(([a], 0, 0), ([b], 0, 0)) for a, b in switch]
        scale = Fraction(ticks, total) * model.horizon
        used, cache = 0, {}
        for face, letters in enumerate(letters_of):
            i, top = face >> 1, face & 1
            need(type(letters) is str and len(letters) == n + k + m and set(letters) <= set("LHlh"),
                 "shape", "letters")
            pay = [0]
            for j, letter in enumerate(letters):
                allowance = 0
                if letter in "lh":
                    need(used < len(extra), "shape", "missing offset")
                    allowance, used = abs(whole(extra[used])), used + 1
                if j == i and i < n:
                    need(letter == ("H" if top else "L"), "monotone", "a face must use its own bound")
                    continue
                dl, dh = slopes[field[i]].get(j, (0, 0))
                wrong = -dl if (letter in "Hh") == (top == 1) else dh
                need(max(0, wrong) <= allowance << (P - off_bits), "monotone",
                     "slope sign claim fails for input " + str(j) + " of row " + str(i))
                if allowance:
                    # Round each coefficient towards a larger penalty.
                    # All powers of local time are nonnegative.
                    fee = [-(-allowance * v >> off_bits) for v in wide[j]]
                    pay = [(pay[s] if s < len(pay) else 0) + (fee[s] if s < len(fee) else 0)
                           for s in range(max(len(pay), len(fee)))]
            corner = letters.upper()
            if corner not in cache:
                cache[corner] = tape.curve([curves[j][c == "H"] for j, c in enumerate(corner)])
            flow = tm_add(cache[corner][field[i]], (pay, 0, 0), 1 if top else -1)
            flow = ([v * scale.numerator // scale.denominator for v in flow[0]],
                    flow[1] * scale.numerator // scale.denominator + 1,
                    flow[2] * scale.numerator // scale.denominator + DEG + 2)
            edge = (rate_of([v << lift for v in (high if top else low)[i]]), 0, 0)
            margin = tm_add(edge, flow, -1) if top else tm_add(flow, edge, -1)
            need(least(margin) > 0, "defect", "row " + str(i) + (" upper" if top else " lower")
                 + " at tick " + str(now))
        need(used == len(extra), "shape", "unused offsets")
        hold(step_box, controls, lambda w, r: up(model.ranges[w][0]) <= r[0] and r[1] <= down(model.ranges[w][1]),
             "control")
        if goal == "safe":
            hold(step_box, safe, lambda _, r: r[0] >= 0, "safety")
        lo, hi = [sum(v) for v in low], [sum(v) for v in high]
        now = after
        node_box = [(a << lift, b << lift) for a, b in zip(lo[:n], hi)] + theta + [(0, UNIT)] * m
        for j in range(m):
            if latched[j] is None and not quiet[j] and sharp(tape, guards[j], node_box)[0] >= 0:
                latched[j] = now
    need(all(a <= b for a, b in zip(lo, hi)), "order", "final node is inverted")
    if goal == "unsafe":
        need(any(sharp(tape, node, node_box)[1] < 0 for node in safe), "violation", "no certain violation")
        return None
    need(now == total, "horizon", "the tube stops early")
    if naive:
        return None
    t, node = model.scalar(model.raw["objective"]["terminal"])
    a, b = sharp(t, node, node_box)
    return Fraction((lo[n] << lift) + a, UNIT), Fraction((hi[n] << lift) + b, UNIT)


# ----------------------------------------------- polynomial normal form, bounds

class Normal:
    """Expanded polynomials over variables and opaque transcendental atoms."""

    def __init__(self, names):
        self.names = names
        self.atoms = []
        self.index = {}

    def atom(self, *key):
        if key not in self.index:
            self.index[key] = len(self.atoms)
            self.atoms.append(key)
        return {((self.index[key], 1),): Fraction(1)}

    @staticmethod
    def plus(a, b, factor=1):
        out = dict(a)
        for key, v in b.items():
            out[key] = out.get(key, 0) + factor * v
        return {key: v for key, v in out.items() if v}

    def product(self, a, b):
        out = {}
        for x, v in a.items():
            for y, w in b.items():
                powers = dict(x)
                for atom, e in y:
                    powers[atom] = powers.get(atom, 0) + e
                key = tuple(sorted(powers.items()))
                out[key] = out.get(key, 0) + v * w
        return {key: v for key, v in out.items() if v}

    def read(self, tree):
        if type(tree) is int or (type(tree) is str and RATIO.match(tree)):
            return {(): q(tree)} if q(tree) else {}
        if type(tree) is str:
            target = self.names[tree]
            return self.atom("var", target[0]) if type(target) is tuple else self.read(target)
        need(type(tree) is list, "number", "not an exact rational: " + repr(tree))
        head = tree[0]
        if head == "pow":
            out, base = {(): Fraction(1)}, self.read(tree[1])
            for _ in range(whole(tree[2])):
                out = self.product(out, base)
            return out
        parts = [self.read(t) for t in tree[1:]]
        if head == "+" or head == "*":
            out = parts[0]
            for part in parts[1:]:
                out = self.plus(out, part) if head == "+" else self.product(out, part)
            return out
        if head == "-":
            return self.plus(parts[0], parts[1], -1)
        if head == "neg":
            return self.plus({}, parts[0], -1)
        if head == "/":
            if set(parts[1]) == {()}:
                return self.plus({}, parts[0], 1 / parts[1][()])
            return self.product(parts[0], self.atom("inv", tuple(sorted(parts[1].items()))))
        need(head in ("exp", "sin", "cos"), "spec", "unknown operator")
        return self.atom(head, tuple(sorted(parts[0].items())))

    def affine(self, form):
        """Variables of degree at most one that occur in no opaque atom."""
        blocked = set()

        def visit(items, inside):
            for key, _ in items:
                for a, e in key:
                    kind, body = self.atoms[a]
                    if kind != "var":
                        visit(body, True)
                    elif inside or e > 1:
                        blocked.add(body)

        visit(form.items(), False)
        return {body for kind, body in self.atoms if kind == "var"} - blocked

    def lower(self, form):
        """Write a normal form onto a fresh tape."""
        tape, place = Tape(), {}

        def emit(items):
            total = tape.constant(Fraction(0))
            for key, v in items:
                node = tape.constant(v)
                for a, e in key:
                    if a not in place:
                        kind, body = self.atoms[a]
                        if kind == "var":
                            place[a] = tape.put("v", body)
                        elif kind == "inv":
                            place[a] = tape.put("/", tape.constant(Fraction(1)), emit(body))
                        else:
                            place[a] = tape.put(kind, emit(body))
                    node = tape.put("*", node, tape.put("^", place[a], e) if e > 1 else place[a])
                total = tape.put("+", total, node)
            return total

        return tape, emit(sorted(form.items()))


def never_positive(tape, node, region, code, affine=()):
    """Prove a formula is at most zero on a box, or raise with a reason.

    A formula affine in one variable peaks at an end of its range, so such a
    variable is replaced by its two end values instead of being bisected.
    """
    stack, visited = [region], 0
    while stack:
        box = list(stack.pop())
        visited += 1
        need(visited < 200000, code, "bound not resolved")
        val, der = tape.spread(box)
        if val[node][1] <= 0:
            continue
        base, fee, worst = list(box), 0, (0, None)
        for j, (dl, dh) in der[node].items():
            a, b = box[j]
            if a == b:
                continue
            mid = a + b >> 1
            cost, at = min((max(0, dh) * (b - a), a), (max(0, -dl) * (b - a), b),
                           (max(dh, -dl, 0) * (b - mid), mid))
            base[j] = at, at
            if cost == 0:
                # The maximum occurs on this face by the signed derivative
                # test, so all descendants may keep this coordinate fixed.
                box[j] = base[j]
            fee += cost
            worst = max(worst, (cost, j), key=lambda e: e[0])
        low, high = tape.spread(base, False)[0][node]
        if high - (-fee >> P) <= 0:
            continue
        need(low <= 0, code, "a point violates the inequality")
        need(worst[1] is not None, code, "a corner is not resolved")
        a, b = box[worst[1]]
        halves = ((a, a), (b, b)) if worst[1] in affine else ((a, a + b >> 1), (a + b >> 1, b))
        for part in halves:
            stack.append(box[:worst[1]] + [part] + box[worst[1] + 1:])
    return visited


# -------------------------------------------------------------- the obligations

class Case:
    """One specification with one certificate."""

    def __init__(self, raw, cert):
        self.model, self.cert, self.raw = Model(raw), cert, raw
        self.slot = self.model.params.index(raw["tasks"]["cliff"]["parameter"])

    def along(self, a, b):
        box = [list(e) for e in self.model.nominal]
        box[self.slot] = [a, b]
        return box

    def names(self):
        out = [("shape",), ("invariance",), ("nominal",), ("tube", "screen", "naive_tube")]
        out += [("tube", "cliff", "safe_tube"), ("tube", "cliff", "unsafe_tube")]
        for side in ("safe_side", "unsafe_side"):
            out += [("tube", "cliff", side, i) for i in range(len(self.cert["cliff"][side]))]
        out += [("cell", i) for i in range(len(self.cert["envelope"]["cells"]))]
        for which in ("nominal", "box"):
            out += [("value", which), ("terminal", which)]
            pieces = len(self.cert["ceiling"][which]["nodes"]) - 1
            out += [("residual", which, s, e) for s in range(pieces) for e in (0, 1)]
        return out

    def weight(self, name):
        """Rough cost of an obligation, used only to order the work."""
        if name[0] == "tube":
            node = self.cert
            for key in name[1:]:
                node = node[key]
            return len(node["steps"])
        return {"residual": 150, "cell": 100}.get(name[0], 50)

    def run(self, name):
        return getattr(self, "check_" + name[0])(*name[1:])

    # Structure: hashes, bracket width, coverage of sweeps and parameter box.
    def check_shape(self):
        cert, task, model = self.cert, self.raw["tasks"], self.model
        need(cert["schema"] == "universal-cert-bundle/1", "shape", "schema")
        need(cert["spec_sha256"] == seal(self.raw), "hash", "certificate is for another specification")
        need(cert["body_sha256"] == seal({k: v for k, v in cert.items() if k != "body_sha256"}), "hash", "body")
        for key, top in (("grid_bits", P - 20), ("offset_bits", 40), ("ticks", 1 << 40), ("order", 5)):
            need(0 < whole(cert[key]) <= top, "shape", key)
        need(cert["order"] == 5, "shape", "only quintic tubes are supported")
        cliff, wanted = cert["cliff"], q(task["cliff"]["max_relative_width"])
        safe, bad = q(cliff["safe_at"]), q(cliff["unsafe_at"])
        need(cliff["parameter"] == task["cliff"]["parameter"], "claim", "cliff parameter")
        need(safe != bad and abs(safe - bad) <= wanted * max(abs(safe), abs(bad)), "bracket", "too wide")
        left, right = (q(v) for v in task["cliff"]["range"])
        need(left <= min(safe, bad) and max(safe, bad) <= right, "bracket", "outside the task range")
        gap = q(task["cliff"]["sweep_gap"])
        need(0 <= gap < 1, "sweep", "invalid sweep gap")
        for side, at, other in (("safe_side", safe, bad), ("unsafe_side", bad, safe)):
            away = 1 if at > other else -1
            near, outer = at + away * abs(at) * gap, right if away > 0 else left
            pieces = sorted([q(v) for v in t["box"][self.slot]] for t in cliff[side])
            if (outer - near) * away <= 0:
                need(not pieces, "sweep", "unexpected pieces")
                continue
            need(all(a < b for a, b in pieces), "sweep", "empty or reversed piece")
            edges = [min(near, outer)] + [b for _, b in pieces]
            need(pieces and [a for a, _ in pieces] == edges[:-1] and edges[-1] == max(near, outer), "sweep",
                 "pieces of the " + side + " leave a gap")
        cells = [[[q(v) for v in e] for e in c["box"]] for c in cert["envelope"]["cells"]]
        area = Fraction(0)
        for i, cell in enumerate(cells):
            need(len(cell) == model.k, "shape", "cell size")
            for (a, b), (c, d) in zip(cell, model.theta):
                need(c <= a < b <= d, "partition", "cell leaves the box")
            area += math.prod(b - a for a, b in cell)
            for other in cells[:i]:
                need(any(b <= c or d <= a for (a, b), (c, d) in zip(cell, other)), "partition", "cells overlap")
        need(area == math.prod(b - a for a, b in model.theta), "partition", "cells do not fill the box")
        need(q(cert["envelope"]["gain"]) >= q(task["envelope"]["min_gain"]) >= 0, "gain", "below the required gain")
        for which, box in (("nominal", model.nominal), ("box", model.theta)):
            c = cert["ceiling"][which]
            need([[q(v) for v in e] for e in c["box"]] == [list(e) for e in box], "ceiling-box", which)
            nodes = [q(v) for v in c["nodes"]]
            need(nodes[0] == 0 and nodes[-1] == model.horizon and all(a < b for a, b in zip(nodes, nodes[1:])),
                 "shape", "time nodes")
            need(len(c["levels"]) == len(nodes) and len(c["prices"]) == len(nodes) - 1 == whole(task["ceiling"]["segments"]), "shape", "ceiling rows")
            q(c["value"])
            words = task["ceiling"]["template"]
            need(all(len(row) == len(words) for row in c["levels"]), "shape", "ceiling columns")
            for row in c["levels"]:
                for coefficient in row:
                    q(coefficient)
            need(all(q(v) >= 0 for row in c["prices"] for v in row), "price", "negative multiplier")
            need(all(len(row) == len(self.limits()) for row in c["prices"]), "shape", "price columns")

    def check_tube(self, part, key, index=None):
        cliff = self.cert["cliff"]
        tube = self.cert[part][key] if index is None else self.cert[part][key][index]
        task = self.raw["tasks"]["cliff"]
        if part == "screen":
            bad, safe = q(cliff["unsafe_at"]), q(cliff["safe_at"])
            a, b = (q(v) for v in tube["box"][self.slot])
            need(a <= bad <= b, "screen", "the screen does not cover the unsafe state")
            need(self.raw["tasks"]["screen"]["law"] == task["law"], "claim", "screen law")
            return check_tube(self.model, self.cert, tube, task["law"], "safe", True, self.along(a, b))
        goal = "safe" if key.startswith("safe") else "unsafe"
        if index is None:
            box = self.along(*[q(cliff[goal + "_at"])] * 2)
        else:
            box = self.along(*(q(v) for v in tube["box"][self.slot]))
        return check_tube(self.model, self.cert, tube, task["law"], goal, False, box)

    def check_cell(self, index):
        cell, task = self.cert["envelope"]["cells"][index], self.raw["tasks"]["envelope"]
        box = [[q(v) for v in e] for e in cell["box"]]
        good = check_tube(self.model, self.cert, cell["candidate"], task["candidate"], "safe", False, box)
        base = check_tube(self.model, self.cert, cell["baseline"], task["baseline"], "safe", False, box)
        need(base[0] > 0 and good[0] > 0 and good[0] >= (1 + q(self.cert["envelope"]["gain"])) * base[1], "gain", "cell gain")
        return good[0]

    def check_nominal(self):
        task = self.raw["tasks"]
        low = check_tube(self.model, self.cert, self.cert["envelope"]["nominal"], task["envelope"]["candidate"],
                         "safe", False, self.model.nominal)[0]
        cap = q(self.cert["ceiling"]["nominal"]["value"])
        need(0 < low <= cap, "ratio", "nonpositive reward or inconsistent ceiling")
        ratio = low / cap
        need(q(task["ceiling"]["min_ratio"]) <= ratio <= 1, "ratio", "controller to ceiling ratio")
        return ratio

    def region(self, box):
        model = self.model
        sides = model.domain + [list(e) for e in box] + [[Fraction(0), Fraction(1)]] * model.m + model.ranges
        return [(down(a), up(b)) for a, b in sides]

    def normal(self, extra=None):
        names = {s: (j,) for j, s in enumerate(self.model.symbols + self.model.controls)}
        names.update(self.raw["definitions"])
        names.update(extra or {})
        return Normal(names)

    def limits(self):
        """Extra formulas that are nonnegative along admissible motions."""
        out = [e["expr"] for e in self.raw["safety"]]
        for e in self.raw["latches"]:
            if q(e["delay"]) == 0:
                out.append(["neg", ["*", ["-", "1", e["name"]], e["guard"]]])
        return out

    # The state box is closed under every admissible control where so declared.
    def check_invariance(self):
        # The normal form may cancel a reciprocal. Check the unexpanded
        # formulas on the full free-control box before relying on cancellation.
        t = Tape()
        names = {s: (t.put("v", j),) for j, s in enumerate(self.model.symbols + self.model.controls)}
        names.update(self.raw["definitions"])
        for expr in (list(self.raw["dynamics"].values()) + list(self.raw["objective"].values())
                     + [m["guard"] for m in self.raw["latches"]] + self.model.safety()):
            t.read(expr, names)
        t.spread(self.region(self.model.theta), False)
        count = 0
        for i, s in enumerate(self.model.raw["states"]):
            for side in ("lower", "upper"):
                if s[side]["role"] != "invariant":
                    continue
                form = self.normal({s["name"]: s[side]["value"]})
                tree = self.raw["dynamics"][s["name"]]
                poly = form.read(["neg", tree] if side == "lower" else tree)
                tape, node = form.lower(poly)
                count += never_positive(tape, node, self.region(self.model.theta), "invariance",
                                        form.affine(poly))
        box = [(0, 0)] * self.model.n + [(down(a), up(b)) for a, b in self.model.theta] + [(0, 0)] * self.model.m
        for s in self.model.raw["states"]:
            for tree in (["-", s["lower"]["value"], s["initial"]], ["-", s["initial"], s["upper"]["value"]]):
                tape, node = self.model.scalar(tree)
                need(sharp(tape, node, box)[1] <= 0, "invariance", "initial state outside the box")
        return count

    def value_tree(self, row):
        words = self.raw["tasks"]["ceiling"]["template"]
        return ["+", "0"] + [["*", v] + word for v, word in zip(row, words)]

    def check_residual(self, which, s, end):
        c, words = self.cert["ceiling"][which], self.raw["tasks"]["ceiling"]["template"]
        step = q(c["nodes"][s + 1]) - q(c["nodes"][s])
        slope = [str((q(b) - q(a)) / step) for a, b in zip(c["levels"][s], c["levels"][s + 1])]
        tree = ["+", self.raw["objective"]["running"], self.value_tree(slope)]
        for v, word in zip(c["levels"][s + end], words):
            for at, name in enumerate(word):
                tree.append(["*", v] + word[:at] + word[at + 1:] + [self.raw["dynamics"][name]])
        tree += [["*", v, e] for v, e in zip(c["prices"][s], self.limits())]
        form = self.normal()
        poly = form.read(tree)
        tape, node = form.lower(poly)
        return never_positive(tape, node, self.region([[q(v) for v in e] for e in c["box"]]), "residual",
                              form.affine(poly))

    def check_terminal(self, which):
        c = self.cert["ceiling"][which]
        form = self.normal()
        tape, node = form.lower(form.read(["-", self.raw["objective"]["terminal"], self.value_tree(c["levels"][-1])]))
        return never_positive(tape, node, self.region([[q(v) for v in e] for e in c["box"]]), "terminal")

    def check_value(self, which):
        c = self.cert["ceiling"][which]
        form = self.normal({s["name"]: s["initial"] for s in self.raw["states"]})
        q(c["value"])
        tape, node = form.lower(form.read(["-", self.value_tree(c["levels"][0]), c["value"]]))
        return never_positive(tape, node, self.region([[q(v) for v in e] for e in c["box"]]), "ceiling-value")


# ------------------------------------------------------------ negative controls

def reseal(raw, cert):
    cert["spec_sha256"] = seal(raw)
    cert.pop("body_sha256", None)
    cert["body_sha256"] = seal(cert)


def controls_for(raw, cert):
    """Tampered pairs, resealed so that hashes alone cannot reject them.

    Yields (label, specification, certificate, obligation, expected codes).
    """
    def fresh():
        return copy.deepcopy(raw), copy.deepcopy(cert)

    def flip(letters):
        return "".join({"L": "H", "H": "L", "l": "h", "h": "l"}[c] for c in letters)

    s, c = fresh()
    tube = c["envelope"]["cells"][0]["candidate"]
    n = len(raw["states"])
    tube["patterns"] = [[(flip(p[:f >> 1]) + p[f >> 1] + flip(p[(f >> 1) + 1:])) if f >> 1 < n else flip(p)
                         for f, p in enumerate(row)] for row in tube["patterns"]]
    yield "broken monotonicity: corners reversed", s, c, ("cell", 0), {"monotone"}
    s, c = fresh()
    c["cliff"]["safe_tube"]["start"][0][0] += 1 << 30
    yield "boundary jump: tube starts above the initial state", s, c, ("tube", "cliff", "safe_tube"), {"initial"}
    s, c = fresh()
    c["cliff"]["safe_tube"]["steps"][2][4][0] += 1 << 16
    yield "boundary jump: lower face lifted inside a step", s, c, ("tube", "cliff", "safe_tube"), {"defect"}
    s, c = fresh()
    c["envelope"]["cells"][0]["candidate"]["start"].reverse()
    c["envelope"]["cells"][0]["candidate"]["start"][0][0] += 1
    c["envelope"]["cells"][0]["candidate"]["start"][1][0] -= 1
    yield "invalid enclosure: lower and upper exchanged", s, c, ("cell", 0), {"initial", "order"}
    s, c = fresh()
    step = c["cliff"]["safe_tube"]["steps"][1][4]
    order = c["order"]
    for i in range(n):
        for d in range(order):
            a, b = 2 * i * order + d, (2 * i + 1) * order + d
            step[a] = step[b] = step[a] + step[b] >> 1
    yield "invalid enclosure: one step collapsed to its midline", s, c, ("tube", "cliff", "safe_tube"), {"defect"}
    s, c = fresh()
    del c["cliff"]["safe_tube"]["steps"][-1]
    yield "truncated tube", s, c, ("tube", "cliff", "safe_tube"), {"horizon"}
    s, c = fresh()
    for step in c["cliff"]["unsafe_tube"]["steps"]:
        step[1] = "0" * len(step[1])
    yield "latch trip erased", s, c, ("tube", "cliff", "unsafe_tube"), {"latch"}
    s, c = fresh()
    del c["envelope"]["cells"][1]
    yield "partition with a missing cell", s, c, ("shape",), {"partition"}
    s, c = fresh()
    edge = c["envelope"]["cells"][0]["box"][0]
    edge[1] = str(q(edge[1]) - Fraction(1, 10 ** 9))
    yield "partition with a hairline gap", s, c, ("shape",), {"partition"}
    s, c = fresh()
    c["ceiling"]["nominal"], c["ceiling"]["box"] = c["ceiling"]["box"], c["ceiling"]["nominal"]
    yield "swapped ceilings", s, c, ("shape",), {"ceiling-box"}
    s, c = fresh()
    c["ceiling"]["box"]["levels"].reverse()
    yield "ceiling multipliers reversed in time", s, c, ("residual", "box", 4, 0), {"residual"}
    s, c = fresh()
    c["ceiling"]["box"]["value"] = str(q(c["ceiling"]["box"]["value"]) - Fraction(1, 1000))
    yield "ceiling value lowered", s, c, ("value", "box"), {"ceiling-value"}
    s, c = fresh()
    k = c["cliff"]
    k["safe_at"], k["unsafe_at"] = k["unsafe_at"], k["safe_at"]
    k["safe_tube"], k["unsafe_tube"] = k["unsafe_tube"], k["safe_tube"]
    k["safe_tube"]["goal"], k["unsafe_tube"]["goal"] = "safe", "unsafe"
    yield "cliff sides exchanged", s, c, ("tube", "cliff", "unsafe_tube"), {"violation"}
    s, c = fresh()
    c["envelope"]["gain"] = str(q(c["envelope"]["gain"]) + 1)
    yield "gain inflated", s, c, ("cell", 0), {"gain"}
    s, c = fresh()
    first = s["states"][0]["name"]
    s["dynamics"][first] = ["*", "101/100", s["dynamics"][first]]
    yield "dynamics changed by one percent", s, c, ("tube", "cliff", "safe_tube"), {"defect", "monotone"}
    s, c = fresh()
    c["cliff"]["safe_tube"]["law"] = "another"
    yield "wrong control law", s, c, ("tube", "cliff", "safe_tube"), {"claim"}
    s, c = fresh()
    c["ceiling"]["nominal"]["value"] = 3.5
    yield "floating point number", s, c, ("value", "nominal"), {"number"}
    if cert["ceiling"]["nominal"]["prices"][0]:
        s, c = fresh()
        c["ceiling"]["nominal"]["prices"][0][0] = "-1"
        yield "negative multiplier", s, c, ("shape",), {"price"}


CASES = {}


def attempt(job):
    key, name = job
    try:
        result = CASES[key].run(name)
        return key, name, None, str(result) if isinstance(result, Fraction) else result
    except Reject as exc:
        return key, name, str(exc.args[0]), " ".join(str(a) for a in exc.args[1:])
    except (KeyError, IndexError, TypeError, ValueError) as exc:
        return key, name, "malformed", type(exc).__name__


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    here = os.path.dirname(os.path.abspath(__file__))
    parser.add_argument("--specs", default=os.path.join(here, "specs"))
    parser.add_argument("--certs", default=os.path.join(here, "certs"))
    parser.add_argument("--jobs", type=int, default=min(14, os.cpu_count() or 1))
    parser.add_argument("--skip-controls", action="store_true")
    parser.add_argument("--report", help="write the outcome of every control to this JSON file")
    args = parser.parse_args()
    domains = sorted(f[:-10] for f in os.listdir(args.certs) if f.endswith(".cert.json"))
    if not domains:
        print("REJECT no certificates found")
        return 1
    expected, jobs = {}, []
    for domain in domains:
        try:
            raw = read_json(os.path.join(args.specs, domain + ".json"))
            cert = read_json(os.path.join(args.certs, domain + ".cert.json"))
            CASES[domain] = Case(raw, cert)
            jobs += [(domain, name) for name in CASES[domain].names()]
        except (Reject, KeyError, TypeError, ValueError, OSError) as exc:
            print("REJECT " + domain + " " + type(exc).__name__ + " " + str(exc))
            return 1
        if not args.skip_controls:
            for label, s, c, name, codes in controls_for(raw, cert):
                reseal(s, c)
                CASES[domain, label] = Case(s, c)
                expected[domain, label] = codes
                jobs.append(((domain, label), name))
    jobs.sort(key=lambda job: -CASES[job[0]].weight(job[1]))
    with multiprocessing.get_context("fork").Pool(args.jobs) as pool:
        results = list(pool.imap_unordered(attempt, jobs, chunksize=1))
    failures, summary, report = 0, {d: [0, 0] for d in domains}, []
    ratios = {}
    for key, name, code, note in sorted(results, key=str):
        if key in summary:
            summary[key][0] += 1
            if code is not None:
                failures += 1
                print("REJECT " + key + " " + str(name) + " " + code + ": " + note)
            elif name[0] == "nominal":
                ratios[key] = Fraction(note)
        else:
            caught = code in expected[key]
            summary[key[0]][1] += caught
            failures += not caught
            report.append({"domain": key[0], "control": key[1], "rejected": caught, "reason": code, "detail": note})
            if not caught:
                print("CONTROL SURVIVED " + str(key) + " " + str(code) + " " + str(note))
    for domain in domains:
        good, caught = summary[domain]
        text = "obligations " + str(good) + ", controls rejected " + str(caught)
        if domain in ratios:
            text += ", nominal controller reaches at least " + str(ratios[domain] * 10000 // 100) + "% of the ceiling"
        print(domain + ": " + text)
    if args.report:
        with open(args.report, "w", encoding="utf-8") as handle:
            json.dump(report, handle, indent=1, sort_keys=True)
            handle.write("\n")
    print("VERIFIED" if not failures else "REJECTED with " + str(failures) + " failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
