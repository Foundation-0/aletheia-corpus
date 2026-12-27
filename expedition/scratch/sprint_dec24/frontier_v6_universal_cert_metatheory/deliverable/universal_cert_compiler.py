#!/usr/bin/env python3
"""Compile a symbolic system description into an exact rational certificate.

The input is a JSON description of a coupled nonlinear system with latching
guards. The output is one certificate holding four kinds of evidence: a
screening failure, a threshold bracket, a gap-free parameter partition and a
performance ceiling. All arithmetic uses int and Fraction. Nothing in this file
depends on a particular physical domain: names come only from the input.

Fixed-point convention: an int v at precision PREC denotes v / 2**PREC. Tube
coefficients are stored at the coarser precision GRID.
"""
import argparse
import hashlib
import heapq
import json
import os
import pickle
import re
import sys
from fractions import Fraction

PREC = 60
ONE = 1 << PREC
GRID = 40
SHIFT = PREC - GRID
OFFGRID = 20
TICKS = 1 << 20
ORDER = 5
GUARD_ULPS = 64
MAX_STEPS = 500
RATIONAL = re.compile(r"-?[0-9]+(/[1-9][0-9]*)?\Z")


class CompileError(Exception):
    """The specification is malformed or cannot be certified."""


class TubeFailure(Exception):
    """An enclosure could not be completed for the requested goal."""


# ---------------------------------------------------------------- exact input

def no_float(text):
    raise CompileError("decimal literal in input: " + text)


def load_json(text):
    def checked_dict(pairs):
        data = dict(pairs)
        if len(pairs) != len(data):
            raise CompileError("duplicate JSON member")
        return data
    return json.loads(text, parse_float=no_float, parse_constant=no_float, object_pairs_hook=checked_dict)


def rat(value):
    if isinstance(value, bool) or not isinstance(value, (int, str)):
        raise CompileError("expected a rational, got " + repr(value))
    if isinstance(value, str) and not RATIONAL.match(value):
        raise CompileError("malformed rational " + repr(value))
    return Fraction(value)


def floor_at(q, bits):
    return (q.numerator << bits) // q.denominator


def ceil_at(q, bits):
    return -((-q.numerator << bits) // q.denominator)


def text(q):
    q = Fraction(q)
    if q.denominator == 1:
        return str(q.numerator)
    return str(q.numerator) + "/" + str(q.denominator)


# ------------------------------------------------ hash-consed expression graph

class Graph:
    """Shared expression graph with light simplification and derivatives."""

    def __init__(self):
        self.op = []
        self.args = []
        self.index = {}
        self.dmemo = {}

    def make(self, op, *args):
        key = (op, args)
        if key not in self.index:
            self.index[key] = len(self.op)
            self.op.append(op)
            self.args.append(args)
        return self.index[key]

    def const(self, q):
        return self.make("const", Fraction(q))

    def var(self, slot):
        return self.make("var", slot)

    def value(self, n):
        return self.args[n][0] if self.op[n] == "const" else None

    def add(self, a, b):
        x, y = self.value(a), self.value(b)
        if x is not None and y is not None:
            return self.const(x + y)
        if x == 0:
            return b
        if y == 0:
            return a
        return self.make("add", min(a, b), max(a, b))

    def neg(self, a):
        x = self.value(a)
        if x is not None:
            return self.const(-x)
        if self.op[a] == "neg":
            return self.args[a][0]
        return self.make("neg", a)

    def mul(self, a, b):
        x, y = self.value(a), self.value(b)
        if x is not None and y is not None:
            return self.const(x * y)
        if x == 0 or y == 0:
            return self.const(0)
        if x == 1:
            return b
        if y == 1:
            return a
        if x == -1:
            return self.neg(b)
        if y == -1:
            return self.neg(a)
        if self.op[a] == "neg":
            return self.neg(self.mul(self.args[a][0], b))
        if self.op[b] == "neg":
            return self.neg(self.mul(a, self.args[b][0]))
        return self.make("mul", min(a, b), max(a, b))

    def div(self, a, b):
        x, y = self.value(a), self.value(b)
        if y == 0:
            raise CompileError("division by the constant zero")
        if y is not None:
            return self.mul(a, self.const(Fraction(1, y)))
        if x == 0:
            return a
        return self.make("div", a, b)

    def ipow(self, a, n):
        if n == 0:
            return self.const(1)
        half = self.ipow(a, n >> 1)
        square = self.mul(half, half)
        return self.mul(square, a) if n & 1 else square

    def unary(self, op, a):
        if self.value(a) == 0:
            return self.const(0 if op == "sin" else 1)
        return self.make(op, a)

    def diff(self, n, slot):
        key = (n, slot)
        if key in self.dmemo:
            return self.dmemo[key]
        op, args = self.op[n], self.args[n]
        if op == "const":
            r = self.const(0)
        elif op == "var":
            r = self.const(1 if args[0] == slot else 0)
        elif op == "add":
            r = self.add(self.diff(args[0], slot), self.diff(args[1], slot))
        elif op == "neg":
            r = self.neg(self.diff(args[0], slot))
        elif op == "mul":
            a, b = args
            if a == b:
                r = self.mul(self.const(2), self.mul(a, self.diff(a, slot)))
            else:
                r = self.add(self.mul(self.diff(a, slot), b), self.mul(a, self.diff(b, slot)))
        elif op == "div":
            a, b = args
            da, db = self.diff(a, slot), self.diff(b, slot)
            # Written so that a Hill quotient keeps a sign-definite derivative.
            top = self.add(self.mul(da, b), self.neg(self.mul(a, db)))
            r = self.div(self.simplify_quotient(top, a, b, da, db), self.mul(b, b))
        elif op == "exp":
            r = self.mul(n, self.diff(args[0], slot))
        elif op == "sin":
            r = self.mul(self.unary("cos", args[0]), self.diff(args[0], slot))
        else:
            r = self.neg(self.mul(self.unary("sin", args[0]), self.diff(args[0], slot)))
        self.dmemo[key] = r
        return r

    def simplify_quotient(self, top, a, b, da, db):
        """Cancel the shared product when b = a + r and r does not vary."""
        if self.op[b] == "add" and a in self.args[b] and da == db:
            rest = self.args[b][0] if self.args[b][1] == a else self.args[b][1]
            return self.mul(da, rest)
        return top


# --------------------------------------------------------- elementary functions

def exp_nonneg(v):
    """Lower and upper fixed-point bounds for exp(v / 2**PREC), v >= 0."""
    halvings = max(0, v.bit_length() - PREC + 4)
    work = PREC + halvings + 16
    unit = 1 << work
    y = v << (work - PREC - halvings)
    lo = hi = tlo = thi = unit
    for n in range(1, 40):
        tlo = (tlo * y >> work) // n
        thi = -((-(thi * y) >> work) // n)
        lo += tlo
        hi += thi
        if thi <= 2:
            break
    else:
        raise CompileError("exponential series did not converge")
    hi += 2 * thi
    for _ in range(halvings):
        lo = lo * lo >> work
        hi = -(-(hi * hi) >> work)
    drop = work - PREC
    return lo >> drop, -(-hi >> drop)


def exp_point(v):
    if v >= 0:
        return exp_nonneg(v)
    lo, hi = exp_nonneg(-v)
    return (ONE << PREC) // hi, -(-(ONE << PREC) // lo)


PI_LO = Fraction(314159265358979323846264338327950288, 10 ** 35)
PI_HI = PI_LO + Fraction(1, 10 ** 35)


def trig_point(v):
    """Bounds for (sin, cos) of v / 2**PREC by alternating series, |x| <= 8."""
    if abs(v) > 8 * ONE:
        raise CompileError("angle outside the supported range [-8, 8]")
    extra = 24
    work = PREC + extra
    x = v << extra
    out = []
    for first, start in ((x, 1), (1 << work, 0)):
        term, total, n = first, first, start
        while abs(term) > 1 or n < 10:
            if n >= 128:
                raise CompileError("trigonometric series did not converge")
            term = -(term * x * x) // (((n + 1) * (n + 2)) << (2 * work))
            total += term
            n += 2
        # Each floor adds below one unit, amplified by less than exp(8) < 2**12.
        slack = 1 << 20
        out.append((max(-ONE, (total - slack) >> extra), min(ONE, -(-(total + slack) >> extra))))
    return out


# Brackets of the extrema of sin (index 0) and cos (index 1), with their sign.
EXTREMA = [[], []]
for _k in range(-6, 7):
    for _cosine, _centre in ((1, Fraction(_k)), (0, Fraction(2 * _k + 1, 2))):
        _ends = sorted((_centre * PI_LO, _centre * PI_HI))
        EXTREMA[_cosine].append((floor_at(_ends[0], PREC), ceil_at(_ends[1], PREC), _k % 2 == 0))
TRIG_MEMO = {}


def trig_cached(v):
    if v not in TRIG_MEMO:
        if len(TRIG_MEMO) > 4096:
            TRIG_MEMO.clear()
        TRIG_MEMO[v] = trig_point(v)
    return TRIG_MEMO[v]


def trig_interval(lo, hi, cosine):
    """Range of sin or cos on [lo, hi] using bracketed locations of extrema."""
    which = 1 if cosine else 0
    a, b = trig_cached(lo)[which], trig_cached(hi)[which]
    low, high = min(a[0], b[0]), max(a[1], b[1])
    for left, right, peak in EXTREMA[which]:
        if right >= lo and left <= hi:
            if peak:
                high = ONE
            else:
                low = -ONE
    return low, high


# ------------------------------------------------ interval evaluation of graphs

def imul(a, b, c, d):
    if a >= 0:
        if c >= 0:
            return a * c, b * d
        if d <= 0:
            return b * c, a * d
        return b * c, b * d
    if b <= 0:
        if c >= 0:
            return a * d, b * c
        if d <= 0:
            return b * d, a * c
        return a * d, a * c
    if c >= 0:
        return a * d, b * d
    if d <= 0:
        return b * c, a * c
    return min(a * d, b * c), max(a * c, b * d)


class IntervalProgram:
    """Straight interval evaluation of selected graph nodes over a box."""

    def __init__(self, graph, outputs):
        seen = set()
        stack = list(outputs)
        while stack:
            n = stack.pop()
            if n in seen:
                continue
            seen.add(n)
            if graph.op[n] not in ("const", "var"):
                stack.extend(graph.args[n])
        place = {}
        self.code = []
        for n in sorted(seen):
            op, args = graph.op[n], graph.args[n]
            place[n] = len(self.code)
            if op == "const":
                q = args[0]
                self.code.append((0, floor_at(q, PREC), ceil_at(q, PREC)))
            elif op == "var":
                self.code.append((1, args[0], 0))
            else:
                kind = {"add": 2, "neg": 3, "mul": 4, "div": 5, "exp": 6, "sin": 7, "cos": 8}[op]
                self.code.append((kind, place[args[0]], place[args[-1]]))
        self.outputs = [place[n] for n in outputs]

    def run(self, lo, hi):
        L, H = [], []
        for kind, i, j in self.code:
            if kind == 4:
                a, b = L[i], H[i]
                if i == j:
                    if a >= 0:
                        l, h = a * a, b * b
                    elif b <= 0:
                        l, h = b * b, a * a
                    else:
                        l, h = 0, max(a * a, b * b)
                else:
                    l, h = imul(a, b, L[j], H[j])
                L.append(l >> PREC)
                H.append(-(-h >> PREC))
            elif kind == 2:
                L.append(L[i] + L[j])
                H.append(H[i] + H[j])
            elif kind == 1:
                L.append(lo[i])
                H.append(hi[i])
            elif kind == 0:
                L.append(i)
                H.append(j)
            elif kind == 3:
                L.append(-H[i])
                H.append(-L[i])
            elif kind == 5:
                c, d = L[j], H[j]
                if c <= 0 <= d:
                    raise TubeFailure("denominator may vanish")
                a, b = L[i], H[i]
                if d < 0:
                    a, b, c, d = -b, -a, -d, -c
                L.append((a << PREC) // (d if a >= 0 else c))
                H.append(-((-b << PREC) // (c if b >= 0 else d)))
            elif kind == 6:
                if H[i] > 64 * ONE:
                    raise TubeFailure("exponent too large")
                L.append(exp_point(L[i])[0])
                H.append(exp_point(H[i])[1])
            else:
                l, h = trig_interval(L[i], H[i], kind == 8)
                L.append(l)
                H.append(h)
        return [(L[p], H[p]) for p in self.outputs]


# ----------------------------------------------------- specification to system

class Spec:
    """Validated view of the input description."""

    def __init__(self, raw):
        if raw.get("schema") != "universal-cert-ir/1":
            raise CompileError("unknown schema")
        self.raw = raw
        self.states = raw["states"]
        self.params = raw["parameters"]
        self.controls = raw["controls"]
        self.latches = raw["latches"]
        self.names = [e["name"] for e in self.states + self.params + self.latches + self.controls]
        if len(set(self.names) | set(raw["definitions"])) != len(self.names) + len(raw["definitions"]):
            raise CompileError("duplicate symbol")
        self.horizon = rat(raw["horizon"])
        self.n = len(self.states)
        self.k = len(self.params)
        self.m = len(self.latches)
        self.delays = [rat(e["delay"]) for e in self.latches]
        self.nominal = [rat(p["nominal"]) for p in self.params]
        self.box = [(rat(p["box"][0]), rat(p["box"][1])) for p in self.params]
        self.ranges = [(rat(c["range"][0]), rat(c["range"][1])) for c in self.controls]
        self.domain = [(rat(s["lower"]["value"]), rat(s["upper"]["value"])) for s in self.states]
        self.roles = [(s["lower"]["role"], s["upper"]["role"]) for s in self.states]
        if any(type(x) is not str or not re.fullmatch("[A-Za-z_][A-Za-z_0-9]*", x)
               for x in self.names + list(raw["definitions"])):
            raise CompileError("invalid symbol")
        if self.horizon <= 0 or any(d < 0 for d in self.delays):
            raise CompileError("invalid time")
        if any(v not in ("safety", "invariant") for pair in self.roles for v in pair):
            raise CompileError("invalid state role")
        if any(a > b for a, b in self.ranges + self.domain) or any(
                a >= b or not a <= t <= b for (a, b), t in zip(self.box, self.nominal)):
            raise CompileError("invalid domain or nominal value")
        states = {x["name"] for x in self.states}
        controls = {x["name"] for x in self.controls}
        if any(set(law) != controls for law in raw["laws"].values()):
            raise CompileError("wrong law keys")
        if any(set(raw[f]) != states for f in ("dynamics", "naive_dynamics")):
            raise CompileError("wrong field keys")
        check = Graph()
        param = {p["name"]: check.var(j) for j, p in enumerate(self.params)}
        for state in self.states:
            self.build(check, state["initial"], param)
        plain = {**param, **{x["name"]: check.var(self.k+j) for j, x in enumerate(self.states)}}
        for expr in ([e["guard"] for e in self.latches] + [e["expr"] for e in raw["safety"]]
                     + [raw["objective"]["terminal"]] + [v for law in raw["laws"].values() for v in law.values()]):
            self.build(check, expr, plain)
        if "tasks" in raw:
            task = raw["tasks"]
            if task["screen"]["law"] != task["cliff"]["law"]:
                raise CompileError("screen and threshold laws differ")
            if any(type(w) is not list or not set(w) <= states for w in task["ceiling"]["template"]):
                raise CompileError("basis must use state monomials")
            grid = task["envelope"]["grid"]
            if len(grid) != self.k or any(type(j) is not int or j <= 0 for j in grid):
                raise CompileError("invalid initial partition")
            if not 0 <= rat(task["cliff"]["sweep_gap"]) < 1 or rat(task["cliff"]["max_relative_width"]) <= 0:
                raise CompileError("invalid sweep or bracket")
            if rat(task["envelope"]["min_gain"]) < 0:
                raise CompileError("negative gain target")

    def symbols(self, graph):
        return {name: graph.var(i) for i, name in enumerate(self.names)}

    def build(self, graph, tree, env, busy=()):
        """Translate a JSON expression tree. env maps symbols to graph nodes."""
        if isinstance(tree, int) and not isinstance(tree, bool):
            return graph.const(tree)
        if isinstance(tree, str):
            if RATIONAL.match(tree):
                return graph.const(rat(tree))
            if tree in env:
                return env[tree]
            if tree in self.raw["definitions"] and tree not in busy:
                return self.build(graph, self.raw["definitions"][tree], env, busy + (tree,))
            raise CompileError("unknown or circular symbol " + tree)
        if not isinstance(tree, list) or len(tree) < 2:
            raise CompileError("malformed expression")
        head = tree[0]
        if head == "pow":
            if len(tree) != 3 or type(tree[2]) is not int or not 0 <= tree[2] <= 64:
                raise CompileError("pow needs a small nonnegative integer exponent")
            return graph.ipow(self.build(graph, tree[1], env, busy), tree[2])
        args = [self.build(graph, t, env, busy) for t in tree[1:]]
        if head in ("+", "*"):
            total = args[0]
            for a in args[1:]:
                total = graph.add(total, a) if head == "+" else graph.mul(total, a)
            return total
        if head == "-" and len(args) == 2:
            return graph.add(args[0], graph.neg(args[1]))
        if head == "/" and len(args) == 2:
            return graph.div(args[0], args[1])
        if head == "neg" and len(args) == 1:
            return graph.neg(args[0])
        if head in ("exp", "sin", "cos") and len(args) == 1:
            return graph.unary(head, args[0])
        raise CompileError("unknown operator " + repr(head))


class ClosedLoop:
    """Vector field under one control law, extended by the running objective."""

    def __init__(self, spec, law, naive=False):
        self.spec = spec
        self.law = law
        self.naive = naive
        g = self.graph = Graph()
        symbols = spec.symbols(g)
        plain = {k: v for k, v in symbols.items() if k not in {c["name"] for c in spec.controls}}
        laws = spec.raw["laws"][law]
        env = dict(plain)
        self.controls = []
        for c in spec.controls:
            env[c["name"]] = spec.build(g, laws[c["name"]], plain)
            self.controls.append(env[c["name"]])
        source = spec.raw["naive_dynamics" if naive else "dynamics"]
        self.field = [spec.build(g, source[s["name"]], env) for s in spec.states]
        self.field.append(g.const(0) if naive else spec.build(g, spec.raw["objective"]["running"], env))
        self.dim = spec.n + 1
        self.inputs = spec.n + spec.k + spec.m
        self.guards = [spec.build(g, e["guard"], plain) for e in spec.latches]
        self.safety = []
        for i, (lower, upper) in enumerate(spec.roles):
            x = g.var(i)
            if lower == "safety":
                self.safety.append(g.add(x, g.const(-spec.domain[i][0])))
            if upper == "safety":
                self.safety.append(g.add(g.const(spec.domain[i][1]), g.neg(x)))
        self.safety += [spec.build(g, e["expr"], plain) for e in spec.raw["safety"]]
        self.initial = [spec.build(g, s["initial"], plain) for s in spec.states]
        self.partials = [[g.diff(f, j) for j in range(self.inputs)] for f in self.field]
        zero = g.const(0)
        self.wild = [[p == zero for p in row] for row in self.partials]
        flat = [p for row in self.partials for p in row]
        self.jacobian = IntervalProgram(g, flat)
        self.monitor = [RangeBound(g, e, self.inputs) for e in self.controls]
        self.guard_bound = [RangeBound(g, e, self.inputs) for e in self.guards]
        self.safe_bound = [RangeBound(g, e, self.inputs) for e in self.safety]
        self.start = IntervalProgram(g, self.initial)
        self.jets = JetProgram(g, self.field)
        self.plans = {}


class RangeBound:
    """Expression range over a box, sharpened where the gradient has a sign."""

    def __init__(self, graph, node, inputs):
        self.value = IntervalProgram(graph, [node])
        slopes = [(j, graph.diff(node, j)) for j in range(inputs)]
        slopes = [(j, d) for j, d in slopes if graph.value(d) != 0]
        self.slots = [j for j, _ in slopes]
        self.gradient = IntervalProgram(graph, [d for _, d in slopes])

    def __call__(self, lo, hi):
        base = self.value.run(lo, hi)[0]
        if not self.slots:
            return base
        slopes = self.gradient.run(lo, hi)
        al, ah, bl, bh = list(lo), list(hi), list(lo), list(hi)
        for j, (dl, dh) in zip(self.slots, slopes):
            if dl >= 0:
                ah[j], bl[j] = al[j], bh[j]
            elif dh <= 0:
                al[j], bh[j] = ah[j], bl[j]
        return (max(base[0], self.value.run(al, ah)[0][0]),
                min(base[1], self.value.run(bl, bh)[0][1]))


# ------------------------------------------------- truncated Taylor arithmetic

class JetProgram:
    """Taylor coefficients of graph nodes along polynomial input curves.

    Coefficients are midpoint and radius pairs. With radii disabled the same
    code performs the unvalidated recursion that proposes tube polynomials.
    """

    def __init__(self, graph, outputs):
        self.graph = graph
        self.outputs = outputs

    def schedule(self, wanted):
        g = self.graph
        seen = set()
        stack = [self.outputs[i] for i in wanted]
        while stack:
            n = stack.pop()
            if n not in seen:
                seen.add(n)
                if g.op[n] not in ("const", "var"):
                    stack.extend(g.args[n])
        place, code = {}, []
        for n in sorted(seen):
            op, args = g.op[n], g.args[n]
            place[n] = len(code)
            if op == "const":
                lo, hi = floor_at(args[0], PREC), ceil_at(args[0], PREC)
                code.append(("const", lo, hi - lo))
            elif op == "var":
                code.append(("var", args[0], 0))
            else:
                a, b = args[0], args[-1]
                if op == "mul" and g.op[b] == "const":
                    a, b = b, a
                if op == "mul" and g.op[a] == "const":
                    op = "scale"
                code.append((op, place[a], place[b]))
        return code, {i: place[self.outputs[i]] for i in wanted}


def jet_start(code):
    return [([], []) for _ in code], {}


def jet_advance(code, table, aux, inputs, m, radii):
    """Append coefficient m for every scheduled node."""
    for pos, (op, i, j) in enumerate(code):
        M, R = table[pos]
        if op == "var":
            M.append(inputs[i][0][m])
            R.append(inputs[i][1][m] if radii else 0)
        elif op == "const":
            M.append(i if m == 0 else 0)
            R.append(j if m == 0 else 0)
        elif op == "add":
            M.append(table[i][0][m] + table[j][0][m])
            R.append(table[i][1][m] + table[j][1][m])
        elif op == "neg":
            M.append(-table[i][0][m])
            R.append(table[i][1][m])
        elif op == "scale":
            c, cr = table[i][0][0], table[i][1][0]
            x, xr = table[j][0][m], table[j][1][m]
            M.append(c * x >> PREC)
            R.append(((abs(c) + cr) * xr + cr * abs(x) >> PREC) + 2 if radii else 0)
        elif op == "mul":
            am, ar = table[i]
            bm, br = table[j]
            mid = rad = 0
            for a, x, b, y in zip(am, ar, reversed(bm), reversed(br)):
                mid += a * b
                if radii:
                    rad += (abs(a) + x) * y + x * abs(b)
            M.append(mid >> PREC)
            R.append((rad >> PREC) + 2 if radii else 0)
        elif op == "div":
            am, ar = table[i]
            bm, br = table[j]
            mid, rad = am[m] << PREC, ar[m] << PREC
            for s in range(1, m + 1):
                mid -= bm[s] * M[m - s]
                if radii:
                    rad += (abs(bm[s]) + br[s]) * R[m - s] + br[s] * abs(M[m - s])
            if m == 0:
                b0, r0 = bm[0], br[0]
                if abs(b0) <= r0:
                    raise TubeFailure("denominator may vanish")
                aux[pos] = abs(b0) - r0
            q = mid // bm[0]
            M.append(q)
            # |n/b - n0/b0| <= (|n - n0| + |n0/b0| |b - b0|) / |b|
            R.append((rad + (abs(q) + 1) * br[0]) // aux[pos] + 2 if radii else 0)
        elif op == "exp":
            am, ar = table[i]
            if m == 0:
                if am[0] + ar[0] > 64 * ONE:
                    raise TubeFailure("exponent too large")
                lo, hi = exp_point(am[0] - ar[0])[0], exp_point(am[0] + ar[0])[1]
                M.append(lo + hi >> 1)
                R.append((hi - lo >> 1) + 1 if radii else 0)
            else:
                mid = rad = 0
                for s in range(1, m + 1):
                    mid += s * am[s] * M[m - s]
                    if radii:
                        rad += s * ((abs(am[s]) + ar[s]) * R[m - s] + ar[s] * abs(M[m - s]))
                M.append((mid >> PREC) // m)
                R.append((rad >> PREC) // m + 3 if radii else 0)
        else:
            am, ar = table[i]
            if m == 0:
                aux[pos] = ([], [])
                other = aux[pos]
                for cosine, dest in ((op == "cos", (M, R)), (op != "cos", other)):
                    lo, hi = trig_interval(am[0] - ar[0], am[0] + ar[0], cosine)
                    dest[0].append(lo + hi >> 1)
                    dest[1].append((hi - lo >> 1) + 1 if radii else 0)
            else:
                other = aux[pos]
                pair = []
                for (dm, dr) in (other, (M, R)):
                    mid = rad = 0
                    for s in range(1, m + 1):
                        mid += s * am[s] * dm[m - s]
                        if radii:
                            rad += s * ((abs(am[s]) + ar[s]) * dr[m - s] + ar[s] * abs(dm[m - s]))
                    pair.append(((mid >> PREC) // m, (rad >> PREC) // m + 3 if radii else 0))
                # sin' = cos and cos' = -sin
                sign = -1 if op == "cos" else 1
                M.append(sign * pair[0][0])
                R.append(pair[0][1])
                other[0].append(-sign * pair[1][0])
                other[1].append(pair[1][1])


BINOMIAL = [[1]]
for _row in range(12):
    _last = BINOMIAL[-1]
    BINOMIAL.append([1] + [_last[_i] + _last[_i + 1] for _i in range(len(_last) - 1)] + [1])


BERN_SCALE = 1
for _value in BINOMIAL[ORDER]:
    BERN_SCALE *= Fraction(_value, BERN_SCALE).numerator
BERN = [[BINOMIAL[i][l] * (BERN_SCALE // BINOMIAL[ORDER][l]) for l in range(i + 1)]
        for i in range(ORDER + 1)]


def bernstein_range(coeffs):
    """Integer range of a degree ORDER polynomial on [0, 1]."""
    values = [sum(w * c for w, c in zip(row, coeffs)) for row in BERN]
    return min(values) // BERN_SCALE, -(-max(values) // BERN_SCALE)


def range_jet(coeffs):
    """Midpoint-radius Taylor coefficients valid at every base point in [0, 1]."""
    mids, rads = [], []
    for m in range(ORDER + 1):
        if m == 0:
            lo, hi = bernstein_range(coeffs)
        else:
            lo = hi = coeffs[m]
            for l in range(m + 1, ORDER + 1):
                step = BINOMIAL[l][m] * coeffs[l]
                if step < 0:
                    lo += step
                else:
                    hi += step
        lo, hi = lo << SHIFT, hi << SHIFT
        mids.append(lo + hi >> 1)
        rads.append(hi - lo >> 1)
    return mids, rads


# ------------------------------------------------------------ enclosure tubes

def choose_pattern(loop, jac):
    """Pick corners and offsets that realise the decomposition function.

    Each face gets one letter per input. L or H names the corner bound. Lower
    case marks an input whose partial has no definite sign: the face then also
    pays an offset equal to a one-sided slope bound times the tube width. Only a
    state owns its face: the objective row has no self coordinate to exempt.
    """
    inputs, unit = loop.inputs, 1 << (PREC - OFFGRID)
    corners, offsets = [], []
    for i in range(loop.dim):
        for upper in (False, True):
            letters, extra = [], {}
            for j in range(inputs):
                lo, hi = jac[i * inputs + j]
                if j == i < loop.spec.n:
                    letters.append("H" if upper else "L")
                elif loop.wild[i][j]:
                    letters.append(".")
                elif lo >= 0:
                    letters.append("H" if upper else "L")
                elif hi <= 0:
                    letters.append("L" if upper else "H")
                else:
                    down = lo // unit
                    down += down // 8 - 1
                    up = -(-hi // unit)
                    up += up // 8 + 1
                    if -down <= up:
                        letters.append("h" if upper else "l")
                        extra[j] = down
                    else:
                        letters.append("l" if upper else "h")
                        extra[j] = up
            corners.append(letters)
            offsets.append(extra)
    groups = []
    for letters in corners:
        for g in groups:
            if all(a == "." or b == "." or a.upper() == b for a, b in zip(letters, g)):
                for j, a in enumerate(letters):
                    if a != ".":
                        g[j] = a.upper()
                break
        else:
            groups.append([a.upper() for a in letters])
    out = []
    for letters in corners:
        for g in groups:
            if all(a == "." or a.upper() == b for a, b in zip(letters, g)):
                out.append("".join((b if b != "." else "L") if a == "." else a
                                   for a, b in zip(letters, g)))
                break
    return tuple(out), offsets


def pattern_valid(loop, jac, pattern, offsets):
    inputs, unit = loop.inputs, 1 << (PREC - OFFGRID)
    for i in range(loop.dim):
        for upper in (0, 1):
            face = 2 * i + upper
            for j, a in enumerate(pattern[face]):
                if j == i < loop.spec.n:
                    continue
                lo, hi = jac[i * inputs + j]
                if a in "LH":
                    rising = (a == "H") == (upper == 1)
                    if (lo < 0) if rising else (hi > 0):
                        return False
                elif (a == "h") == (upper == 1):
                    if offsets[face][j] * unit > min(lo, 0):
                        return False
                elif offsets[face][j] * unit < max(hi, 0):
                    return False
    return True


class Step:
    """One accepted or attempted tube segment."""

    def __init__(self, ticks, status, lo, hi):
        self.ticks, self.status, self.lo, self.hi = ticks, status, lo, hi


class TubeBuilder:
    """Adaptive construction of a polynomial enclosure for one parameter box."""

    def __init__(self, loop, box, goal, drift_bits):
        self.loop, self.goal = loop, goal
        self.box = box
        self.plo = [floor_at(a, PREC) for a, _ in box]
        self.phi = [ceil_at(b, PREC) for _, b in box]
        self.span = loop.spec.horizon
        self.drift = 1 << (GRID - drift_bits)
        self.latches = 0 if loop.naive else loop.spec.m
        self.steps = []
        self.patterns = {}

    def plan(self, pattern):
        plans = self.loop.plans
        if pattern not in plans:
            groups = {}
            for face, letters in enumerate(pattern):
                groups.setdefault(letters.upper(), []).append(face)
            plans[pattern] = [(corner, faces) + self.loop.jets.schedule(sorted({f >> 1 for f in faces}))
                              for corner, faces in groups.items()]
        return plans[pattern]

    def latch_bounds(self, status):
        lo = [ONE if s == "1" else 0 for s in status]
        hi = [0 if s == "0" else ONE for s in status]
        return lo, hi

    def scaled(self, value, ticks):
        """value * h, where h is the step length in time units."""
        return value * ticks * self.span.numerator // (TICKS * self.span.denominator)

    def recursion(self, start_lo, start_hi, ticks, status, pattern, offsets, slack):
        loop, n = self.loop, self.loop.spec.n
        lo, hi = [[v] for v in start_lo], [[v] for v in start_hi]
        slo, shi = self.latch_bounds(status)
        clo = [([v] + [0] * ORDER, None) for v in self.plo + slo]
        chi = [([v] + [0] * ORDER, None) for v in self.phi + shi]
        wlo = [([v << SHIFT], None) for v in start_lo[:n]] + clo
        whi = [([v << SHIFT], None) for v in start_hi[:n]] + chi
        plan = self.plan(pattern)
        runs = []
        for corner, faces, code, place in plan:
            curves = [whi[j] if a == "H" else wlo[j] for j, a in enumerate(corner)]
            table, aux = jet_start(code)
            runs.append((faces, code, place, table, aux, curves))
        for m in range(ORDER):
            fresh = {}
            for faces, code, place, table, aux, curves in runs:
                jet_advance(code, table, aux, curves, m, False)
                for face in faces:
                    value = table[place[face >> 1]][0][m]
                    for j, off in offsets[face].items():
                        gap = whi[j][0][m] - wlo[j][0][m]
                        rising = (pattern[face][j] == "h") == (face & 1 == 1)
                        # base minus slope * width on the side being protected
                        sign = 1 if (face & 1 == 0) == rising else -1
                        value += sign * off * gap >> OFFGRID
                    c = self.scaled(value, ticks) // (m + 1)
                    c = (c + (1 << (SHIFT - 1))) >> SHIFT
                    if m == 0:
                        c += slack[face] if face & 1 else -slack[face]
                    fresh[face] = c
            for face, c in fresh.items():
                i = face >> 1
                (hi if face & 1 else lo)[i].append(c)
                if i < n:
                    (whi if face & 1 else wlo)[i][0].append(c << SHIFT)
        return lo, hi

    def remainder(self, lo, hi, ticks, status, pattern, offsets):
        """Certified size of the order ORDER term each face must absorb."""
        n = self.loop.spec.n
        slo, shi = self.latch_bounds(status)
        zeros = [0] * ORDER
        wlo = [range_jet(c) for c in lo[:n]] + [([v] + zeros, [0] + zeros) for v in self.plo + slo]
        whi = [range_jet(c) for c in hi[:n]] + [([v] + zeros, [0] + zeros) for v in self.phi + shi]
        need = [0] * (2 * self.loop.dim)
        for corner, faces, code, place in self.plan(pattern):
            curves = [whi[j] if a == "H" else wlo[j] for j, a in enumerate(corner)]
            table, aux = jet_start(code)
            for m in range(ORDER + 1):
                jet_advance(code, table, aux, curves, m, True)
            for face in faces:
                mid, rad = table[place[face >> 1]]
                worst = mid[ORDER] + rad[ORDER] if face & 1 else rad[ORDER] - mid[ORDER]
                for j, off in offsets[face].items():
                    if j < n:
                        gap = (hi[j][ORDER] - lo[j][ORDER]) << SHIFT
                        worst += abs(off * gap) >> OFFGRID
                worst = max(0, self.scaled(worst, ticks) >> SHIFT)
                need[face] = worst + worst // 16 + GUARD_ULPS
        return need

    def domain_box(self, lo, hi, status):
        n = self.loop.spec.n
        slo, shi = self.latch_bounds(status)
        blo = [bernstein_range(c)[0] << SHIFT for c in lo[:n]] + self.plo + slo
        bhi = [bernstein_range(c)[1] << SHIFT for c in hi[:n]] + self.phi + shi
        return blo, bhi

    def node_box(self, lo, hi, status):
        n = self.loop.spec.n
        slo, shi = self.latch_bounds(status)
        return ([v << SHIFT for v in lo[:n]] + self.plo + slo,
                [v << SHIFT for v in hi[:n]] + self.phi + shi)

    def inside(self, step, sixteenths):
        """Outward node values at a fraction of the step, for event location."""
        lo = [sum(c * Fraction(sixteenths, 1024) ** m for m, c in enumerate(p)) for p in step.lo]
        hi = [sum(c * Fraction(sixteenths, 1024) ** m for m, c in enumerate(p)) for p in step.hi]
        return ([v.numerator // v.denominator for v in lo],
                [-(-v.numerator // v.denominator) for v in hi])

    def attempt(self, start_lo, start_hi, ticks, status):
        """Propose a step for independent replay, or request a shorter step."""
        limit = max(4 * GUARD_ULPS, self.drift * ticks // TICKS)
        slack = [min(limit, v * 5 // 4 + GUARD_ULPS) for v in self.predict(ticks)]
        pattern, offsets = self.hint(start_lo, start_hi, status)
        for _ in range(6):
            lo, hi = self.recursion(start_lo, start_hi, ticks, status, pattern, offsets, slack)
            blo, bhi = self.domain_box(lo, hi, status)
            if any(b - a > 4 * ONE for a, b in zip(blo[:self.loop.spec.n], bhi)):
                return None
            jac = self.loop.jacobian.run(blo, bhi)
            if not pattern_valid(self.loop, jac, pattern, offsets):
                pattern, offsets = choose_pattern(self.loop, jac)
                continue
            need = self.remainder(lo, hi, ticks, status, pattern, offsets)
            if any(a > limit for a in need):
                return None
            if all(a <= b for a, b in zip(need, slack)):
                step = Step(ticks, status, lo, hi)
                step.pattern, step.offsets, step.need, step.jac = pattern, offsets, need, jac
                step.box = (blo, bhi)
                step.limit = limit
                return step
            slack = [max(b, min(limit, a * 5 // 4 + GUARD_ULPS)) for a, b in zip(need, slack)]
        return None

    def predict(self, ticks):
        if not self.steps:
            return [0] * (2 * self.loop.dim)
        last = self.steps[-1]
        ratio = Fraction(ticks, last.ticks) ** (ORDER + 1)
        return [a * ratio.numerator // ratio.denominator for a in last.need]

    def hint(self, lo, hi, status):
        if self.steps and self.steps[-1].status == status:
            jac = self.steps[-1].jac
        else:
            jac = self.loop.jacobian.run(*self.node_box(lo, hi, status))
        return choose_pattern(self.loop, jac)

    def run(self):
        loop, spec = self.loop, self.loop.spec
        start = loop.start.run([0] * spec.n + self.plo + [0] * spec.m,
                               [0] * spec.n + self.phi + [0] * spec.m)
        lo = [a >> SHIFT for a, _ in start] + [0]
        hi = [-(-b >> SHIFT) for _, b in start] + [0]
        self.start = (lo, hi)
        delays = [Fraction(d, self.span) * TICKS for d in spec.delays]
        first = [None] * self.latches
        last = [None] * self.latches
        now, ticks, crossing = 0, TICKS >> 7, set()
        while now < TICKS:
            if len(self.steps) >= MAX_STEPS or ticks < 1:
                raise TubeFailure("step budget exhausted")
            size = min(ticks, TICKS - now)
            status = ["0"] * spec.m
            for m in range(self.latches):
                begin = first[m] if first[m] is not None else (now if m in crossing else None)
                if last[m] is not None:
                    done = last[m] + delays[m]
                    done = -(-done.numerator // done.denominator)
                    if now >= done:
                        status[m] = "1"
                        continue
                    if now < done:
                        size = min(size, done - now)
                if begin is not None:
                    edge = begin + delays[m]
                    edge = edge.numerator // edge.denominator
                    if now < edge:
                        size = min(size, edge - now)
                    else:
                        status[m] = "*"
            status = "".join(status)
            step = self.attempt(lo, hi, size, status)
            if step is None:
                ticks = size * 5 // 8
                continue
            shorter = None
            for m in range(self.latches):
                if first[m] is None and m not in crossing:
                    if loop.guard_bound[m](*step.box)[1] >= 0:
                        cut = self.locate(step, m, False)
                        shorter = min(shorter or size, size * cut // 1024 - 1)
                        if shorter < 2:
                            crossing.add(m)
                elif last[m] is None and m in crossing and first[m] is None:
                    cut = self.locate(step, m, True)
                    if cut is not None and size * cut // 1024 + 2 < size * 3 // 4:
                        shorter = min(shorter or size, size * cut // 1024 + 2)
            if shorter is not None:
                if shorter >= 2:
                    keep = ticks
                    step = self.attempt(lo, hi, shorter, status) or step
                    if step.ticks != shorter:
                        ticks = shorter
                        continue
                    ticks = keep
                    if any(first[m] is None and m not in crossing
                           and loop.guard_bound[m](*step.box)[1] >= 0 for m in range(self.latches)):
                        ticks = max(1, shorter * 3 // 4)
                        continue
                else:
                    continue
            # Only the final proposal is a candidate for emission. Intermediate
            # recursions can start with insufficient slack and inverted faces.
            if any(bernstein_range([b - a for a, b in zip(l, u)])[0] < 0
                   for l, u in zip(step.lo, step.hi)):
                raise TubeFailure("cannot certify ordered faces")
            for bound, (a, b) in zip(loop.monitor, spec.ranges):
                u = bound(*step.box)
                if u[0] < ceil_at(a, PREC) or u[1] > floor_at(b, PREC):
                    raise TubeFailure("control law leaves its admissible range")
            if self.goal == "safe":
                for bound in loop.safe_bound:
                    if bound(*step.box)[0] < 0:
                        raise TubeFailure("safety not certified")
            for m in range(self.latches):
                if m in crossing and first[m] is None:
                    first[m] = now
            now += step.ticks
            self.steps.append(step)
            lo, hi = [sum(p) for p in step.lo], [sum(p) for p in step.hi]
            node = self.node_box(lo, hi, "0" * spec.m)
            for m in range(self.latches):
                if last[m] is None and first[m] is not None and loop.guard_bound[m](*node)[0] >= 0:
                    last[m] = now
            if self.goal == "unsafe" and any(b(*node)[1] < 0 for b in loop.safe_bound):
                self.finish = (now, lo, hi)
                return self
            load = max(Fraction(a - GUARD_ULPS, step.limit) for a in step.need)
            if step.ticks >= ticks:
                if load < Fraction(1, 64):
                    ticks = ticks * 3 // 2
                elif load < Fraction(1, 6):
                    ticks = ticks * 5 // 4
                elif load > Fraction(3, 4):
                    ticks = ticks * 7 // 8
            ticks = min(ticks, TICKS >> 3)
        if self.goal == "unsafe":
            raise TubeFailure("no certain violation within the horizon")
        self.finish = (now, lo, hi)
        return self

    def locate(self, step, m, certain):
        """Bisect for the crossing of guard m inside a step, in 1/1024 units."""
        bound = self.loop.guard_bound[m]
        a, b = 0, 1024
        zeros = "0" * self.loop.spec.m
        if certain:
            if bound(*self.node_box(*self.inside(step, b), zeros))[0] < 0:
                return None
            while b - a > 1:
                mid = a + b >> 1
                if bound(*self.node_box(*self.inside(step, mid), zeros))[0] >= 0:
                    b = mid
                else:
                    a = mid
            return b
        while b - a > 1:
            mid = a + b >> 1
            if bound(*self.node_box(*self.inside(step, mid), zeros))[1] < 0:
                a = mid
            else:
                b = mid
        return a

    def objective(self):
        """Certified range of the accumulated objective at the final time."""
        _, lo, hi = self.finish
        spec, g = self.loop.spec, self.loop.graph
        env = {k: v for k, v in spec.symbols(g).items() if k not in {c["name"] for c in spec.controls}}
        node = spec.build(g, spec.raw["objective"]["terminal"], env)
        end = RangeBound(g, node, spec.n + spec.k)(*self.node_box(lo, hi, "0" * spec.m))
        return Fraction((lo[-1] << SHIFT) + end[0], ONE), Fraction((hi[-1] << SHIFT) + end[1], ONE)

    def record(self):
        table, steps = {}, []
        for s in self.steps:
            index = table.setdefault(s.pattern, len(table))
            extra = [s.offsets[f][j] for f, letters in enumerate(s.pattern)
                     for j, a in enumerate(letters) if a in "lh"]
            coeffs = [c for i in range(self.loop.dim) for p in (s.lo[i], s.hi[i]) for c in p[1:]]
            steps.append([s.ticks, s.status, index, extra, coeffs])
        return {"law": self.loop.law, "field": "naive" if self.loop.naive else "coupled",
                "goal": self.goal, "box": [[text(a), text(b)] for a, b in self.box],
                "start": [self.start[0], self.start[1]],
                "patterns": [list(p) for p in table], "steps": steps}


# ----------------------------------------------------------- parallel mapping

def fork_map(function, items, jobs):
    """Deterministic map over forked workers. Results keep the input order."""
    items = list(items)
    jobs = min(jobs, len(items))
    if jobs <= 1:
        return [function(x) for x in items]
    pipes = []
    for w in range(jobs):
        read_end, write_end = os.pipe()
        pid = os.fork()
        if pid == 0:
            code = 1
            try:
                os.close(read_end)
                part = [function(x) for x in items[w::jobs]]
                with os.fdopen(write_end, "wb") as sink:
                    pickle.dump(part, sink)
                code = 0
            finally:
                os._exit(code)
        os.close(write_end)
        pipes.append((pid, read_end))
    out = [None] * len(items)
    broken = False
    for w, (pid, read_end) in enumerate(pipes):
        with os.fdopen(read_end, "rb") as source:
            data = source.read()
        broken = os.waitpid(pid, 0)[1] != 0 or broken
        if not broken:
            out[w::jobs] = pickle.loads(data)
    if broken:
        raise CompileError("a worker process failed")
    return out


# ----------------------------------------------- threshold bracket and screen

def tube(loop, box, goal, bits):
    """Build a tube, retrying with less drift before giving up."""
    failure = None
    for b in bits:
        try:
            return TubeBuilder(loop, box, goal, b).run()
        except TubeFailure as exc:
            failure = exc
    raise failure


class EitherBuilder(TubeBuilder):
    """Point classifier: stops at a certain violation or certifies safety."""

    def run(self):
        self.goal = "unsafe"
        try:
            return TubeBuilder.run(self)
        except TubeFailure:
            clean = sum(s.ticks for s in self.steps) == TICKS and all(
                b(*s.box)[0] >= 0 for s in self.steps for b in self.loop.safe_bound)
            if not clean:
                raise
            self.goal = "safe"
            self.finish = (TICKS, [sum(p) for p in self.steps[-1].lo], [sum(p) for p in self.steps[-1].hi])
            return self


def classify(loop, box):
    for bits in (20, 26):
        try:
            return EitherBuilder(loop, box, "unsafe", bits).run()
        except TubeFailure:
            continue
    return None


def compile_cliff(spec, jobs):
    task = spec.raw["tasks"]["cliff"]
    loop = ClosedLoop(spec, task["law"])
    slot = [p["name"] for p in spec.params].index(task["parameter"])
    left, right = rat(task["range"][0]), rat(task["range"][1])
    wanted = rat(task["max_relative_width"])

    def point(value):
        return [(value, value) if j == slot else (v, v) for j, v in enumerate(spec.nominal)]

    ends = fork_map(lambda v: classify(loop, point(v)), [left, right], jobs)
    if None in ends or ends[0].goal == ends[1].goal:
        raise CompileError("the threshold range does not separate safe from unsafe")
    pair = {ends[0].goal: (left, ends[0]), ends[1].goal: (right, ends[1])}
    fan = 8
    while True:
        a, b = pair["safe"][0], pair["unsafe"][0]
        if abs(a - b) <= wanted * max(abs(a), abs(b)):
            break
        inner = [a + (b - a) * Fraction(i, fan) for i in range(1, fan)]
        found = fork_map(lambda v: classify(loop, point(v)), inner, jobs)
        ladder = [pair["safe"]] + list(zip(inner, found)) + [pair["unsafe"]]
        last_safe = max(i for i, (_, t) in enumerate(ladder) if t is not None and t.goal == "safe")
        first_bad = min(i for i, (_, t) in enumerate(ladder)
                        if i > last_safe and t is not None and t.goal == "unsafe")
        if last_safe == 0 and first_bad == fan:
            raise CompileError("threshold could not be resolved")
        pair = {"safe": ladder[last_safe], "unsafe": ladder[first_bad]}
    outer = {"safe": left if ends[0].goal == "safe" else right,
             "unsafe": left if ends[0].goal == "unsafe" else right}
    sweeps = {}
    direction = 1 if outer["safe"] > outer["unsafe"] else -1
    for goal in ("safe", "unsafe"):
        away = direction if goal == "safe" else -direction
        near = pair[goal][0] + away * abs(pair[goal][0]) * rat(task["sweep_gap"])
        if (outer[goal] - near) * away <= 0:
            sweeps[goal] = []
            continue
        low, high = min(near, outer[goal]), max(near, outer[goal])
        whole = [(low, high) if j == slot else (v, v) for j, v in enumerate(spec.nominal)]

        def trial(box, goal=goal):
            try:
                return tube(loop, box, goal, (18,))
            except TubeFailure:
                return None

        sweeps[goal] = [t.record() for t in partition(whole, trial, jobs, 256)]
    return {"parameter": task["parameter"],
            "safe_at": text(pair["safe"][0]), "unsafe_at": text(pair["unsafe"][0]),
            "safe_tube": pair["safe"][1].record(), "unsafe_tube": pair["unsafe"][1].record(),
            "safe_side": sweeps["safe"], "unsafe_side": sweeps["unsafe"]}, pair["unsafe"][0]


def compile_screen(spec, bad):
    task, cliff = spec.raw["tasks"]["screen"], spec.raw["tasks"]["cliff"]
    loop = ClosedLoop(spec, task["law"], naive=True)
    ends = (rat(cliff["range"][0]), rat(cliff["range"][1]))
    names = [p["name"] for p in spec.params]
    for span in (ends, (bad, bad)):
        box = [span if name == cliff["parameter"] else (v, v) for name, v in zip(names, spec.nominal)]
        try:
            return {"naive_tube": tube(loop, box, "safe", (12, 18)).record()}
        except TubeFailure:
            continue
    raise CompileError("the simplified screen does not approve the unsafe state")


# ------------------------------------------------------- gap-free partitioning

def split(box, reference):
    """Bisect the edge that is longest relative to the reference box."""
    best = max((j for j in range(len(box)) if reference[j][1] > reference[j][0]),
               key=lambda j: (Fraction(box[j][1] - box[j][0], reference[j][1] - reference[j][0]), -j))
    lo, hi = box[best]
    mid = Fraction(lo + hi, 2)
    return [box[:best] + [piece] + box[best + 1:] for piece in ((lo, mid), (mid, hi))]


def lattice(whole, grid):
    """Uniform starting cells, labelled so that output order is deterministic."""
    cells = [((), [])]
    for (a, b), pieces in zip(whole, grid):
        cells = [(path + (i,), box + [(a + (b - a) * Fraction(i, pieces), a + (b - a) * Fraction(i + 1, pieces))])
                 for path, box in cells for i in range(pieces)]
    return cells


def partition(whole, trial, jobs, budget, grid=None):
    """Bisect until trial succeeds on every cell. Returns results in order."""
    done, frontier, spent = [], lattice(whole, grid or [1] * len(whole)), 0
    while frontier:
        spent += len(frontier)
        if spent > budget:
            raise CompileError("partition budget exhausted")
        results = fork_map(lambda e: trial(e[1]), frontier, jobs)
        fresh = []
        for (path, box), result in zip(frontier, results):
            if result is not None:
                done.append((path, result))
            else:
                if all(b == a for a, b in box):
                    raise CompileError("a degenerate cell cannot be certified")
                fresh += [(path + (i,), child) for i, child in enumerate(split(box, whole))]
        frontier = fresh
    done.sort(key=lambda e: e[0])
    return [r for _, r in done]


def compile_envelope(spec, jobs):
    task = spec.raw["tasks"]["envelope"]
    good, base = ClosedLoop(spec, task["candidate"]), ClosedLoop(spec, task["baseline"])
    wanted = 1 + rat(task["min_gain"])

    def trial(box):
        try:
            a = tube(good, box, "safe", (12,))
            b = tube(base, box, "safe", (12,))
        except TubeFailure:
            return None
        low = a.objective()[0]
        baseline, high = b.objective()
        if baseline <= 0 or low <= 0 or low < wanted * high:
            return None
        return a.record(), b.record(), low, high

    cells = partition(list(spec.box), trial, jobs, 2048, task["grid"])
    ratio = min(Fraction(c[2], c[3]) for c in cells)
    centre = tube(good, [(v, v) for v in spec.nominal], "safe", (20,))
    out = {"cells": [{"box": c[0]["box"], "candidate": c[0], "baseline": c[1]} for c in cells],
           "nominal": centre.record(),
           "gain": text(Fraction(floor_at(ratio, 16), 1 << 16) - 1)}
    return out, centre, min(c[2] for c in cells)


# --------------------------------------------------------- performance ceiling

LPBITS = 160


class MultiplierSearch:
    """Dual simplex in high-precision fixed point, with lazily added rows.

    Minimises cost.v subject to a.v <= b. The outcome only proposes
    multipliers, so its rounding carries no proof weight.
    """

    def __init__(self, cost, free, bound):
        n = self.n = len(cost)
        one = self.one = 1 << LPBITS
        self.inverse = [[0] * n for _ in range(n)]
        self.y, self.v = [], []
        for i, c in enumerate(cost):
            sign = 1 if free[i] and c <= 0 else -1
            self.inverse[i][i] = sign * one
            self.y.append(abs(floor_at(Fraction(c), LPBITS)))
            self.v.append(sign * bound * one if free[i] else 0)
        self.fixed = []
        for i in range(n):
            self.fixed.append(([(i, -one)], bound * one if free[i] else 0))
            if free[i]:
                self.fixed.append(([(i, one)], bound * one))

    def excess(self, row):
        return (sum(c * self.v[i] for i, c in row[0]) >> LPBITS) - row[1]

    def enter(self, row):
        n, over = self.n, self.excess(row)
        w = [sum(c * self.inverse[i][j] for i, c in row[0]) >> LPBITS for j in range(n)]
        floor = self.one >> 60
        ratios = [((self.y[j] << LPBITS) // w[j], j) for j in range(n) if w[j] > floor]
        if not ratios:
            raise CompileError("dual template is infeasible")
        p = min(ratios)[1]
        column = [(self.inverse[i][p] << LPBITS) // w[p] for i in range(n)]
        step = (self.y[p] << LPBITS) // w[p]
        for i in range(n):
            line, ci = self.inverse[i], column[i]
            if ci:
                for j in range(n):
                    if w[j]:
                        line[j] -= w[j] * ci >> LPBITS
            line[p] = ci
            self.v[i] -= ci * over >> LPBITS
        for j in range(n):
            self.y[j] = max(0, self.y[j] - (w[j] * step >> LPBITS))
        self.y[p] = step

    def settle(self, pool):
        """Pivot until every pooled row holds to a small tolerance."""
        tolerance = self.one >> 14
        for _ in range(4000):
            over, row = max(((self.excess(r), k) for k, r in enumerate(pool)), default=(0, None))
            side, k = max((self.excess(r), k) for k, r in enumerate(self.fixed))
            if max(over, side) <= tolerance:
                return
            self.enter(pool[row] if over >= side else self.fixed[k])
        raise CompileError("multiplier search did not settle")


class DualProblem:
    """Residual of the Hamilton-Jacobi inequality for one parameter set."""

    def __init__(self, spec, box):
        self.spec, self.box = spec, box
        g = self.graph = Graph()
        symbols = spec.symbols(g)
        plain = {k: v for k, v in symbols.items() if k not in {c["name"] for c in spec.controls}}
        names = [s["name"] for s in spec.states]
        field = [spec.build(g, spec.raw["dynamics"][s], symbols) for s in names]
        running = spec.build(g, spec.raw["objective"]["running"], symbols)
        terminal = spec.build(g, spec.raw["objective"]["terminal"], plain)
        self.template = spec.raw["tasks"]["ceiling"]["template"]
        if self.template[0] != []:
            raise CompileError("the first template entry must be the constant monomial")
        self.basis, self.flow = [], []
        for word in self.template:
            node = g.const(1)
            for name in word:
                node = g.mul(node, symbols[name])
            self.basis.append(node)
            total = g.const(0)
            for i in range(spec.n):
                total = g.add(total, g.mul(g.diff(node, i), field[i]))
            self.flow.append(total)
        limits = [spec.build(g, e["expr"], plain) for e in spec.raw["safety"]]
        for m, latch in enumerate(spec.latches):
            if spec.delays[m] == 0:
                armed = g.add(g.const(1), g.neg(symbols[latch["name"]]))
                limits.append(g.neg(g.mul(armed, spec.build(g, latch["guard"], plain))))
        self.limits = limits
        nz = self.inputs = spec.n + spec.k + spec.m + len(spec.controls)
        self.count, self.extra = len(self.basis), len(limits)
        slope = [g.var(nz + a) for a in range(self.count)]
        level = [g.var(nz + self.count + a) for a in range(self.count)]
        price = [g.var(nz + 2 * self.count + a) for a in range(self.extra)]
        residual = running
        for a in range(self.count):
            residual = g.add(residual, g.mul(slope[a], self.basis[a]))
            residual = g.add(residual, g.mul(level[a], self.flow[a]))
        for a in range(self.extra):
            residual = g.add(residual, g.mul(price[a], limits[a]))
        final = terminal
        for a in range(self.count):
            final = g.add(final, g.neg(g.mul(level[a], self.basis[a])))
        self.residual = SlopeBound(g, residual, nz)
        self.final = SlopeBound(g, final, nz)
        self.sampler = IntervalProgram(g, self.basis + self.flow + limits + [running, terminal])
        self.at_state = IntervalProgram(g, self.basis)
        self.start = IntervalProgram(g, [spec.build(g, s["initial"], plain) for s in spec.states])
        self.region = (spec.domain + list(box) + [(Fraction(0), Fraction(1))] * spec.m + spec.ranges)
        self.low = [floor_at(a, PREC) for a, _ in self.region]
        self.high = [ceil_at(b, PREC) for _, b in self.region]
        curved = self.basis + self.flow + limits + [running, terminal]
        self.bent = [any(g.value(g.diff(g.diff(e, j), j)) != 0 for e in curved) for j in range(nz)]
        self.samples = self.sample()

    def sample(self):
        """Tensor grid used to propose multipliers. It carries no proof weight."""
        points = [[]]
        for j, (a, b) in enumerate(self.region):
            pieces = 0 if a == b else (6 if self.bent[j] and j < self.spec.n else 1)
            axis = [a + (b - a) * Fraction(i, pieces) for i in range(pieces + 1)] if pieces else [a]
            points = [p + [floor_at(v, PREC)] for p in points for v in axis]
        out = []
        for p in points:
            full = p + [0] * (2 * self.count + self.extra)
            out.append([lo >> (PREC - 24) for lo, _ in self.sampler.run(full, full)])
        return out

    def supremum(self, bound, tail, tolerance):
        """Certified upper bound within tolerance of the maximum residual."""
        tlo = [floor_at(q, PREC) for q in tail]
        thi = [ceil_at(q, PREC) for q in tail]
        first = (self.low, self.high)
        top, best, axis = bound(first[0] + tlo, first[1] + thi)
        heap, serial = [(-top, 0, axis, first)], 0
        for _ in range(20000):
            top, _, j, (lo, hi) = heap[0]
            top = -top
            if top - best <= tolerance:
                return top
            heapq.heappop(heap)
            mid = lo[j] + hi[j] >> 1
            for a, b in ((lo, hi[:j] + [mid] + hi[j + 1:]), (lo[:j] + [mid] + lo[j + 1:], hi)):
                up, down, axis = bound(a + tlo, b + thi)
                best = max(best, down)
                serial += 1
                heapq.heappush(heap, (-min(up, top), serial, axis, (a, b)))
        raise CompileError("residual maximum was not resolved")


class SlopeBound:
    """Upper bound of an expression by corner reduction and mean value form."""

    def __init__(self, graph, node, inputs):
        self.inputs = inputs
        slopes = [(j, graph.diff(node, j)) for j in range(inputs)]
        slopes = [(j, d) for j, d in slopes if graph.value(d) != 0]
        self.slots = [j for j, _ in slopes]
        self.value = IntervalProgram(graph, [node])
        self.gradient = IntervalProgram(graph, [d for _, d in slopes])

    def __call__(self, lo, hi):
        """Return (certified upper bound, attained value, slot to bisect).

        Each variable is frozen at whichever base point has the cheapest
        one-sided slope penalty. A definite sign makes that penalty zero.
        """
        slopes = self.gradient.run(lo, hi)
        at, penalty, ranked = list(lo), 0, (-1, 0)
        for j, (dl, dh) in zip(self.slots, slopes):
            width = hi[j] - lo[j]
            if width == 0:
                continue
            mid = lo[j] + hi[j] >> 1
            cost, base = min((max(0, dh) * width, lo[j]), (max(0, -dl) * width, hi[j]),
                             (max(dh, -dl) * (width + 1 >> 1), mid))
            at[j] = base
            penalty -= -cost >> PREC
            ranked = max(ranked, (cost, -j))
        upper = list(at[:self.inputs]) + list(hi[self.inputs:])
        lower = list(at[:self.inputs]) + list(lo[self.inputs:])
        low, high = self.value.run(lower, upper)[0]
        natural = self.value.run(lo, hi)[0][1] if penalty else high
        return min(high + penalty, natural), low, -ranked[1]


def graded_nodes(horizon, pieces):
    """Time nodes clustered at both ends, where multipliers change fastest."""
    out = []
    for k in range(pieces + 1):
        r = Fraction(k, pieces)
        out.append(horizon * r * r * (3 - 2 * r))
    return out


def propose_multipliers(problem, nodes, weight):
    """Joint linear program for all node values and segment prices."""
    count, extra, pieces = problem.count, problem.extra, len(nodes) - 1
    base = count * (pieces + 1)
    free = [True] * base + [False] * (extra * pieces)
    cost = list(weight) + [Fraction(0)] * (len(free) - count)
    search = MultiplierSearch(cost, free, 1 << 12)
    lift = LPBITS - 24
    inverse = [floor_at(Fraction(1, b - a), 40) for a, b in zip(nodes, nodes[1:])]
    pool, known = [], set()

    def build(key):
        s, end, k = key
        smp = problem.samples[k]
        m, flow, limit = smp[:count], smp[count:2 * count], smp[2 * count:2 * count + extra]
        if s == pieces:
            return [(s * count + a, -m[a] << lift) for a in range(count)], -smp[-1] << lift
        early, late = s * count, (s + 1) * count
        row = []
        for a in range(count):
            steep = m[a] * inverse[s] << (lift - 40)
            row.append((early + a, (0 if end else flow[a] << lift) - steep))
            row.append((late + a, (flow[a] << lift if end else 0) + steep))
        row += [(base + s * extra + a, limit[a] << lift) for a in range(extra)]
        return row, -smp[-2] << lift

    for _ in range(60):
        search.settle(pool)
        v = [x >> (LPBITS - 40) for x in search.v]
        fresh = []
        for s in range(pieces + 1):
            level = v[s * count:(s + 1) * count]
            if s == pieces:
                over, k = max(((smp[-1] << 40) - sum(a * b for a, b in zip(level, smp)), k)
                              for k, smp in enumerate(problem.samples))
                fresh.append((over, (s, 0, k)))
                continue
            after = v[(s + 1) * count:(s + 2) * count]
            slope = [(b - a) * inverse[s] >> 40 for a, b in zip(level, after)]
            price = v[base + s * extra:base + (s + 1) * extra]
            for end in (0, 1):
                line = slope + (after if end else level) + price
                over, k = max(((smp[-2] << 40) + sum(a * b for a, b in zip(line, smp)), k)
                              for k, smp in enumerate(problem.samples))
                fresh.append((over, (s, end, k)))
        added = [key for over, key in fresh if over > 1 << 52 and key not in known]
        if not added:
            break
        for key in added:
            known.add(key)
            pool.append(build(key))
    grain = 1 << OFFGRID
    exact = [Fraction((x >> (LPBITS - OFFGRID - 1)) + 1 >> 1, grain) for x in search.v]
    levels = [exact[k * count:(k + 1) * count] for k in range(pieces + 1)]
    prices = [[max(Fraction(0), q) for q in exact[base + k * extra:base + (k + 1) * extra]]
              for k in range(pieces)]
    return levels, prices


def compile_ceiling(spec, box, jobs=1):
    """Synthesise a value function whose residual is certified nonpositive."""
    problem = DualProblem(spec, box)
    nodes = graded_nodes(spec.horizon, spec.raw["tasks"]["ceiling"]["segments"])
    count, extra = problem.count, problem.extra
    lo = [0] * spec.n + problem.low[spec.n:]
    hi = [0] * spec.n + problem.high[spec.n:]
    start = problem.start.run(lo, hi)
    pad = [0] * (2 * count + extra)
    span = problem.at_state.run([a for a, _ in start] + problem.low[spec.n:] + pad,
                                [b for _, b in start] + problem.high[spec.n:] + pad)
    weight = [Fraction(a + b, 2 * ONE) for a, b in span]
    levels, prices = propose_multipliers(problem, nodes, weight)
    tolerance, grain = ONE >> 8, 1 << OFFGRID

    def shift(excess):
        return Fraction(ceil_at(Fraction(excess + tolerance, ONE), OFFGRID), grain)

    # The constant monomial has zero flow, so raising it absorbs any excess, and
    # a common raise of two neighbouring nodes leaves the slope between them
    # unchanged. The segment searches are therefore independent of each other.
    def peak(task):
        s, end = task
        if s == len(nodes) - 1:
            return problem.supremum(problem.final, [Fraction(0)] * count + levels[-1]
                                    + [Fraction(0)] * extra, tolerance)
        slope = [(b - a) * Fraction(1, nodes[s + 1] - nodes[s]) for a, b in zip(levels[s], levels[s + 1])]
        return problem.supremum(problem.residual, slope + levels[s + end] + prices[s], tolerance)

    tasks = [(len(nodes) - 1, 0)] + [(s, end) for s in range(len(nodes) - 1) for end in (0, 1)]
    peaks = dict(zip(tasks, fork_map(peak, tasks, jobs)))
    raised = shift(peaks[tasks[0]])
    levels[-1][0] += raised
    for s in range(len(nodes) - 2, -1, -1):
        excess = max(peaks[(s, 0)], peaks[(s, 1)])
        raised += Fraction(ceil_at((nodes[s + 1] - nodes[s]) * shift(excess), OFFGRID), grain)
        levels[s][0] += raised
    total = sum(max(q * Fraction(a, ONE), q * Fraction(b, ONE)) for q, (a, b) in zip(levels[0], span))
    return {"box": [[text(a), text(b)] for a, b in box],
            "nodes": [text(t) for t in nodes],
            "levels": [[text(q) for q in row] for row in levels],
            "prices": [[text(q) for q in row] for row in prices],
            "value": text(Fraction(ceil_at(total, 24) + 1, 1 << 24))}


# --------------------------------------------------------------------- driver

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


def digest(value):
    return hashlib.sha256(canonical(value).encode()).hexdigest()


def compile_spec(raw, jobs=1):
    """Compile a parsed specification into a certificate dictionary."""
    spec = Spec(raw)
    point = [(v, v) for v in spec.nominal]

    def thresholds(workers):
        cliff, bad = compile_cliff(spec, workers)
        return cliff, compile_screen(spec, bad)

    if jobs >= 12:
        # The envelope and both dual searches are independent of the
        # threshold search. Allocate a fixed share of the requested workers
        # to each part so the longer searches can overlap.
        price_jobs = jobs // 8
        cell_jobs = jobs // 4

        def component(part):
            if part == 0:
                return thresholds(jobs - 2 * price_jobs - cell_jobs)
            if part == 1:
                return compile_envelope(spec, cell_jobs)[0]
            return compile_ceiling(spec, point if part == 2 else list(spec.box), price_jobs)

        (cliff, screen), envelope, nominal, whole = fork_map(component, range(4), 4)
    else:
        cliff, screen = thresholds(jobs)
        envelope = compile_envelope(spec, jobs)[0]
        nominal, whole = fork_map(lambda b: compile_ceiling(spec, b, max(1, jobs // 2)),
                                  [point, list(spec.box)], jobs)
    body = {"schema": "universal-cert-bundle/1", "spec_sha256": digest(raw),
            "grid_bits": GRID, "offset_bits": OFFGRID, "ticks": TICKS, "order": ORDER,
            "screen": screen, "cliff": cliff, "envelope": envelope,
            "ceiling": {"nominal": nominal, "box": whole}}
    body["body_sha256"] = digest(body)
    return body


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("spec")
    parser.add_argument("--out", required=True)
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    sys.setrecursionlimit(10000)
    try:
        with open(args.spec, encoding="utf-8") as handle:
            raw = load_json(handle.read())
        body = compile_spec(raw, args.jobs)
    except (CompileError, TubeFailure, ValueError, ArithmeticError, LookupError, TypeError) as exc:
        print("COMPILE FAILED: " + str(exc))
        return 1
    with open(args.out, "w", encoding="utf-8") as handle:
        handle.write(canonical(body) + "\n")
    print("compiled " + raw["title"])
    print("  body sha256 " + body["body_sha256"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
