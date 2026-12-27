#!/usr/bin/env python3
"""Standalone replay of the three studies. Only the standard library and JSON are inputs."""
import argparse
import hashlib
import json
import multiprocessing
import re
import sys
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parent
# Endpoints are integer numerators over S. Include the small decimal denominators
# so that exact tangencies on invariant faces survive the arithmetic.
S = (1 << 90) * 5**8 * 3**3
Z = (0, 0)
ONE = (S, S)
D = 12


class Invalid(Exception):
    pass


def require(test, why):
    if not test:
        raise Invalid(why)


def obj(items):
    result = dict(items)
    require(len(items) == len(result), "duplicate key")
    return result


def reject_real(_):
    raise Invalid("number")


def parse(data):
    return json.loads(data, object_pairs_hook=obj, parse_constant=reject_real, parse_float=reject_real)


def pack(data):
    return json.dumps(data, separators=(",", ":"), sort_keys=True).encode("ascii")


def sha(data):
    return hashlib.sha256(pack(data)).hexdigest()


def integer(x):
    require(type(x) is int, "integer")
    return x


def number(x):
    if type(x) is not int:
        require(type(x) is str and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", x), "number")
    return Q(x)


def interval(pair):
    require(type(pair) in (list, tuple) and len(pair) == 2, "interval")
    a, b = map(number, pair)
    require(a <= b, "reversed interval")
    return a, b


def box(pairs):
    return tuple(map(interval, pairs))


def floor(q):
    return q.numerator * S // q.denominator


def enclose(a, b=None):
    return floor(a), -floor(-(a if b is None else b))


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def minus(x):
    return -x[1], -x[0]


def mul(x, y):
    if x == ONE:
        return y
    if y == ONE:
        return x
    a, b = x
    c, d = y
    ac, ad, bc, bd = a*c, a*d, b*c, b*d
    return min(ac, ad, bc, bd)//S, -(min(-ac, -ad, -bc, -bd)//S)


def reciprocal(x):
    a, b = x
    require(a*b > 0, "pole")
    return S*S//b, -((-S*S)//a)


def power(x, k):
    if k == 0:
        return ONE
    p, q = x[0]**k, x[1]**k
    base = S**(k-1)
    lo = 0 if k % 2 == 0 and x[0] <= 0 <= x[1] else min(p, q)
    return lo//base, -(-max(p, q)//base)


@lru_cache(32768)
def elementary(v, circular):
    """Evaluate exp(x) or exp(ix) by Horner at x/32, then square five times."""
    require(abs(v) <= 8*S, "elementary argument")
    if not v:
        return ONE, Z
    # Degree 28, Taylor remainder <= 2/(4^29 29!) < 1/S.
    real, imag = ONE, Z
    for k in range(28, 0, -1):
        def scaled(pair):
            a, b = pair[0]*v, pair[1]*v
            return min(a, b)//(32*k*S), -(min(-a, -b)//(32*k*S))
        if circular:
            real, imag = plus(ONE, minus(scaled(imag))), scaled(real)
        else:
            real = plus(ONE, scaled(real))
    real = plus(real, (-1, 1))
    if circular:
        imag = plus(imag, (-1, 1))
    for _ in range(5):
        if circular:
            xy = mul(real, imag)
            real, imag = plus(power(real, 2), minus(power(imag, 2))), plus(xy, xy)
        else:
            real = power(real, 2)
    return real, imag


@lru_cache(32768)
def transcend(op, x):
    a, b = x
    if op == "exp":
        return elementary(a, False)[0][0], elementary(b, False)[0][1]
    i = int(op == "sin")
    left, right = elementary(a, True), elementary(b, True)
    # If the derivative has the same sign everywhere, the endpoints suffice.
    # Otherwise use the linear interpolation error |f''| (b-a)^2 / 8.
    width = b-a
    derivative = left[1-i]
    monotone = (derivative[0] >= width or derivative[1] <= -width or
                2*min(derivative[0], right[1-i][0]) >= width or
                2*max(derivative[1], right[1-i][1]) <= -width)
    pad = 0 if monotone else -(-width**2//(8*S))
    return (max(-S, min(left[i][0], right[i][0])-pad),
            min(S, max(left[i][1], right[i][1])+pad))


def convolution(a, b):
    values = [0]*(len(a)+len(b)-1)
    for j, v in enumerate(a):
        for k, w in enumerate(b):
            values[j+k] += v*w
    return values


class Series:
    """Polynomial on [0,1] with a single absolute uniform error, in units of 1/S."""
    __slots__ = ("p", "err", "size")

    def __init__(self, coefficients, error=0):
        self.p = coefficients
        self.err = error
        self.size = sum(map(abs, coefficients))

    @staticmethod
    def point(pair):
        a, b = pair
        return Series([a], b-a)

    def add(self, other, sign=1):
        p = self.p + [0]*max(0, len(other.p)-len(self.p))
        for i, c in enumerate(other.p):
            p[i] += sign*c
        return Series(p, self.err+other.err)

    def product(self, other):
        c = convolution(self.p, other.p)
        loss = self.err*(other.size+other.err) + self.size*other.err + sum(map(abs, c[D+1:]))
        p = [v//S for v in c[:D+1]]
        return Series(p, len(p)-(-loss//S))

    def quotient(self, other):
        gap = 2*abs(other.p[0])-other.size-other.err
        require(gap > 0, "curve pole")
        # Propose coefficients by long division. Bound the entire polynomial
        # difference in double precision, including every discarded term.
        rem = [v*S for v in self.p] + [0]*(D+len(other.p)-len(self.p))
        p = []
        for j in range(D+1):
            p.append(rem[j]//other.p[0])
            for k, v in enumerate(other.p):
                rem[j+k] -= v*p[-1]
        loss = sum(map(abs, rem))+self.err*S+other.err*sum(map(abs, p))
        return Series(p, -(-loss//gap))

    def compose(self, op):
        x = self.p[0]
        delta = Series([0]+self.p[1:], self.err)
        radius = delta.size+delta.err
        if op == "exp":
            c = elementary(x, False)[0]
            derivatives = [c]
            require(radius <= S, "wide exponent")
            bound = 3*c[1]
        else:
            c, s = elementary(x, True)
            derivatives = [s, c, minus(s), minus(c)] if op == "sin" else [c, minus(s), minus(c), s]
            bound = S
        # Direct expansion in powers of the nonconstant input, independent
        # of any differential equation used to produce the certificate.
        out = None
        for k in range(D, -1, -1):
            a, b = derivatives[k % len(derivatives)]
            den = factorial(k)
            term = Series.point((a//den, -(-b//den)))
            out = term if out is None else term.add(delta.product(out))
        out.err += -(-(bound*radius**(D+1))//(S**(D+1)*factorial(D+1)))
        return out


@lru_cache(None)
def weights(n):
    scale = lcm(*(comb(n, i) for i in range(n+1)))
    return scale, [[comb(j, i)*(scale//comb(n, i)) for i in range(j+1)] for j in range(n+1)]


def bern(p):
    scale, mat = weights(len(p)-1)
    nums = [sum(x*y for x, y in zip(row, p)) for row in mat]
    return min(nums)//scale, -(-max(nums)//scale)


def restrict(p, i, count):
    # p((i+z)/count). The coefficient grid is divisible by count^5.
    out = [0]*len(p)
    for k, c in enumerate(p):
        v, rem = divmod(c, count**k)
        require(rem == 0, "subdivision grid")
        for j in range(k+1):
            out[j] += v*comb(k, j)*i**(k-j)
    return out


class Formula:
    """Parse into a DAG. Evaluate the primal once, then pull output weights
    backwards through the shared expressions to enclose each partial."""
    def __init__(self, names, defs, roots):
        self.ops = []
        self.keys = {}
        self.names = names
        self.defs = defs
        self.roots = [self.read(expr, ()) for expr in roots]
        self.nonlinear = set()
        deps = []
        for op, a, b in self.ops:
            if op == "input":
                d = {a}
            elif op == "literal":
                d = set()
            elif op in ("+", "-", "*", "/"):
                d = deps[a] | deps[b]
                if op == "*":
                    self.nonlinear.update(deps[a] & deps[b])
                if op == "/":
                    self.nonlinear.update(deps[b])
            else:
                d = deps[a]
                if op != "neg":
                    self.nonlinear.update(d)
            deps.append(d)
        self.deps = [deps[j] for j in self.roots]

    def make(self, op, a, b=None):
        key = (op, a, b)
        if key not in self.keys:
            self.keys[key] = len(self.ops)
            self.ops.append(key)
        return self.keys[key]

    def read(self, expr, stack):
        if type(expr) is str:
            if expr in self.names:
                return self.make("input", self.names.index(expr))
            if expr in self.defs:
                require(expr not in stack, "recursive definition")
                return self.read(self.defs[expr], stack+(expr,))
        if type(expr) is not list:
            return self.make("literal", enclose(number(expr)))
        op, *parts = expr
        require(parts and op in {"+", "-", "*", "/", "neg", "pow", "sin", "cos", "exp"}, "operation")
        head = self.read(parts[0], stack)
        if op == "pow":
            require(len(parts) == 2 and 0 <= integer(parts[1]) <= 64, "power")
            return self.make(op, head, parts[1])
        if op in ("neg", "sin", "cos", "exp"):
            require(len(parts) == 1, "unary")
            return self.make(op, head)
        require(op in ("+", "*") or len(parts) == 2, "binary")
        for p in parts[1:]:
            head = self.make(op, head, self.read(p, stack))
        return head

    def values(self, domain):
        v = []
        for op, a, b in self.ops:
            if op == "input":
                t = domain[a]
            elif op == "literal":
                t = a
            elif op == "+":
                t = plus(v[a], v[b])
            elif op == "-":
                t = plus(v[a], minus(v[b]))
            elif op == "neg":
                t = minus(v[a])
            elif op == "*":
                t = mul(v[a], v[b])
            elif op == "/":
                t = mul(v[a], reciprocal(v[b]))
            elif op == "pow":
                t = power(v[a], b)
            else:
                t = transcend(op, v[a])
            v.append(t)
        return v

    def gradient(self, v, row):
        root = self.roots[row]
        adj = [Z]*len(v)
        adj[root] = ONE
        partial = [Z]*len(self.names)
        for j in range(root, -1, -1):
            z = adj[j]
            if z == Z:
                continue
            op, a, b = self.ops[j]
            if op == "input":
                partial[a] = z
                continue
            if op == "literal":
                continue
            if op in ("+", "-"):
                adj[b] = plus(adj[b], z if op == "+" else minus(z))
            elif op == "neg":
                z = minus(z)
            elif op == "*":
                adj[b] = plus(adj[b], mul(z, v[a]))
                z = mul(z, v[b])
            elif op == "/":
                z = mul(z, reciprocal(v[b]))
                adj[b] = plus(adj[b], minus(mul(z, v[j])))
            elif op == "pow":
                z = mul(z, mul((b*S, b*S), power(v[a], b-1))) if b else Z
            elif op == "exp":
                z = mul(z, v[j])
            elif op == "sin":
                z = mul(z, transcend("cos", v[a]))
            else:
                z = minus(mul(z, transcend("sin", v[a])))
            adj[a] = plus(adj[a], z)
        return partial

    def curves(self, args):
        r = []
        for op, a, b in self.ops:
            if op == "literal":
                w = Series.point(a)
            elif op == "input":
                w = args[a]
            elif op == "neg":
                w = Series([-v for v in r[a].p], r[a].err)
            elif op in ("+", "-"):
                w = r[a].add(r[b], 1 if op == "+" else -1)
            elif op == "*":
                w = r[a].product(r[b])
            elif op == "/":
                w = r[a].quotient(r[b])
            elif op == "pow":
                w = Series([S])
                for _ in range(b):
                    w = w.product(r[a])
            else:
                w = r[a].compose(op)
            r.append(w)
        return [r[j] for j in self.roots]

    def at(self, domain):
        v = self.values(domain)
        return [v[j] for j in self.roots]

    def sharp(self, domain, row):
        v = self.values(domain)
        a, b = v[self.roots[row]]
        x, y = list(domain), list(domain)
        for j, (l, u) in enumerate(self.gradient(v, row)):
            if l >= 0 or u <= 0:
                p, q = domain[j] if l >= 0 else domain[j][::-1]
                x[j], y[j] = (p, p), (q, q)
        return max(a, self.at(x)[row][0]), min(b, self.at(y)[row][1])


def nonpositive(f, region, reason):
    """Bound a scalar formula globally. Project monotone variables to a face,
    then split on the largest possible loss from one corner. Multi-affine
    coordinates can be replaced by both endpoints."""
    todo = [region]
    visits = 0
    while todo:
        visits += 1
        require(visits <= 300000, "unresolved " + reason)
        x = todo.pop()
        val = f.values(x)
        if val[f.roots[0]][1] <= 0:
            continue
        grad = f.gradient(val, 0)
        corner, narrowed = [], []
        losses = []
        for j, ((a, b), (l, u)) in enumerate(zip(x, grad)):
            edge = a if u <= -l else b
            corner.append((edge, edge))
            cost = max(0, min(u, -l))*(b-a)
            losses.append(cost)
            narrowed.append((a, b) if cost else (edge, edge))
        lower, upper = f.at(corner)[0]
        require(lower <= 0, reason)
        if upper*S + sum(losses) <= 0:
            continue
        if narrowed != x:
            todo.append(narrowed)
            continue
        j = losses.index(max(losses))
        a, b = x[j]
        mid = (a+b)//2
        if j not in f.nonlinear:
            halves = [(a, a), (b, b)]
        else:
            require(a < mid < b, "resolution " + reason)
            halves = [(a, mid), (mid, b)]
        todo.extend(x[:j]+[part]+x[j+1:] for part in halves)
    return visits


def tiling(outer, cells):
    # Check every closed elementary box from the common coordinate refinement.
    cuts = [{a, b} for a, b in outer]
    for c in cells:
        require(len(c) == len(outer), "dimension")
        for j, ((a, b), (p, q)) in enumerate(zip(outer, c)):
            require(a <= p < q <= b, "partition range")
            cuts[j].update((p, q))
    runs = [list(zip(v, v[1:])) for v in map(sorted, cuts)]
    for atom in product(*runs):
        count = sum(all(u <= l and h <= v for (u, v), (l, h) in zip(c, atom)) for c in cells)
        require(count == 1, "partition")


class Study:
    def __init__(self, data, proof):
        self.s, self.c = data, proof
        require(data["schema"] == "universal-cert-ir/1" and proof["schema"] == "universal-cert-bundle/1",
                "schema")
        self.task = data["tasks"]
        self.cut = proof["cliff"]
        self.env = proof["envelope"]
        self.names = [[e["name"] for e in data[k]] for k in ("states", "parameters", "latches", "controls")]
        self.x, self.p, self.m, self.u = self.names
        self.inputs = self.x+self.p+self.m
        self.all = self.inputs+self.u
        self.defs = data["definitions"]
        ids = self.all+list(self.defs)
        require(len(set(ids)) == len(ids) and all(re.fullmatch("[A-Za-z_][A-Za-z_0-9]*", i) for i in ids),
                "names")
        self.n = len(self.x)
        self.slot = self.p.index(self.task["cliff"]["parameter"])
        self.theta = box(e["box"] for e in data["parameters"])
        self.point = tuple((number(e["nominal"]),)*2 for e in data["parameters"])
        self.limits = box(e["range"] for e in data["controls"])
        self.states = box([e["lower"]["value"], e["upper"]["value"]] for e in data["states"])
        for (a, b), (v, _) in zip(self.theta, self.point):
            require(a < b and a <= v <= b, "nominal range")
        self.T = number(data["horizon"])
        self.delay = [number(e["delay"]) for e in data["latches"]]
        require(self.T > 0 and all(d >= 0 for d in self.delay), "time")
        require(tuple(integer(proof[k]) for k in ("order", "ticks", "grid_bits", "offset_bits")) ==
                (5, 2**20, 40, 20), "unsupported grid")
        self.tick = self.T/proof["ticks"]
        self.init = Formula(self.p, self.defs, [e["initial"] for e in data["states"]])
        self.guard = Formula(self.x+self.p, self.defs, [e["guard"] for e in data["latches"]])
        self.terms = [e["expr"] for e in data["safety"]]
        safety = self.terms.copy()
        for e in data["states"]:
            for face in ("lower", "upper"):
                role = e[face]["role"]
                require(role in ("safety", "invariant"), "role")
                if role == "safety":
                    pair = [e["name"], e[face]["value"]]
                    safety.append(["-"]+(pair if face == "lower" else pair[::-1]))
        self.safe = Formula(self.x+self.p, self.defs, safety)
        self.end = Formula(self.x+self.p, self.defs, [data["objective"]["terminal"]])
        for e, d in zip(data["latches"], self.delay):
            if not d:
                self.terms.append(["*", ["-", e["name"], 1], e["guard"]])
        self.words = self.task["ceiling"]["template"]
        require(self.words[0] == [] and all(type(w) is list and all(k in self.x for k in w)
                                            for w in self.words), "basis")
        for law in data["laws"].values():
            require(set(law) == set(self.u), "law keys")
            Formula(self.x+self.p, self.defs, list(law.values()))
        for field in ("dynamics", "naive_dynamics"):
            require(set(data[field]) == set(self.x), "field")
        self.systems = {}

    def hashes(self):
        require(sha(self.s) == self.c["spec_sha256"], "spec digest")
        require(sha({k: v for k, v in self.c.items() if k != "body_sha256"}) == self.c["body_sha256"],
                "body digest")

    def along(self, span):
        j = self.slot
        return self.point[:j]+(span,)+self.point[j+1:]

    def shape(self):
        self.hashes()
        h = self.task["cliff"]
        good, bad = number(self.cut["safe_at"]), number(self.cut["unsafe_at"])
        require(h["parameter"] == self.cut["parameter"] and h["law"] == self.task["screen"]["law"], "cliff")
        l, r = interval(h["range"])
        require(l <= min(good, bad) < max(good, bad) <= r, "bracket")
        require(0 < abs(good-bad) <= number(h["max_relative_width"])*max(abs(good), abs(bad)), "width")
        gap = number(h["sweep_gap"])
        require(0 <= gap < 1, "sweep gap")
        for goal, v, out in (("safe", good, good > bad), ("unsafe", bad, bad > good)):
            spans = [box(t["box"])[self.slot] for t in self.cut[goal+"_side"]]
            start, stop = (v+abs(v)*gap, r) if out else (l, v-abs(v)*gap)
            for a, b in sorted(spans):
                require(a == start < b <= stop, "sweep")
                start = b
            require(start >= stop, "sweep")
        tiling(self.theta, [box(c["box"]) for c in self.env["cells"]])
        require(number(self.env["gain"]) >= number(self.task["envelope"]["min_gain"]) >= 0, "gain minimum")
        for k, rect in (("nominal", self.point), ("box", self.theta)):
            dual = self.c["ceiling"][k]
            require(box(dual["box"]) == rect, "ceiling scope")
            times = list(map(number, dual["nodes"]))
            require(times[0] == 0 and times[-1] == self.T and all(a < b for a, b in zip(times, times[1:])),
                    "nodes")
            require(len(times)-1 == len(dual["prices"]) == self.task["ceiling"]["segments"]
                    and len(times) == len(dual["levels"]), "segments")
            for row in dual["levels"]:
                require(len(list(map(number, row))) == len(self.words), "level count")
            for row in dual["prices"]:
                require(len(row) == len(self.terms) and all(number(x) >= 0 for x in row), "prices")
            number(dual["value"])

    def region(self, rect):
        return [enclose(*p) for p in self.states+rect+((0, 1),)*len(self.m)+self.limits]

    def invariant(self):
        rect = self.region(self.theta)
        # Check definedness *before* any cancellation, also at free controls.
        Formula(self.all, self.defs, list(self.s["dynamics"].values())+
                [self.s["objective"]["running"], self.s["objective"]["terminal"]]+
                [e["guard"] for e in self.s["latches"]]+[e["expr"] for e in self.s["safety"]]).values(rect)
        starts = self.init.at([enclose(*ab) for ab in self.theta])
        for i, e in enumerate(self.s["states"]):
            a, b = self.states[i]
            require(a <= Q(starts[i][0], S) <= Q(starts[i][1], S) <= b, "invariant initial")
            rhs = self.s["dynamics"][e["name"]]
            for k, side in enumerate(("lower", "upper")):
                if e[side]["role"] == "invariant":
                    face = rect.copy()
                    face[i] = enclose(self.states[i][k])
                    f = Formula(self.all, self.defs, [rhs if k else ["neg", rhs]])
                    nonpositive(f, face, "invariant")

    def dual(self, k, what, i=None, end=None):
        data = self.c["ceiling"][k]
        rect = box(data["box"])
        region = self.region(rect)

        def polynomial(row):
            return ["+", 0]+[["*", coefficient, *word] for coefficient, word in zip(row, self.words)]

        levels = data["levels"]
        if what == "value":
            number(data["value"])
            expr = ["-", polynomial(levels[0]), data["value"]]
            initial = {e["name"]: e["initial"] for e in self.s["states"]}
            f = Formula(self.p, {**self.defs, **initial}, [expr])
            region = [enclose(*ab) for ab in rect]
        elif what == "terminal":
            expr = ["-", self.s["objective"]["terminal"], polynomial(levels[-1])]
            f = Formula(self.all, self.defs, [expr])
        else:
            h = number(data["nodes"][i+1])-number(data["nodes"][i])
            slope = [str((number(y)-number(x))/h) for x, y in zip(levels[i], levels[i+1])]
            expr = ["+", self.s["objective"]["running"], polynomial(slope)]
            for coeff, w in zip(levels[i+end], self.words):
                for state in sorted(set(w)):
                    rest = w.copy()
                    rest.remove(state)
                    expr.append(["*", str(w.count(state)*number(coeff)), *rest, self.s["dynamics"][state]])
            for price, term in zip(data["prices"][i], self.terms):
                expr.append(["*", price, term])
            f = Formula(self.all, self.defs, [expr])
        return nonpositive(f, region, what)

    def system(self, law, simple):
        if (law, simple) not in self.systems:
            control = self.s["laws"][law]
            field = self.s["naive_dynamics" if simple else "dynamics"]
            roots = [field[x] for x in self.x]+[0 if simple else self.s["objective"]["running"]]
            self.systems[law, simple] = (Formula(self.inputs, {**self.defs, **control}, roots),
                                         Formula(self.inputs, self.defs, [control[k] for k in self.u]))
        return self.systems[law, simple]

    def faces(self, field, mode, polys, theta, domain, stencil, extras, h):
        n = self.n
        require(len(stencil) == 2*(n+1), "stencil")
        values = field.values(domain)
        slopes = [field.gradient(values, i) for i in range(n+1)]
        curves = [tuple(Series(p) for p in pair) for pair in polys[:n]]
        curves += [tuple(Series.point(enclose(z)) for z in pair) for pair in theta]
        curves += [(Series([a]), Series([b])) for a, b in mode]
        # Exact polynomial penalty in units of 1/(S*2^20). Parameter widths
        # and switch widths are rounded up once.
        widths = [[v-u for u, v in zip(a, b)] for a, b in polys[:n]]
        widths += [[-floor(a-b)] for a, b in theta]+[[b-a] for a, b in mode]
        used, cached = 0, {}
        for face, code in enumerate(stencil):
            i, upper = divmod(face, 2)
            require(type(code) is str and len(code) == len(domain) and set(code) <= set("lhLH"), "code")
            cost = [0]*6
            for j, action in enumerate(code):
                at_high = action.upper() == "H"
                if i < n and j == i:
                    require(action == "LH"[upper], "self face")
                    continue
                paid = 0
                if action.islower():
                    require(used < len(extras), "offset")
                    paid = abs(integer(extras[used]))
                    used += 1
                # Select the adverse endpoint of the derivative times the
                # signed displacement from the chosen corner.
                l, u = slopes[i][j]
                if at_high:
                    penalty = -l if upper else u
                else:
                    penalty = u if upper else -l
                require(paid*S >= penalty*2**20, "slope")
                if paid:
                    for k, v in enumerate(widths[j]):
                        cost[k] += paid*v
            key = code.upper()
            if key not in cached:
                cached[key] = field.curves([x[ch == "H"] for x, ch in zip(curves, key)])
            f = cached[key][i]
            # One common positive denominator. Strict positivity of every
            # Bernstein coefficient proves the inequality at every instant.
            weights_ = 2**20
            rate = [(k+1)*v for k, v in enumerate(polys[i][upper][1:])]
            signed = -1 if upper else 1
            diff = [0]*max(6, len(f.p))
            for k, v in enumerate(f.p):
                diff[k] = signed*h.numerator*v*weights_
            for k, v in enumerate(rate):
                diff[k] -= signed*h.denominator*v*weights_
            for k, v in enumerate(cost):
                diff[k] -= h.numerator*v
            require(bern(diff)[0] > h.numerator*f.err*weights_, "face")
        require(used == len(extras), "unused offset")

    def tube(self, t, law, goal, simple, theta):
        require(t["law"] == law and t["goal"] == goal and box(t["box"]) == theta
                and t["field"] == ("naive" if simple else "coupled"), "claim")
        field, ctrl = self.system(law, simple)
        pars = [enclose(*ab) for ab in theta]
        n = self.n
        unit = S//2**40
        starts = [[integer(z)*unit for z in row] for row in t["start"]]
        require(len(starts) == 2 and all(len(row) == n+1 for row in starts), "start")
        node = list(zip(*starts))
        for (a, b), (l, u) in zip(node, self.init.at(pars)+[Z]):
            require(a <= l <= u <= b, "initial")
        now = Q(0)
        # First interval on which negativity cannot be proved, and first
        # witnessed hit. These are in physical time, without tick rounding.
        possible = [None]*len(self.m)
        certain = [None]*len(self.m)
        require(t["steps"], "empty")
        for ticks, switches, index, fees, data in t["steps"]:
            h = integer(ticks)*self.tick
            require(h > 0 and now+h <= self.T, "duration")
            require(type(switches) is str and len(switches) == len(self.m)
                    and set(switches) <= set("01*"), "status")
            require(len(data) == 10*(n+1) and 0 <= integer(index) < len(t["patterns"]), "step")
            mode = [{"0": Z, "1": ONE, "*": (0, S)}[ch] for ch in switches]
            stream = iter(data)
            polys = [tuple([a]+[unit*integer(next(stream)) for _ in range(5)] for a in pair) for pair in node]
            for lower, upper in polys:
                require(bern([b-a for a, b in zip(lower, upper)])[0] >= 0, "crossed faces")
            bounds = [(bern(l)[0], bern(u)[1]) for l, u in polys[:n]]+pars
            domain = bounds+mode
            subdomains = []

            def holds(f, row, predicate, controls=False):
                full = domain if controls else bounds
                if predicate(f.at(full)[row]) or predicate(f.sharp(full, row)):
                    return True
                if not subdomains:
                    for piece in range(8):
                        subdomains.append([(bern(restrict(l, piece, 8))[0], bern(restrict(u, piece, 8))[1])
                                           for l, u in polys[:n]]+pars)
                return all(predicate(f.sharp(sub+mode if controls else sub, row)) for sub in subdomains)

            for j, ch in enumerate(switches):
                if simple:
                    require(ch == "0", "simplified switch")
                    continue
                if possible[j] is None and not holds(self.guard, j, lambda z: z[1] < 0):
                    possible[j] = now
                if ch == "0" and possible[j] is not None:
                    require(now+h <= possible[j]+self.delay[j], "off")
                if ch == "1":
                    require(certain[j] is not None and certain[j]+self.delay[j] <= now, "on")
            self.faces(field, mode, polys, theta, domain, t["patterns"][index], fees, h)
            for j, (a, b) in enumerate(self.limits):
                require(holds(ctrl, j, lambda z: a*S <= z[0] and z[1] <= b*S, True), "control")
            if goal == "safe":
                for j in range(len(self.safe.roots)):
                    require(holds(self.safe, j, lambda z: z[0] >= 0), "safety")
            now += h
            node = [(sum(a), sum(b)) for a, b in polys]
            if not simple:
                for j in range(len(self.m)):
                    if possible[j] is not None and certain[j] is None:
                        if self.guard.sharp(node[:n]+pars, j)[0] >= 0:
                            certain[j] = now
        end = node[:n]+pars
        if goal == "unsafe":
            require(any(self.safe.sharp(end, j)[1] < 0 for j in range(len(self.safe.roots))), "violation")
            return None
        require(now == self.T, "truncated")
        if not simple:
            a, b = plus(node[n], self.end.sharp(end, 0))
            return Q(a, S), Q(b, S)

    def jobs(self):
        yield ("shape",)
        yield ("invariant",)
        yield ("screen",)
        yield ("nominal",)
        for goal in ("unsafe", "safe"):
            yield ("point", goal)
            for i in range(len(self.cut[goal+"_side"])):
                yield ("side", goal, i)
        for i in range(len(self.env["cells"])):
            yield ("cell", i)
        for which in ("nominal", "box"):
            yield ("dual", which, "value")
            yield ("dual", which, "terminal")
            for i in range(len(self.c["ceiling"][which]["nodes"])-1):
                for side in (1, 0):
                    yield ("dual", which, "residual", i, side)

    def check(self, category, *args):
        law = self.task["cliff"]["law"]
        plan = self.task["envelope"]
        if category == "shape":
            return self.shape()
        if category == "invariant":
            return self.invariant()
        if category == "dual":
            return self.dual(*args)
        if category == "screen":
            t = self.c["screen"]["naive_tube"]
            a, b = box(t["box"])[self.slot]
            require(a <= number(self.cut["unsafe_at"]) <= b, "screen")
            return self.tube(t, law, "safe", True, self.along((a, b)))
        if category == "point":
            goal, = args
            rect = self.along((number(self.cut[goal+"_at"]),)*2)
            return self.tube(self.cut[goal+"_tube"], law, goal, False, rect)
        if category == "side":
            goal, j = args
            t = self.cut[goal+"_side"][j]
            return self.tube(t, law, goal, False, self.along(box(t["box"])[self.slot]))
        if category == "nominal":
            low, _ = self.tube(self.env["nominal"], plan["candidate"], "safe", False, self.point)
            cap = number(self.c["ceiling"]["nominal"]["value"])
            require(0 < low <= cap and low >= cap*number(self.task["ceiling"]["min_ratio"]), "ratio")
            return low/cap
        require(category == "cell", "job")
        cell = self.env["cells"][args[0]]
        rect = box(cell["box"])
        low, _ = self.tube(cell["candidate"], plan["candidate"], "safe", False, rect)
        base, high = self.tube(cell["baseline"], plan["baseline"], "safe", False, rect)
        require(base > 0 and low >= (1+number(self.env["gain"]))*high, "gain")
        return low/high-1


def mutations(s, c, extra):
    """Labels identify the archived edits. Reconstruct them from pristine bytes,
    without a dependency on the older test generator or its rejection reasons."""
    legacy = [
        "broken monotonicity: corners reversed", "boundary jump: tube starts above the initial state",
        "boundary jump: lower face lifted inside a step", "invalid enclosure: lower and upper exchanged",
        "invalid enclosure: one step collapsed to its midline", "truncated tube", "latch trip erased",
        "partition with a missing cell", "partition with a hairline gap", "swapped ceilings",
        "ceiling multipliers reversed in time", "ceiling value lowered", "cliff sides exchanged",
        "gain inflated", "dynamics changed by one percent", "wrong control law", "floating point number"]
    if c["ceiling"]["nominal"]["prices"][0]:
        legacy.append("negative multiplier")
    additions = ["lower face one grid unit too high", "wrong self corner", "unpaid parameter",
                 "reward derivative", "reward initial", "interior inversion with identical end",
                 "overshoot one tick", "on just before delay", "equal volume overlap",
                 "missing sweep endpoint", "terminal constant", "tiny corner gap", "boolean tick",
                 "control bound below constant by 2^-150", "basis reads a switch", "unsupported degree"]
    return additions if extra else legacy


def attack(s, c, index, extra):
    n = len(s["states"])
    cut, env, dual = c["cliff"], c["envelope"], c["ceiling"]
    safe, bad = cut["safe_tube"], cut["unsafe_tube"]
    candidate = env["cells"][0]["candidate"]
    step = safe["steps"]
    first = s["states"][0]["name"]
    flip = str.maketrans("lhLH", "hlHL")
    point, fail, cell, shape = ("point", "safe"), ("point", "unsafe"), ("cell", 0), ("shape",)
    if extra:
        if index == 0:
            safe["start"][0][0] += 1
            return point, {"initial"}
        if index in (1, 2, 3):
            # On the reward row the first parameter would be exempt if it
            # were mistaken for a state with the same row number.
            table = candidate["patterns"][candidate["steps"][0][2]]
            if index == 1:
                face, j = 0, 0
            else:
                # Choose a provably nonzero derivative on the initial slice.
                model = Study(s, c)
                f, _ = model.system(candidate["law"], False)
                initial = [enclose(Q(a, 2**40), Q(b, 2**40)) for a, b in zip(*candidate["start"])][:-1]
                dom = initial+[enclose(a, b) for a, b in box(candidate["box"])]+[Z]*len(model.m)
                values = f.values(dom)

                def nonzero(row, col):
                    l, u = f.gradient(values, row)[col]
                    return l*u > 0

                if index == 2:
                    face, j = 2*next(i for i in range(n) if nonzero(i, n)), n
                else:
                    face = 2*n
                    j = next(k for k in [n]+list(range(n)) if nonzero(n, k))
            code = table[face]
            table[face] = code[:j]+code[j].translate(flip)+code[j+1:]
            return cell, {"self face" if index == 1 else "slope"}
        if index == 4:
            candidate["start"][1][-1] = -1
            return cell, {"initial"}
        if index == 5:
            step[0][4][0] += 2**32
            step[0][4][1] -= 2**32
            return point, {"crossed faces"}
        if index == 6:
            step[-1][0] += 1
            return point, {"duration"}
        if index == 7:
            # The first on node is ceil(witness + delay) in ticks.
            # Put its deadline one small rational unit beyond this node.
            tick = number(s["horizon"])/c["ticks"]
            d = number(s["latches"][0]["delay"])/tick
            s["latches"][0]["delay"] = str((-(-d//1)+Q(1, 2**40))*tick)
            return fail, {"on"}
        if index == 8:
            def volume(b):
                size = Q(1)
                for a, z in box(b["box"]):
                    size *= z-a
                return size
            cells = env["cells"]
            i, j = next((i, j) for i in range(len(cells)) for j in range(i) if volume(cells[i]) == volume(cells[j]))
            cells[i] = cells[j]
            return shape, {"partition"}
        if index == 9:
            cut["unsafe_side"].pop()
            return shape, {"sweep"}
        if index == 10:
            dual["nominal"]["levels"][-1][0] = "-100"
            return ("dual", "nominal", "terminal"), {"terminal"}
        if index == 11:
            corner = next(x for x in env["cells"] if all(number(v[0]) == number(p["box"][0])
                          for v, p in zip(x["box"], s["parameters"])))
            v = corner["box"][0]
            v[0] = str(number(v[0])+Q(1, 2**150))
            return shape, {"partition"}
        if index == 12:
            step[0][0] = True
            return point, {"integer"}
        if index == 13:
            u = s["controls"][0]
            val = number(s["laws"][safe["law"]][u["name"]])
            u["range"][1] = str(val-Q(1, 2**150))
            return point, {"control"}
        if index == 14:
            s["tasks"]["ceiling"]["template"][1] = [s["latches"][0]["name"]]
            return shape, {"basis"}
        if index == 15:
            c["order"] = 7
            return shape, {"unsupported grid"}
    elif index == 0:
        for table in candidate["patterns"]:
            for face, word in enumerate(table):
                table[face] = "".join(a if j == face//2 < n else a.translate(flip) for j, a in enumerate(word))
        return cell, {"slope"}
    elif index == 1:
        safe["start"][0][0] += 2**30
        return point, {"initial"}
    elif index == 2:
        step[2][4][0] += 65536
        return point, {"face", "crossed faces"}
    elif index == 3:
        a, b = candidate["start"]
        b[0] += 1
        a[0] -= 1
        candidate["start"] = [b, a]
        return cell, {"initial"}
    elif index == 4:
        coeffs = step[1][4]
        for j in range(n):
            for a in range(j*10, j*10+5):
                mid = (coeffs[a]+coeffs[a+5])//2
                coeffs[a:a+6:5] = [mid]*2
        return point, {"face"}
    elif index == 5:
        step.pop()
        return point, {"truncated"}
    elif index == 6:
        for r in bad["steps"]:
            r[1] = "0"*len(s["latches"])
        return fail, {"off"}
    elif index == 7:
        env["cells"].pop(1)
        return shape, {"partition"}
    elif index == 8:
        v = env["cells"][0]["box"][0]
        v[1] = str(number(v[1])-Q(1, 10**9))
        return shape, {"partition"}
    elif index == 9:
        c["ceiling"] = {"nominal": dual["box"], "box": dual["nominal"]}
        return shape, {"ceiling scope"}
    elif index == 10:
        dual["box"]["levels"] = dual["box"]["levels"][::-1]
        return ("dual", "box", "residual", 4, 0), {"residual"}
    elif index == 11:
        dual["box"]["value"] = str(number(dual["box"]["value"])-Q(1, 1000))
        return ("dual", "box", "value"), {"value"}
    elif index == 12:
        cut.update(safe_at=cut["unsafe_at"], unsafe_at=cut["safe_at"], safe_tube=bad, unsafe_tube=safe)
        safe["goal"], bad["goal"] = "unsafe", "safe"
        return fail, {"violation"}
    elif index == 13:
        env["gain"] = str(number(env["gain"])+1)
        return cell, {"gain"}
    elif index == 14:
        s["dynamics"][first] = ["*", "101/100", s["dynamics"][first]]
        return point, {"slope", "face"}
    elif index == 15:
        safe["law"] = "another"
        return point, {"claim"}
    elif index == 16:
        dual["nominal"]["value"] = "DECIMAL_TOKEN"
        return ("dual", "nominal", "value"), {"number"}
    elif index == 17:
        dual["nominal"]["prices"][0][0] = "-1"
        return shape, {"prices"}
    raise RuntimeError("unknown mutation")


def mutant(raw, body, index, extra):
    s, c = parse(raw), parse(body)
    job, expected = attack(s, c, index, extra)
    c["spec_sha256"] = sha(s)
    del c["body_sha256"]

    def encode():
        return pack(c).replace(b'"DECIMAL_TOKEN"', b'3.5')

    c["body_sha256"] = hashlib.sha256(encode()).hexdigest()
    try:
        trial = Study(parse(pack(s)), parse(encode()))
        trial.hashes()
        trial.check(*job)
    except Invalid as exc:
        require(str(exc) in expected, "wrong mutation rejection: "+str(exc))
        return str(exc)
    raise Invalid("mutation accepted")


def rotation():
    # On each eighth of [0,1], use the two symmetric intervals [-p,p]
    # where p grows linearly from r to 5r/4. The physical derivative
    # 2r strictly dominates every outward velocity, at most 5r/4.
    r = Q(1, 16)
    for _ in range(8):
        end = r*Q(5, 4)
        require((end-r)*8 > end and r < end <= 1, "short rotation")
        r = end
    # Integrating W' >= W on eight half units gives W(k+1) >= 3 W(k)/2.
    width = Q(1, 4)
    for _ in range(8):
        width += width/2
    require(width > 4 and 2*Q(1, 16)**2 < 1, "long rotation")
    return r, width


STUDIES = {}
BYTES = {}


def execute(item):
    name, kind, args = item
    try:
        if kind == "proof":
            return STUDIES[name].check(*args)
        return mutant(*BYTES[name], *args)
    except Invalid as exc:
        raise Invalid(f"{item} {exc}") from exc


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--specs", type=Path, default=ROOT/"specs")
    cli.add_argument("--certs", type=Path, default=ROOT/"certs")
    cli.add_argument("--jobs", type=int, default=8)
    args = cli.parse_args()
    tests, labels = [], set()
    for key, total in zip("abc", (80, 122, 62)):
        name = "domain_"+key
        src = (args.specs/(name+".json")).read_bytes()
        proof = (args.certs/(name+".cert.json")).read_bytes()
        BYTES[name] = src, proof
        study = Study(parse(src), parse(proof))
        study.shape()
        STUDIES[name] = study
        jobs = list(study.jobs())
        require(len(set(jobs)) == len(jobs) == total, "obligation inventory")
        tests.extend((name, "proof", j) for j in jobs)
        for extra in (False, True):
            for i, label in enumerate(mutations(study.s, study.c, extra)):
                if not extra:
                    labels.add((name, label))
                tests.append((name, "attack", (i, extra)))
    archive = parse((args.certs/"negative_control_rejections.json").read_bytes())
    require(len(labels) == len(archive) == 52 and labels == {(r["domain"], r["control"]) for r in archive},
            "control inventory")
    require(2*S < 4**29*factorial(29), "Taylor precision")
    r, width = rotation()
    with multiprocessing.get_context("fork").Pool(args.jobs) as pool:
        results = list(pool.imap(execute, tests, chunksize=1))
    for name in STUDIES:
        rows = {j: v for (domain, kind, j), v in zip(tests, results) if domain == name and kind == "proof"}
        step_count = sum(len(t["steps"]) for t in all_tubes(STUDIES[name]))
        print(name, len(rows), "obligations,", step_count, "steps, nominal share >=", rows["nominal",])
    nold = sum(kind == "attack" and not arg[1] for _, kind, arg in tests)
    new = sum(kind == "attack" and arg[1] for _, kind, arg in tests)
    require(nold == 52 and new >= 10, "mutations")
    print("264/264 obligations,", nold, "archived and", new, "new mutations rejected")
    print("Rotation at 1: final half-width", r, "at 4: necessary width sum >=", width, "> 4")


def all_tubes(study):
    yield study.c["screen"]["naive_tube"]
    yield study.env["nominal"]
    for goal in ("safe", "unsafe"):
        yield study.cut[goal+"_tube"]
        yield from study.cut[goal+"_side"]
    for cell in study.env["cells"]:
        yield cell["candidate"]
        yield cell["baseline"]


if __name__ == "__main__":
    try:
        main()
    except (Invalid, ValueError, ArithmeticError, TypeError, LookupError, OSError) as error:
        print("REJECT", error, file=sys.stderr)
        sys.exit(1)
