"""Exact checker for certificates that couple stochastic matrices with algebraic graph invariants.

A certificate is a JSON object. Numbers are integers or strings "p/q" in lowest terms; floating point
is refused. The checker returns every obstruction it finds, in a fixed order, and accepts only when
there is none. Data that is not a certificate at all raises Malformed.

  python3 -I -B hybrid_algebra_cert_checker.py FILE.json

FILE.json holds one certificate, a list of certificates, or an object that maps names to certificates.

Exit status: 0 all accepted, 1 some rejected, 2 some malformed.
"""
import json
import re
import sys
from fractions import Fraction
from math import gcd

MAX_SIZE = 64        # states, vertices, edges, table sides
MAX_LENGTH = 1024    # words, walks, lists
MAX_DIGITS = 2000

TAGS = (
    "NOT_STOCHASTIC", "NOT_DISTRIBUTION", "ALPHA_MISMATCH", "NOT_CONTRACTIVE", "TRACE_STEP",
    "SEPARATION_MISMATCH", "BOUND_MISMATCH", "SHIELD_DIAGONAL", "SHIELD_OPEN", "START_OUTSIDE_SHIELD",
    "FIBER_STEP", "LAW_STEP", "GUARD_FIRED", "OUTPUT_MISMATCH", "EDGE_VIOLATED", "WALK_BROKEN", "WALK_OPEN",
    "HOLONOMY_MISMATCH", "HOLONOMY_TRIVIAL", "WEIGHT_NEGATIVE", "EDGE_OVERLOADED", "FLOOR_MISMATCH",
    "WITNESS_MISMATCH", "NOT_OPTIMAL", "INPUT_RANGE", "DIAGONAL_WRONG", "CROSS_OPEN", "ROWS_EQUAL",
    "SIZE_MISMATCH", "MESSAGES_SUFFICE")

FRACTION = re.compile(r"(-?(?:0|[1-9][0-9]*))/([1-9][0-9]*)", re.ASCII)


class Malformed(ValueError):
    """The input is not a well-formed certificate."""


def refuse(why):
    raise Malformed(why)


# ------------------------------------------------------------------ typed readers
def record(x, keys, where):
    if type(x) is not dict:
        refuse(f"{where}: expected an object")
    if set(x) != set(keys):
        odd = sorted(str(k) for k in set(x) ^ set(keys))
        refuse(f"{where}: missing or unknown field {odd[0]!r}")
    return [x[k] for k in keys]


def items(x, where, size=None, limit=MAX_LENGTH):
    if type(x) is not list:
        refuse(f"{where}: expected a list")
    if size is not None and len(x) != size:
        refuse(f"{where}: expected {size} entries, got {len(x)}")
    if len(x) > limit:
        refuse(f"{where}: more than {limit} entries")
    return x


def natural(x, where, below=None):
    if type(x) is not int:
        refuse(f"{where}: expected an integer")
    if x < 0 or (below is not None and x >= below):
        refuse(f"{where}: {x} is out of range")
    return x


def size(x, where):
    n = natural(x, where, MAX_SIZE + 1)
    if n == 0:
        refuse(f"{where}: must be positive")
    return n


def rational(x, where):
    if type(x) is int:
        if abs(x) >= 10 ** MAX_DIGITS:
            refuse(f"{where}: number too long")
        return Fraction(x)
    if type(x) is not str:
        refuse(f"{where}: expected an integer or a fraction string")
    if len(x) > MAX_DIGITS:
        refuse(f"{where}: number too long")
    m = FRACTION.fullmatch(x)
    if m is None:
        refuse(f"{where}: not a fraction")
    p, q = int(m.group(1)), int(m.group(2))
    if q == 1 or gcd(p, q) != 1:
        refuse(f"{where}: fraction not in lowest terms")
    return Fraction(p, q)


def vector(x, n, where):
    return [rational(v, where) for v in items(x, where, n)]


def matrix(x, n, where):
    return [vector(row, n, where) for row in items(x, where, n)]


def flag(x, where):
    if type(x) is not bool:
        refuse(f"{where}: expected true or false")
    return x


def moves_and_word(moves, word, n):
    moves = [[natural(v, "moves", n) for v in items(m, "moves", n)] for m in items(moves, "moves")]
    letters = max(len(moves), 1)
    return moves, [natural(a, "word", letters) for a in items(word, "word")]


# ------------------------------------------------------------------ exact arithmetic
def is_dist(v):
    return all(x >= 0 for x in v) and sum(v) == 1


def is_stochastic(m):
    return all(is_dist(row) for row in m)


def push(mu, m):
    return [sum((mu[i] * m[i][k] for i in range(len(mu))), Fraction(0)) for k in range(len(m[0]))]


def tv(mu, nu):
    return sum((abs(a - b) for a, b in zip(mu, nu)), Fraction(0)) / 2


def alpha(m):
    """Dobrushin's coefficient: half the largest l1 distance between two rows."""
    return max(tv(a, b) for a in m for b in m)


def move(moves, letter, i):
    return moves[letter][i] if moves else i


def trace_ok(word, start, trace, kernel):
    """Is every entry of the trace the exact image of the one before?"""
    law = start
    if len(trace) != len(word):
        return False
    for letter, claimed in zip(word, trace):
        if push(law, kernel(letter)) != claimed:
            return False
        law = claimed
    return True


class Faults(list):
    def need(self, ok, tag):
        if not ok:
            self.append(tag)


# ------------------------------------------------------------------ stochastic certificates
def check_chain(c):
    n, channel, moves, word, mu, nu, mu_trace, nu_trace, coefficient, separation, bound = record(
        c, ["n", "channel", "moves", "word", "mu", "nu", "mu_trace", "nu_trace", "alpha",
            "separation", "bound"], "chain")
    n = size(n, "n")
    channel = matrix(channel, n, "channel")
    moves, word = moves_and_word(moves, word, n)
    mu, nu = vector(mu, n, "mu"), vector(nu, n, "nu")
    mu_trace = [vector(v, n, "mu_trace") for v in items(mu_trace, "mu_trace")]
    nu_trace = [vector(v, n, "nu_trace") for v in items(nu_trace, "nu_trace")]
    coefficient = rational(coefficient, "alpha")
    separation, bound = rational(separation, "separation"), rational(bound, "bound")

    def kernel(letter):
        return [channel[move(moves, letter, i)] for i in range(n)]

    f = Faults()
    f.need(is_stochastic(channel), "NOT_STOCHASTIC")
    f.need(is_dist(mu) and is_dist(nu), "NOT_DISTRIBUTION")
    f.need(alpha(channel) == coefficient, "ALPHA_MISMATCH")
    f.need(coefficient < 1, "NOT_CONTRACTIVE")
    f.need(trace_ok(word, mu, mu_trace, kernel) and trace_ok(word, nu, nu_trace, kernel), "TRACE_STEP")
    last_mu, last_nu = (mu_trace or [mu])[-1], (nu_trace or [nu])[-1]
    f.need(tv(last_mu, last_nu) == separation, "SEPARATION_MISMATCH")
    f.need(coefficient ** len(word) * tv(mu, nu) == bound, "BOUND_MISMATCH")
    return f


def check_shield(c):
    n, channel, pairs, start = record(c, ["n", "channel", "pairs", "start"], "shield")
    n = size(n, "n")
    channel = matrix(channel, n, "channel")
    pairs = [tuple(natural(v, "pairs", n) for v in items(p, "pairs", 2))
             for p in items(pairs, "pairs", limit=MAX_SIZE ** 2)]
    start = tuple(natural(v, "start", n) for v in items(start, "start", 2))
    inside = set(pairs)
    f = Faults()
    f.need(is_stochastic(channel), "NOT_STOCHASTIC")
    f.need(all(i != j for i, j in pairs), "SHIELD_DIAGONAL")
    f.need(all((k, l) in inside for i, j in pairs for k in range(n) for l in range(n)
               if channel[i][k] > 0 and channel[j][l] > 0), "SHIELD_OPEN")
    f.need(start in inside, "START_OUTSIDE_SHIELD")
    return f


def check_power(c):
    n, channel, powers, first, last = record(c, ["n", "channel", "powers", "first", "last"], "power")
    n = size(n, "n")
    channel = matrix(channel, n, "channel")
    powers = [matrix(m, n, "powers") for m in items(powers, "powers")]
    first, last = rational(first, "first"), rational(last, "last")
    chain = [channel] + powers
    f = Faults()
    f.need(is_stochastic(channel), "NOT_STOCHASTIC")
    f.need(all([push(row, channel) for row in a] == b for a, b in zip(chain, powers)), "TRACE_STEP")
    f.need(alpha(channel) == first and alpha(chain[-1]) == last, "ALPHA_MISMATCH")
    f.need(last < 1, "NOT_CONTRACTIVE")
    return f


def check_split(c):
    (nx, ns, nb, free, overrides, guard, moves, word, start, mu, fiber_trace, law_trace, quiet, exact,
     guess, output) = record(
        c, ["nx", "ns", "nb", "free", "overrides", "guard", "moves", "word", "start", "mu",
            "fiber_trace", "law_trace", "quiet", "exact", "guess", "output"], "split")
    nx, ns, nb = size(nx, "nx"), size(ns, "ns"), size(nb, "nb")
    free = matrix(free, nx, "free")
    overrides = [matrix(m, nx, "overrides") for m in items(overrides, "overrides")]
    guard = [None if g is None else natural(g, "guard", len(overrides)) for g in items(guard, "guard", ns)]
    moves, word = moves_and_word(moves, word, ns)
    start = natural(start, "start", ns)
    mu = vector(mu, nx, "mu")
    fiber_trace = [natural(s, "fiber_trace", ns) for s in items(fiber_trace, "fiber_trace")]
    law_trace = [vector(v, nx, "law_trace") for v in items(law_trace, "law_trace")]
    quiet = flag(quiet, "quiet")
    exact = [None if b is None else natural(b, "exact", nb) for b in items(exact, "exact", ns)]
    guess = [natural(b, "guess", nb) for b in items(guess, "guess", nx)]
    output = vector(output, nb, "output")

    path = [start]
    for letter in word:
        path.append(move(moves, letter, path[-1]))
    drivers = [free if guard[s] is None else overrides[guard[s]] for s in path[:-1]]

    f = Faults()
    f.need(is_stochastic(free) and all(is_stochastic(m) for m in overrides), "NOT_STOCHASTIC")
    f.need(is_dist(mu), "NOT_DISTRIBUTION")
    f.need(fiber_trace == path[1:], "FIBER_STEP")
    f.need(trace_ok(range(len(word)), mu, law_trace, drivers.__getitem__), "LAW_STEP")
    f.need(not quiet or all(guard[s] is None for s in path[:-1]), "GUARD_FIRED")
    law = (law_trace or [mu])[-1]
    answer = exact[path[-1]]
    out = [Fraction(0)] * nb
    for x in range(nx):
        out[guess[x] if answer is None else answer] += law[x]
    f.need(out == output, "OUTPUT_MISMATCH")
    return f


# ------------------------------------------------------------------ groups and labelled graphs
class Group:
    """Integers modulo m, or the permutations of three points composed left to right."""

    def __init__(self, x):
        if type(x) is not dict or x.get("type") not in ("Z", "S3"):
            refuse("group: unknown group")
        self.modulus = size(record(x, ["type", "m"], "group")[1], "m") if x["type"] == "Z" else None
        if x["type"] == "S3":
            record(x, ["type"], "group")
        self.one = 0 if self.modulus else (0, 1, 2)

    def read(self, x, where):
        if self.modulus:
            return natural(x, where, self.modulus)
        p = tuple(natural(v, where, 3) for v in items(x, where, 3))
        if len(set(p)) != 3:
            refuse(f"{where}: not a permutation")
        return p

    def mul(self, a, b):
        return (a + b) % self.modulus if self.modulus else tuple(b[i] for i in a)

    def inv(self, a):
        return -a % self.modulus if self.modulus else tuple(a.index(i) for i in range(3))


class Graph:
    def __init__(self, x, group):
        vertices, edges = record(x, ["vertices", "edges"], "graph")
        self.group = group
        self.n = size(vertices, "vertices")
        self.edges = []
        for e in items(edges, "edges", limit=MAX_SIZE):
            u, v, label = items(e, "edges", 3)
            self.edges.append((natural(u, "edges", self.n), natural(v, "edges", self.n),
                               group.read(label, "edges")))
        size(len(self.edges), "edges")

    def satisfied(self, phi, e):
        u, v, label = self.edges[e]
        return self.group.mul(self.group.inv(phi[u]), phi[v]) == label

    def read_walk(self, x):
        steps = [items(s, "walk", 2) for s in items(x, "walk")]
        return [(natural(e, "walk", len(self.edges)), flag(d, "walk")) for e, d in steps]

    def end(self, u, walk):
        """End of the walk, or None when two consecutive steps do not fit together."""
        for e, forward in walk:
            a, b = self.edges[e][:2] if forward else self.edges[e][1::-1]
            if a != u:
                return None
            u = b
        return u

    def holonomy(self, walk):
        h = self.group.one
        for e, forward in walk:
            label = self.edges[e][2]
            h = self.group.mul(h, label if forward else self.group.inv(label))
        return h


def check_potential(c):
    group, graph, phi = record(c, ["group", "graph", "potential"], "potential")
    group = Group(group)
    graph = Graph(graph, group)
    phi = [group.read(v, "potential") for v in items(phi, "potential", graph.n)]
    f = Faults()
    f.need(all(graph.satisfied(phi, e) for e in range(len(graph.edges))), "EDGE_VIOLATED")
    return f


def check_frustrated(c):
    group, graph, start, walk, claimed = record(
        c, ["group", "graph", "start", "walk", "holonomy"], "frustrated")
    group = Group(group)
    graph = Graph(graph, group)
    start = natural(start, "start", graph.n)
    walk = graph.read_walk(walk)
    claimed = group.read(claimed, "holonomy")
    end, h = graph.end(start, walk), graph.holonomy(walk)
    f = Faults()
    f.need(end is not None, "WALK_BROKEN")
    f.need(end is None or end == start, "WALK_OPEN")
    f.need(h == claimed, "HOLONOMY_MISMATCH")
    f.need(h != group.one, "HOLONOMY_TRIVIAL")
    return f


def check_packing(c):
    group, graph, cost, packing, floor, witness, minimum = record(
        c, ["group", "graph", "cost", "packing", "floor", "witness", "minimum"], "packing")
    group = Group(group)
    graph = Graph(graph, group)
    cost = vector(cost, len(graph.edges), "cost")
    rows = []
    for q in items(packing, "packing"):
        weight, start, walk = items(q, "packing", 3)
        rows.append((rational(weight, "packing"), natural(start, "packing", graph.n), graph.read_walk(walk)))
    floor, minimum = rational(floor, "floor"), rational(minimum, "minimum")
    phi = [group.read(v, "witness") for v in items(witness, "witness", graph.n)]

    ends = [(start, graph.end(start, walk)) for _, start, walk in rows]
    load = [sum((w for w, _, walk in rows if any(e == d for d, _ in walk)), Fraction(0))
            for e in range(len(graph.edges))]
    paid = sum((cost[e] for e in range(len(cost)) if not graph.satisfied(phi, e)), Fraction(0))
    whole = all(x.denominator == 1 for x in cost)
    f = Faults()
    f.need(all(w >= 0 for w, _, _ in rows), "WEIGHT_NEGATIVE")
    f.need(all(end is not None for _, end in ends), "WALK_BROKEN")
    f.need(all(end is None or end == start for start, end in ends), "WALK_OPEN")
    f.need(all(graph.holonomy(walk) != group.one for _, _, walk in rows), "HOLONOMY_TRIVIAL")
    f.need(all(a <= b for a, b in zip(load, cost)), "EDGE_OVERLOADED")
    f.need(sum((w for w, _, _ in rows), Fraction(0)) == floor, "FLOOR_MISMATCH")
    f.need(paid == minimum, "WITNESS_MISMATCH")
    f.need(minimum <= floor or (whole and minimum < floor + 1), "NOT_OPTIMAL")
    return f


# ------------------------------------------------------------------ interface certificates
def connected(s, t, edges):
    """Undirected reachability: grow the set of reached vertices until it stops growing."""
    seen = {s}
    while True:
        new = {b for e in edges for a, b in (e, e[::-1]) if a in seen} - seen
        if not new:
            return t in seen
        seen |= new


class Task:
    """A predicate split between two sides, with readers for both inputs and range tests."""

    def __init__(self, x):
        kind = x.get("type") if type(x) is dict else None
        self.allows, self.group = lambda u: True, None
        if kind in ("equality", "disjointness"):
            k = size(record(x, ["type", "k"], "task")[1], "k")
            self.left = self.right = lambda u: natural(u, "input")
            self.allows = lambda u: u < 2 ** k
            self.fn = (lambda u, v: u == v) if kind == "equality" else (lambda u, v: u & v == 0)
        elif kind == "connectivity":
            _, n, s, t = record(x, ["type", "n", "s", "t"], "task")
            n = size(n, "n")
            s, t = natural(s, "s", n), natural(t, "t", n)

            def read(u):
                pairs = [items(e, "input", 2) for e in items(u, "input", limit=MAX_SIZE)]
                return tuple((natural(a, "input", n), natural(b, "input", n)) for a, b in pairs)
            self.left = self.right = read
            self.fn = lambda u, v: connected(s, t, u + v)
        elif kind == "product":
            group = Group(record(x, ["type", "group"], "task")[1])
            self.group = group
            self.left = self.right = lambda u: group.read(u, "input")
            self.fn = group.mul
        elif kind == "table":
            rows = items(record(x, ["type", "rows"], "task")[1], "rows", limit=MAX_SIZE)
            size(len(rows), "rows")
            width = size(len(items(rows[0], "rows", limit=MAX_SIZE)), "rows")
            rows = [[natural(v, "rows") for v in items(r, "rows", width)] for r in rows]
            self.left = lambda u: natural(u, "input", len(rows))
            self.right = lambda v: natural(v, "input", width)
            self.fn = lambda u, v: rows[u][v]
        else:
            refuse("task: unknown task")
        self.boolean = kind in ("equality", "disjointness", "connectivity")

    def value(self, x):
        if self.boolean:
            return flag(x, "value")
        return self.group.read(x, "value") if self.group else natural(x, "value")


def check_fooling(c):
    task, pairs, value, count, messages = record(c, ["task", "pairs", "value", "size", "messages"], "fooling")
    task = Task(task)
    pairs = [items(p, "pairs", 2) for p in items(pairs, "pairs")]
    pairs = [(task.left(u), task.right(v)) for u, v in pairs]
    value = task.value(value)
    count, messages = natural(count, "size"), natural(messages, "messages")
    f = Faults()
    f.need(all(task.allows(u) and task.allows(v) for u, v in pairs), "INPUT_RANGE")
    f.need(all(task.fn(u, v) == value for u, v in pairs), "DIAGONAL_WRONG")
    f.need(all(task.fn(a[0], b[1]) != value or task.fn(b[0], a[1]) != value
               for i, a in enumerate(pairs) for b in pairs[i + 1:]), "CROSS_OPEN")
    f.need(len(pairs) == count, "SIZE_MISMATCH")
    f.need(messages < count, "MESSAGES_SUFFICE")
    return f


def check_rows(c):
    task, inputs, probes, count, messages = record(c, ["task", "inputs", "probes", "size", "messages"], "rows")
    task = Task(task)
    inputs = [task.left(u) for u in items(inputs, "inputs")]
    probes = [task.right(v) for v in items(probes, "probes")]
    count, messages = natural(count, "size"), natural(messages, "messages")
    table = [tuple(task.fn(u, v) for v in probes) for u in inputs]
    f = Faults()
    f.need(all(task.allows(u) for u in inputs) and all(task.allows(v) for v in probes), "INPUT_RANGE")
    f.need(len(set(table)) == len(table), "ROWS_EQUAL")
    f.need(len(inputs) == count, "SIZE_MISMATCH")
    f.need(messages < count, "MESSAGES_SUFFICE")
    return f


CHECKERS = {
    "chain": check_chain, "shield": check_shield, "power": check_power, "split": check_split,
    "potential": check_potential, "frustrated": check_frustrated, "packing": check_packing,
    "fooling": check_fooling, "rows": check_rows,
}


def check(cert):
    """List of obstruction tags; empty means accepted. Raises Malformed on anything else."""
    if type(cert) is not dict:
        refuse("certificate: expected an object")
    kind = cert.get("kind")
    if type(kind) is not str or kind not in CHECKERS:
        refuse("certificate: unknown kind")
    return list(CHECKERS[kind]({k: v for k, v in cert.items() if k != "kind"}))


# ------------------------------------------------------------------ JSON input
def load(text):
    """Strict JSON: no floating point, no NaN, no repeated keys."""
    def unique(pairs):
        d = dict(pairs)
        if len(d) != len(pairs):
            refuse("json: repeated key")
        return d

    def no_float(token):
        refuse(f"json: {token[:20]} is not exact")
    try:
        return json.loads(text, object_pairs_hook=unique, parse_float=no_float, parse_constant=no_float)
    except Malformed:
        raise
    except (ValueError, RecursionError) as e:
        raise Malformed(f"json: {type(e).__name__}") from None


def main(argv):
    if len(argv) != 2:
        print("usage: hybrid_algebra_cert_checker.py FILE.json")
        return 2
    try:
        with open(argv[1], encoding="utf-8") as fh:
            data = load(fh.read())
    except (OSError, UnicodeDecodeError, Malformed) as e:
        print(f"malformed: {e}")
        return 2
    if type(data) is dict and "kind" not in data:
        named = list(data.items())
    else:
        named = list(enumerate(data if type(data) is list else [data]))
    if not named:
        print("malformed: no certificate in the file")
        return 2
    status = 0
    for name, cert in named:
        try:
            tags = check(cert)
            print(f"{name}: " + ("accepted" if not tags else "rejected " + " ".join(tags)))
            status = max(status, 1 if tags else 0)
        except Malformed as e:
            print(f"{name}: malformed: {e}")
            status = 2
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv))
