"""Exact settled switching of the mapped tiles. All accounting uses integers and Fractions.

One unit is one edge driving one input pin. Columns of independent situations are packed into
Python integers, so each net holds one bit per column.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm
from random import Random
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tile_common import ASYNC, SYNC, HERE, load, loads, need, topo

RATES = (0, 25, 50, 75, 85, 90, 95, 99)
TREES = (0, 15, 25, 50)
MASK = (1 << 20) - 1
SEED = 20261226


def gate(t, x, full):
    a, b = x[0], x[-1]
    if t == "MUX":
        return (a & ~b) | (x[1] & b)
    return {"XOR": a ^ b, "XNOR": full ^ a ^ b, "NOT": full ^ a, "OR": a | b, "AND": a & b,
            "NAND": full ^ (a & b), "NOR": full ^ (a | b), "BUF": a}[t]


# ------------------------------------------------------------- architectural model

def lanes(w):
    return [w >> 8 * k & 255 for k in range(4)]


def pack(xs):
    return sum(x << 8 * k for k, x in enumerate(xs))


def flags(a, b):
    nz = sum(1 << k for k, (x, y) in enumerate(zip(lanes(a), lanes(b))) if x and y)
    return int(nz != 0), nz


def dot(a, b):
    return sum(x * y for x, y in zip(lanes(a), lanes(b)))


def merge(old, new, nz):
    """Lane-gated register update."""
    return pack(n if nz >> k & 1 else o for k, (o, n) in enumerate(zip(lanes(old), lanes(new))))


def cycle(tiles):
    """Periodic lane-gated state for a cyclic list of live tiles: regs[k] is the state before tile k."""
    regs, ar, br, v = [], 0, 0, 0
    for _ in range(2):
        regs = []
        for a, b in tiles:
            regs.append((ar, br, v))
            v = flags(a, b)[1]
            ar, br = merge(ar, a, v), merge(br, b, v)
    sums, s = [], 0
    for a, b in tiles:
        sums.append(s)
        s = (s + dot(a, b)) & MASK
    need(s == 0, "stream does not close the accumulator")
    return regs, sums


def close(tiles, rng):
    """Append one dense tile so the accumulator returns to its start value."""
    target = -sum(dot(a, b) for a, b in tiles) & MASK
    while target > 200000:
        a, b = 0xFFFFFFFF, rng.getrandbits(32) | 0x80808080
        tiles.append((a, b))
        target = (target - dot(a, b)) & MASK
    while True:
        a = [rng.randint(1, 255) for _ in range(3)]
        b = [rng.randint(1, 255) for _ in range(3)]
        rest = target - sum(x * y for x, y in zip(a, b))
        for x in range(1, 256):
            if rest > 0 and rest % x == 0 and rest // x < 256:
                tiles.append((pack(a + [x]), pack(b + [rest // x])))
                return tiles


# ------------------------------------------------------------- netlist evaluation

class Net:
    def __init__(self, nl):
        self.nl, self.top = nl, nl["top"]
        self.ports = {p: bits for p, (_, bits) in nl["ports"].items()}
        self.names = nl["names"]
        self.order = topo(nl["cells"])
        self.load = loads(nl)
        self.cap = sum(self.load.values())
        self.seq = {c[3]: c for c in nl["cells"] if c[0] in ("DLAT", "DFF", "DFFN", "ICG")}
        self.sinks = len(self.seq)
        self.sync = "clk" in self.ports
        self.tag = "nz" in self.ports

    def eval(self, v, full, hold=None):
        v.update({"0": 0, "1": full})
        for t, name, ins, y in self.order:
            v[y] = hold[y] if hold and ".u_dly." in "." + name else gate(t, [v[b] for b in ins], full)
        return v

    def columns(self, fields, rows):
        """rows: tuples in field order. Returns one packed integer per net."""
        v = {}
        for f, words in zip(fields, zip(*rows)):
            for j, b in enumerate(self.names.get(f) or self.ports[f]):
                v[b] = int("".join("1" if w >> j & 1 else "0" for w in reversed(words)), 2)
        return v

    def data(self, v, w):
        return sum(n * (v[b] ^ w[b]).bit_count() for b, n in self.load.items() if b in v and b in w)


class Sync(Net):
    """Vector: data load toggles, flip-flop clock-pin edges, clock-gate clock-pin edges."""

    def fields(self):
        f = ["a", "b", "ar", "br", "acc"]
        f += ["v", "en"] if self.top != SYNC[0] else []
        return f + (["tnz", "nz"] if self.tag else [])

    def rows(self, states):
        """state: a, b, ar, br, acc, v, en, tnz, nz."""
        n = len(self.fields())
        if self.top == SYNC[0]:
            return [s[:5] for s in states]
        return [s[:n] for s in states]

    def count(self, before, after):
        full = (1 << len(before)) - 1
        v = self.eval(self.columns(self.fields(), self.rows(before)), full)
        w = self.eval(self.columns(self.fields(), self.rows(after)), full)
        clk = {self.ports["clk"][0]: full}

        def pulses(b):
            if b not in clk:
                _, _, (ck, en), _ = self.seq[b]
                clk[b] = pulses(ck) & v[en]
            return clk[b]
        out = [self.data(v, w), 0, 0]
        for q, (t, _, ins, _) in self.seq.items():
            if t == "ICG":
                out[2] += 2 * pulses(ins[0]).bit_count()
            else:
                d, ck = ins
                need(v[q] ^ ((v[d] ^ v[q]) & pulses(ck)) == w[q], self.top + " register update")
                out[1] += 2 * pulses(ck).bit_count()
        return out


class Nrz(Net):
    """Vector: data load toggles, accumulator clock-pin edges, latch enable-pin edges."""

    def ctl(self, inst):
        return next(c[3] for c in self.nl["cells"] if c[1].endswith("u_ctl." + inst))

    def count(self, before, after, phase=0):
        """Rows (a, b, tnz, nz, ar, br, v, acc). One token per column, handshake from phase to 1-phase."""
        n = len(before)
        full = (1 << n) - 1
        inp = ["a", "b"] + (["tnz", "nz"] if self.tag else [])
        pick = (lambda r: r[:4]) if self.tag else (lambda r: r[:2])
        regs = ["ar", "br", "v", "acc"]
        r0, t0, t1 = self.ctl("u_join"), self.ctl("u_t0"), self.ctl("u_t1")
        x, ack = self.ctl("u_x"), self.ports["ack_a"][0]
        live = int("".join(str(r[2]) for r in reversed(after)), 2)
        ph = full if phase else 0
        idle = {self.ports["req_a"][0]: ph, self.ports["req_b"][0]: ph, r0: ph, t1: 0, t0: ph}
        s = [self.columns(inp + regs, [pick(r) + r[4:] for r in before]) | idle]
        self.eval(s[0], full)

        def step(change, hold=False):
            v = {b: s[-1][b] for b in s[-1] if b in self.seq or b == r0 or b in portbits}
            v.update(change)
            s.append(self.eval(v, full, s[-1] if hold else None))
        portbits = {b for p, (d, bits) in self.nl["ports"].items() if d == "input" for b in bits}
        new = self.columns(inp + regs, [pick(r) + r[4:] for r in after])
        step({b: new[b] for f in inp for b in self.ports[f]})
        step({self.ports["req_a"][0]: ph ^ full})
        step({self.ports["req_b"][0]: ph ^ full, r0: ph ^ full})
        acc = set(self.names["acc"])
        opened = {b: new[b] for f in ("ar", "br", "v") for b in self.names[f]}
        step(opened | {t0: s[-1][t0] ^ (full ^ live), t1: live}, hold=True)
        need(s[-1][x] == live, "enable high exactly for live tiles")
        need(all(self.seq[b][0] == "DLAT" for b in opened), "operand storage")
        for b in opened:
            d, en = self.seq[b][2]
            need((s[-1][d] ^ s[-1][b]) & s[-1][en] == 0, "open latch follows data")
            need((s[-2][b] ^ s[-1][b]) & ~s[-1][en] == 0, "closed latch moved")
        for b in acc:
            need((s[-1][self.seq[b][2][0]] & live) | (s[-1][b] & ~live) == new[b], "accumulator capture")
        step({b: new[b] for b in acc})
        need(s[-1][x] == 0 and s[-1][ack] == ph ^ full, "handshake closes")
        need(s[-1][self.ctl("u_d0")] == s[-1][t0] and s[-1][self.ctl("u_d1")] == s[-1][t1], "select fixed point")
        out = [0, 0, 0]
        for v, w in zip(s, s[1:]):
            out[0] += self.data(v, w)
            for t, _, ins, _ in self.seq.values():
                out[1 if t == "DFFN" else 2] += (v[ins[1]] ^ w[ins[1]]).bit_count()
        # Three internal nets of the Muller gate and its feedback pin move once per token.
        out[0] += 4 * n
        return out


def cost(net, m, r, h=1, lam=0, f=1):
    """r: clock-tree load as a share of data load, spread over the storage and clock-gate sinks.
    h: extra internal load per clock-gate edge. lam: share of that per-sink load also charged to the
    clockless enables. f: flip-flop clock-pin load relative to a latch enable pin."""
    data, ff, other = m
    tree = r * F(net.cap, net.sinks)
    if net.sync:
        return data + f * ff + (1 + h) * other + tree * (ff + other)
    return data + f * ff + other + lam * tree * (ff + other)


# ------------------------------------------------------------- stationary model

def contexts(net, tiles, regs, sums, x, y, z):
    """Previous, current and next live flags. k indexes the next live tile."""
    n, before, after = len(tiles), [], []

    def inputs(k, live):
        held = regs[k][:2] if net.tag else (0, 0)
        if not live:
            return held + (0, 0)
        a, b = tiles[k % n]
        t, nz = flags(a, b)
        if net.tag:
            a, b = merge(held[0], a, nz), merge(held[1], b, nz)
        return a, b, t, nz

    def stored(k):
        return regs[k % n] + (sums[k % n],)
    for k in range(n):
        if not net.sync:
            j = (k - 1) % n
            ia = inputs(j, 1) if x else inputs(k, 0)
            before.append(ia + stored(k))
            after.append(inputs(k, y) + stored(k + y))
            continue
        pair = []
        for i, prev, now in ((k, x, y), ((k + y) % n, y, z)):
            a, b, t, nz = inputs(i, now)
            acc = sums[(i - prev) % n]
            if net.top == SYNC[0]:
                ar, br = tiles[(i - 1) % n] if prev else (0, 0)
                pair.append((a, b, ar, br, acc, 0, 0, t, nz))
            else:
                ar, br, v = regs[i]
                pair.append((a, b, ar, br, acc, v, prev, t, nz))
        before.append(pair[0])
        after.append(pair[1])
    return before, after


def stationary(nets, tiles):
    """coeff[net][i] multiplies p^i (1-p)^(3-i) / period, i being the number of zero tiles among three."""
    regs, sums = cycle(tiles)
    out = []
    for net in nets:
        coeff = [[0, 0, 0] for _ in range(4)]
        for x, y, z in product((0, 1), repeat=3):
            m = net.count(*contexts(net, tiles, regs, sums, x, y, z))
            if not net.sync and z == 0:
                need(m == net.count(*contexts(net, tiles, regs, sums, x, y, z), phase=1), "phase symmetry")
            i = 3 - x - y - z
            coeff[i] = [p + q for p, q in zip(coeff[i], m)]
        out.append(coeff)
    return out


# ------------------------------------------------------------- finite traces

def trace(net, tokens):
    """Architectural states for one stream from reset, with two drain slots for the clocked pipeline."""
    seq = tokens + [(0, 0)] * (2 if net.sync else 0)
    ar = br = v = en = acc = 0
    ia = ib = 0
    states, before, after = [], [], []
    last = (0, 0, 0, 0)
    for a, b in seq:
        t, nz = flags(a, b)
        if net.tag:
            ia, ib = merge(ia, a, nz), merge(ib, b, nz)
        else:
            ia, ib = a, b
        if net.sync:
            states.append((ia, ib, ar, br, acc, v, en, t, nz))
            base = net.top == SYNC[0]
            if base:
                acc = (acc + dot(ar, br)) & MASK
                ar, br = ia, ib
                continue
            if en:
                acc = (acc + sum(x * y for k, (x, y) in enumerate(zip(lanes(ar), lanes(br))) if v >> k & 1)) & MASK
            if t:
                ar, br, v = merge(ar, ia, nz), merge(br, ib, nz), nz
            en = t
        else:
            before.append(last + (ar, br, v, acc))
            last = (ia, ib, t, nz)
            if t:
                ar, br, v = merge(ar, ia, nz), merge(br, ib, nz), nz
                acc = (acc + dot(a, b)) & MASK
            after.append(last + (ar, br, v, acc))
    if net.sync:
        states.append((ia, ib, ar, br, acc, v, en, 0, 0))
        before, after = states[:-1], states[1:]
    need(acc == sum(dot(a, b) for a, b in tokens) & MASK, "trace total")
    return before, after


def workloads():
    """Structured streams. Weight and activation bytes are uniform on the stated nonzero ranges."""
    rng = Random(SEED)
    n = 4000

    def word(live, hi=255):
        return pack(rng.randint(1, hi) if k else 0 for k in live)
    out = {}
    pairs = [m for m in range(16) if m.bit_count() == 2]

    def two_of_four():
        m = rng.choice(pairs)
        return [m >> k & 1 for k in range(4)]

    def relu(q):
        return [rng.random() * 100 >= q for _ in range(4)]
    ones = [1] * 4
    out["dense"] = [(word(ones), word(ones)) for _ in range(n)]
    out["weights 2:4"] = [(word(ones), word(two_of_four())) for _ in range(n)]
    for q in (50, 75, 90):
        out[f"ReLU {q}%"] = [(word(relu(q)), word(ones)) for _ in range(n)]
    for q in (50, 75, 90):
        out[f"2:4 and ReLU {q}%"] = [(word(relu(q)), word(two_of_four())) for _ in range(n)]
    out["block 1x4 at 75%, ReLU 50%"] = [(word(relu(50)), word(ones if rng.random() < .25 else [0] * 4))
                                        for _ in range(n)]
    out["4-bit, ReLU 75%"] = [(word(relu(75), 15), word(ones, 15)) for _ in range(n)]
    return out


# ------------------------------------------------------------- exact roots

def primitive(coeff):
    m = lcm(*(F(x).denominator for x in coeff))
    c = [int(x * m) for x in coeff]
    g = gcd(*c)
    return [x // g for x in c] if g else c


def sturm_roots(c):
    """Isolate the roots of sum c[i] p^i (1-p)^(3-i) strictly inside (0,1) to 1e-12."""
    poly = [F(0)] * 4
    for i, x in enumerate(c):
        for j, s in enumerate([[1, -3, 3, -1], [1, -2, 1], [1, -1], [1]][i]):
            poly[i + j] += x * s

    def trim(p):
        while p and p[-1] == 0:
            p = p[:-1]
        return p

    def rem(a, b):
        a = list(a)
        while len(a) >= len(b):
            q = a[-1] / b[-1]
            for i, x in enumerate(b):
                a[len(a) - len(b) + i] -= q * x
            a = a[:-1]
        return trim(a)

    def at(p, x):
        y = F(0)
        for k in reversed(p):
            y = y * x + k
        return y
    poly = trim(poly)
    if len(poly) < 2:
        return []
    chain = [poly, trim([i * x for i, x in enumerate(poly)][1:])]
    while len(chain[-1]) > 1:
        r = rem(chain[-2], chain[-1])
        if not r:
            break
        chain.append([-x for x in r])

    def changes(x):
        s = [v > 0 for v in (at(p, x) for p in chain) if v]
        return sum(a != b for a, b in zip(s, s[1:]))
    roots = []

    def split(lo, hi):
        k = changes(lo) - changes(hi)        # roots in (lo, hi]
        if k == 0:
            return
        if hi - lo <= F(1, 10 ** 12):
            need(k == 1, "unresolved double root")
            roots.append([lo, hi])
            return
        mid = (lo + hi) / 2
        split(lo, mid)
        split(mid, hi)
    split(F(0), F(1))
    return [r for r in roots if not (r[1] == 1 and at(poly, F(1)) == 0)]


def crossover(diff):
    """diff[i] is (clockless - clocked) weight on p^i (1-p)^(3-i). Report where the sign is negative."""
    c = primitive(diff)
    roots = sturm_roots(c)

    def sign(p):
        s = sum(x * p ** i * (1 - p) ** (3 - i) for i, x in enumerate(c))
        return (s > 0) - (s < 0)
    cut = [F(0)] + [r[0] for r in roots] + [F(1)]
    tops = [F(0)] + [r[1] for r in roots] + [F(1)]
    pieces = [sign((a + b) / 2) for a, b in zip(tops, cut[1:])]
    # Long runs of live and of zero tiles have no boundary terms, so the tie is one rational number.
    live, zero = c[0], c[3]
    line = str(F(live, live - zero)) if live * zero < 0 else None
    return {"polynomial": c, "roots": [[str(a), str(b)] for a, b in roots], "sign": pieces,
            "at_zero": sign(F(0)), "at_one": sign(F(1)), "clustered_tie": line}


def region(c):
    """Readable range of tile sparsity where the clockless tile is strictly cheaper."""
    cut = [0.0] + [float(F(a)) for a, _ in c["roots"]] + [1.0]
    win = [[cut[i], cut[i + 1]] for i, s in enumerate(c["sign"]) if s < 0]
    if not win:
        return "never"
    if win == [[0.0, 1.0]] and c["at_zero"] < 0 and c["at_one"] < 0:
        return "always"
    parts = []
    for lo, hi in win:
        if lo == 0.0:
            parts.append(f"p < {100 * hi:.4f}%" if hi < 1 else "0 < p < 1")
        elif hi == 1.0:
            parts.append(f"p > {100 * lo:.4f}%")
        else:
            parts.append(f"{100 * lo:.4f}% < p < {100 * hi:.4f}%")
    return " or ".join(parts)


PAIRS = [("plain/baseline", 0, 2), ("plain/gated", 0, 3), ("tagged/baseline", 1, 2),
         ("tagged/gated", 1, 3), ("tagged/gated tagged", 1, 4)]
SCENARIOS = [("no local tree", 1, 0, 1), ("equal leaf tree", 1, 1, 1), ("half leaf tree", 1, F(1, 2), 1),
             ("free clock-gate internals", 0, 1, 1), ("costly clock-gate internals", 2, 1, 1),
             ("two-latch flip-flops", 1, 1, 2)]


def measure():
    nets = [Nrz(load(t)) for t in ASYNC] + [Sync(load(t)) for t in SYNC]
    report = {"load_and_sinks": {n.top: [n.cap, n.sinks] for n in nets}, "models": {}, "workloads": {}}
    rng = Random(SEED)
    live = {"dense": lambda: (pack(rng.randint(1, 255) for _ in range(4)), pack(rng.randint(1, 255) for _ in range(4)))}

    def half():
        a, b = live["dense"]()
        m = rng.sample(range(4), 2)
        return a, pack(x if k in m else 0 for k, x in enumerate(lanes(b)))
    live["2:4"] = half
    for name, draw in live.items():
        tiles = close([draw() for _ in range(2000)], rng)
        coeff = stationary(nets, tiles)
        rep = {"period": len(tiles), "coeff": dict(zip([n.top for n in nets], coeff)), "crossover": {}, "sweep": {}}
        for label, h, lam, f in SCENARIOS:
            for tree in TREES:
                r = F(tree, 100)
                c = [[cost(n, row, r, h, lam, f) for row in m] for n, m in zip(nets, coeff)]
                rep["crossover"][f"{label}/{tree}"] = {
                    k: crossover([x - y for x, y in zip(c[i], c[j])]) for k, i, j in PAIRS}
                if label in ("no local tree", "equal leaf tree"):
                    for q in RATES:
                        p = F(q, 100)
                        e = [sum(x * p ** i * (1 - p) ** (3 - i) for i, x in enumerate(m)) / len(tiles) for m in c]
                        rep["sweep"][f"{label}/{tree}/{q}"] = {
                            "per_tile": [str(x) for x in e], "ratio": {k: str(e[i] / e[j]) for k, i, j in PAIRS}}
        report["models"][name] = rep
    for name, tokens in workloads().items():
        rep = {"tiles": len(tokens), "zero_tiles": sum(not flags(a, b)[0] for a, b in tokens), "ratio": {}}
        raw = [n.count(*trace(n, tokens)) for n in nets]
        rep["raw"] = dict(zip([n.top for n in nets], raw))
        for label, h, lam, f in SCENARIOS[:2]:
            for tree in TREES:
                e = [cost(n, m, F(tree, 100), h, lam, f) for n, m in zip(nets, raw)]
                rep["ratio"][f"{label}/{tree}"] = {k: str(e[i] / e[j]) for k, i, j in PAIRS}
        report["workloads"][name] = rep
    return report


if __name__ == "__main__":
    if "--table" in sys.argv:
        with open(os.path.join(HERE, "ENERGY.json")) as f:
            rep = json.load(f)
        for name, m in rep["models"].items():
            print("==", name)
            for k, v in m["crossover"].items():
                print(f"{k:34}", " | ".join(region(c) for c in v.values()))
        sys.exit(0)
    print(json.dumps(measure(), sort_keys=True, indent=1))
