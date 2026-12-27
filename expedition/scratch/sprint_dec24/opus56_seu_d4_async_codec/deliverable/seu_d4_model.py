"""Shared exact models: code definitions (written from the mathematics, not from the RTL) and two gate simulators."""
import heapq, json, os
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
pc = int.bit_count
N_OF = {15: 15, 16: 16, 14: 14, 18: 18, 20: 20, 8: 16}
W_OF = {15: 6, 16: 6, 14: 6, 18: 9, 20: 5, 8: 8}
NAME = {15: "IQ15", 16: "IQ16", 14: "PSL14", 18: "dual-rail+parity", 20: "1-of-4 x5", 8: "dual-rail"}
CORE = {15: "iq15", 16: "iq16", 14: "psl14", 18: "drp18", 20: "q20", 8: "dr16"}

def dmin(words): return min(pc(a ^ b) for a, b in combinations(words, 2))

# ---------------------------------------------------------------- codes
def join(groups): return sum(g << 4 * i for i, g in enumerate(groups))

def iq16(byte):
    v = [byte & 3, byte >> 2 & 3, byte >> 4 & 3]; v.append(v[0] ^ v[1] ^ v[2])
    return join([(1 << x) ^ (15 if g == byte >> 6 else 0) for g, x in enumerate(v)])

def affine(s, u): return sum((s ^ (pc(u & j) & 1)) << j for j in range(4))        # word {s + u.j : j in F2^2}
GF4 = {1: (2, 3), 2: (3, 1), 3: (1, 2)}                                             # slope r -> (w*r, w^2*r) in the RTL's bit order

def iq15(byte):
    t, q, lo = byte >> 6, byte >> 4 & 3, byte & 15
    if (t == 3) != (q != 0):                                                        # odd family: the 160 IQ16 words that avoid wire 12
        v = [lo & 3, lo >> 2, 0, q]; v[2] = v[0] ^ v[1] ^ q
        w = join([(1 << x) ^ (15 if g == t else 0) for g, x in enumerate(v)])
    else:                                                                           # even family: slopes {1,2,3} on three groups, one group empty
        r = 3 ^ t ^ q; y, z = GF4[r] if t != 3 else GF4[r][::-1]; b = [lo >> i & 1 for i in range(3)]
        if lo < 8: w = join([affine(b[0], r), affine(b[1], y), affine(b[2], z), 0])
        elif lo & 4: w = join([affine(b[0], r), 0, affine(b[1], y), affine(0, z)])
        else: w = join([affine(b[0], r), affine(b[1], y), 0, affine(0, z)])
    if w >> 12 & 1: raise RuntimeError("wire 12 used")
    return w & 0xfff | w >> 13 << 12

def psl_orbits():
    """PSL(2,13) on the 14 points of the projective line (13 = infinity): group order and the orbits on 6-subsets."""
    def move(a, b, c, d):
        out = []
        for x in range(14):
            n, e = (a, c) if x == 13 else ((a * x + b) % 13, (c * x + d) % 13)
            out.append(13 if e == 0 else n * pow(e, -1, 13) % 13)
        return tuple(out)
    squares = {x * x % 13 for x in range(1, 13)}
    G = {move(a, b, c, d) for a in range(13) for b in range(13) for c in range(13) for d in range(13) if (a * d - b * c) % 13 in squares}
    seen, orbits = set(), []
    for S in combinations(range(14), 6):
        if sum(1 << i for i in S) in seen: continue
        o = {sum(1 << g[i] for i in S) for g in G}; seen |= o; orbits.append((S, o))
    return len(G), orbits

def psl14_table():
    """byte -> word, parsed from the generated Verilog table; every claim about it is checked, not assumed"""
    T = {}
    with open(os.path.join(HERE, "psl14_codec.sv")) as f:
        for ln in f:
            ln = ln.strip()
            if ln.startswith("8'd") and "14'h" in ln: T[int(ln[3:ln.index(":")])] = int(ln.split("14'h")[1].rstrip(";"), 16)
    return T

def spec_table(code):
    if code == 15: return [iq15(b) for b in range(256)]
    if code == 16: return [iq16(b) for b in range(256)]
    if code == 14: T = psl14_table(); return [T[b] for b in range(256)]
    if code == 18: return [(b | (pc(b) & 1) << 8) << 9 | 511 ^ (b | (pc(b) & 1) << 8) for b in range(256)]
    if code == 8: return [b << 8 | 255 ^ b for b in range(256)]
    if code == 20:
        out = []
        for b in range(256):
            v = [b >> 2 * i & 3 for i in range(4)]; v.append(v[0] ^ v[1] ^ v[2] ^ v[3]); out.append(join([1 << x for x in v]))
        return out
    raise RuntimeError("unknown code")

S2X8 = {d: (5 if d == 12 else 1 << (d >> 2) | 16 << (d & 3)) for d in range(16)}     # silic0n#14, one 4-bit lane
def s2x8(b): return S2X8[b & 15] | S2X8[b >> 4] << 8

# ---------------------------------------------------------------- event-driven simulator (transport delay, same semantics as silic0n#14)
OPS = {"$_AND_": 0, "$_OR_": 1, "$_XOR_": 2, "$_NOT_": 3, "WIRE": 4, "$_DLATCH_N_": 5, "$_DLATCH_PN0_": 6, "$_DFF_PN0_": 7, "$_DFF_NN0_": 8, "seu_rise_delay": 9,
       "$_XNOR_": 10, "$_DLATCH_P_": 11, "$_DLATCH_NN0_": 12, "fall_delay": 13}                 # second row: mutants only
class Sim:
    """cell = [op, in1, in2, out, delay, reset, T, event id]; in1 is A, D or a; in2 is B, E or C"""
    def __init__(s): s.v = {"0": 0, "1": 1, "x": 0}; s.fan = {}; s.q = []; s.t = 0; s.n = 0; s.hook = {}; s.ev = 0; s.macros = []
    def cell(s, typ, p, dly, T=0):
        x = p.get("A", p.get("D", p.get("a"))); y = p.get("B", p.get("E", p.get("C"))); o = p.get("Y", p.get("Q", p.get("y")))
        c = [OPS[typ], x, y, o, dly, p.get("R"), T, 0]
        for pin, nt in p.items():
            s.v.setdefault(nt, 0)
            if pin not in ("Y", "Q", "y"): s.fan.setdefault(nt, []).append((c, pin == "C"))
        if typ in ("seu_rise_delay", "fall_delay"): s.macros.append(c)
        return c
    def put(s, net, val, dt=0): s.n += 1; heapq.heappush(s.q, (s.t + dt, s.n, net, val))
    def poke(s, k, net, val, t): heapq.heappush(s.q, (t, k, net, val))               # k <= 0: before every other event at time t
    def evalc(s, c, clocked):
        op, a, b, y, d = c[0], c[1], c[2], c[3], c[4]; v = s.v
        if op == 0: r = v[a] & v[b]
        elif op == 1: r = v[a] | v[b]
        elif op == 2: r = v[a] ^ v[b]
        elif op == 3: r = 1 - v[a]
        elif op == 4: r = v[a]
        elif op == 5:
            if v[b]: return
            r = v[a]
        elif op == 6:
            if not v[c[5]]: r = 0
            elif v[b]: r = v[a]
            else: return
        elif op <= 8:
            if not v[c[5]]: r = 0
            elif clocked and v[b] == (op == 7): r = v[a]
            else: return
        elif op == 10: r = 1 - (v[a] ^ v[b])
        elif op == 11:
            if not v[b]: return
            r = v[a]
        elif op == 12:
            if not v[c[5]]: r = 0
            elif not v[b]: r = v[a]
            else: return
        elif op == 13:                                    # mutant: rises at once, falls T later
            c[7] += 1
            if not v[a]: s.n += 1; heapq.heappush(s.q, (s.t + c[6], s.n, c, c[7])); return
            r = 1
        else:                                             # y rises T after a, unless a fell in between; falls with a
            c[7] += 1
            if v[a]: s.n += 1; heapq.heappush(s.q, (s.t + c[6], s.n, c, c[7])); return
            r = 0
        s.n += 1; heapq.heappush(s.q, (s.t + d, s.n, y, r))
    def run(s, limit=10**9, until=None):
        q, v, fan, hook, pop, ev = s.q, s.v, s.fan, s.hook, heapq.heappop, s.evalc
        while q:
            if until is not None and q[0][0] >= until: return
            s.t, _, net, val = pop(q); s.ev += 1
            if s.ev > limit: raise RuntimeError("runaway simulation")
            if type(net) is list:
                if net[7] != val: continue
                net, val = net[3], int(net[0] == 9)
            if v[net] == val: continue
            v[net] = val
            for c, clocked in fan.get(net, ()): ev(c, clocked)
            if net in hook: hook[net](val)

def lcg(seed):
    while True: seed = (seed * 1103515245 + 12345) & 0x7fffffff; yield seed >> 8

def inst(sim, mod, pre, rng):
    nm = lambda b: b if b in ("0", "1", "x") else pre + str(b)
    for c in mod["cells"]:
        sim.init.append(sim.cell(c[0], {k: nm(b) for k, b in c[1].items()}, 1 + next(rng) % 5, c[2] if len(c) > 2 else 0))
    return {k: [nm(b) for b in bits] for k, bits in mod["ports"].items()}
