"""Event-driven checks: energy cross-check, glitch energy, timing campaign, margins and mutations."""
from concurrent.futures import ThreadPoolExecutor
from random import Random
import json
import os
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import energy
from tile_common import ASYNC, COMB, HERE, HOLD, JOBS, MIS, SETUP, SYNC, load, loads, need

TYPES = ["AND", "OR", "XOR", "NAND", "NOR", "XNOR", "NOT", "BUF", "MUX", "C2", "DLAT", "DFF", "DFFN", "ICG",
         "ZERO", "ONE", "PASSB", "MUXSWAP", "LAT_OPEN", "LAT_SHUT", "LAT_NEG", "INVQ_LAT", "FF_HOLD",
         "INVQ_FF", "INVQ_FFN"]
CODE = {t: i for i, t in enumerate(TYPES)}
DP, CTL, OPER, ACC, ZD, LEN, CLK = range(7)
TWO = ("AND", "OR", "XOR", "NAND", "NOR", "XNOR")


def where(nl, cell):
    t, name, ins, y = cell
    if "u_ctl" in name:
        return CTL
    if t in ("DFF", "DFFN") and y in nl["names"]["acc"]:
        return ACC
    if t in ("DFF", "DLAT"):
        return OPER if y not in nl["names"].get("en", []) else CLK
    if t == "ICG":
        return CLK
    if "u_en" in name:
        return LEN
    zd = nl["names"].get("nz_cone", ())
    return ZD if y in zd else DP


def signs(nl, cell, cls):
    """Per-pin corner for the setup adversary and the hold adversary: 1 slow, -1 fast."""
    t, name, ins, _ = cell
    inst = name.rsplit("u_ctl.", 1)[-1] if cls == CTL else ""
    if cls in (DP, OPER, LEN, ZD):
        hold = [-1] * 3
        if cls == LEN:
            hold[0] = 1
        if cls == OPER:
            hold = [-1, 1, 1]
        return [1] * 3, hold
    if cls == ACC:
        return [1, -1, -1], [-1, 1, 1]
    if inst == "u_x":
        return [1, -1, 0], [1, 1, 0]
    if inst in ("u_t0", "u_t1"):
        return [-1, 1, 0], [1, -1, 0]
    if inst in ("u_d0", "u_d1"):
        return [-1, -1, 0], [1, 1, 0]
    if inst == "u_tz":
        return [1, 0, 0], [-1, 0, 0]
    return [-1] * 3, [-1] * 3


class Bench:
    """One compiled simulator process bound to one netlist."""

    def __init__(self, exe, nl, sets):
        cone = set()
        if "nz" not in nl["ports"] and "tnz" in nl["names"]:
            by = {c[3]: c for c in nl["cells"] if c[0] in COMB}
            todo = list(nl["names"]["nz"] + nl["names"]["tnz"])
            while todo:
                b = todo.pop()
                if b in by and b not in cone:
                    cone.add(b)
                    todo += by[b][2]
        nl = dict(nl, names=dict(nl["names"], nz_cone=cone))
        nets = {"0": 0, "1": 1}
        for _, bits in nl["ports"].values():
            for b in bits:
                nets.setdefault(b, len(nets))
        for _, _, ins, y in nl["cells"]:
            for b in ins + [y]:
                nets.setdefault(b, len(nets))
        self.nl, self.nets = nl, nets
        self.cls = [where(nl, c) for c in nl["cells"]]
        sync = "clk" in nl["ports"]
        port = {p: [nets[b] for b in bits] for p, (_, bits) in nl["ports"].items()}
        w = [len(nets), len(nl["cells"]), int(sync), int("nz" in port), 0, 1]
        for c, cls in zip(nl["cells"], self.cls):
            adv = signs(nl, c, cls)
            w += [CODE[c[0]], cls, nets[c[3]], len(c[2])]
            for k, b in enumerate(c[2]):
                w += [nets[b], adv[0][k], adv[1][k]]
        for p in ("a", "b", "nz", "acc"):
            v = port.get(p, [])
            w += [len(v)] + v
        ctl = {c[1].rsplit("u_ctl.", 1)[-1]: nets[c[3]] for c in nl["cells"] if "u_ctl" in c[1]}
        w += [port[p][0] if p in port else -1 for p in ("tnz", "req_a", "req_b", "ack_a", "clk")]
        w += [ctl.get(k, -1) for k in ("u_x", "u_t0", "u_t1")]
        w += [len(sets)]
        for s in sets:
            w += [len(s)] + [x for t in s for x in t]
        self.head = " ".join(map(str, w)) + "\n"
        self.exe, self.sync = exe, sync

    def run(self, lines):
        r = subprocess.run([self.exe], input=self.head + "\n".join(lines) + "\n", text=True, stdout=subprocess.PIPE)
        need(r.returncode == 0, "simulator failed")
        return [x.split() for x in r.stdout.splitlines()]

    def charge(self, counts):
        """Transition counts to the (data, flip-flop clock pin, other enable pin) vector."""
        by = {b: int(counts[i]) for b, i in self.nets.items()}
        out = [sum(n * by[b] for b, n in loads(self.nl).items()), 0, 0]
        for t, _, ins, _ in self.nl["cells"]:
            if t in ("DFF", "DFFN"):
                out[1] += by[ins[1]]
            elif t == "DLAT":
                out[2] += by[ins[1]]
            elif t == "ICG":
                out[2] += by[ins[0]]
        return out


def shorten(nl, line, n):
    """Remove buffers from the end of a delay line so that n remain."""
    chain = sorted((c for c in nl["cells"] if "." + line + "." in c[1]), key=lambda c: int(c[1].split("[")[-1].split("]")[0]))
    need(n <= len(chain), "chain length")
    if n == len(chain):
        return nl
    drop = {c[3] for c in chain[n:]}
    src, end = chain[n][2][0], chain[-1][3]
    cells = [[t, name, [src if b == end else b for b in ins], y] for t, name, ins, y in nl["cells"] if y not in drop]
    return dict(nl, cells=cells)


def result(row):
    k = ["error", "violations", "tokens", "events", "zero_activity", "zero", "zero_ticks", "zero_max",
         "live", "live_ticks", "live_max"]
    return dict(zip(k, [row[0]] + [int(x) for x in row[1:]]))


def mixed(rng, n):
    """Zero, partial-zero, small and dense tiles, including wrap-prone full-scale ones."""
    out = []
    while len(out) < n:
        k = rng.randrange(8)
        lim = rng.choice((1, 3, 15, 127, 255))
        a = [rng.randint(0, lim) for _ in range(4)]
        b = [rng.randint(0, lim) for _ in range(4)]
        if k in (0, 1):
            m = rng.randrange(16)
            a = [x if m >> i & 1 else 0 for i, x in enumerate(a)]
            b = [0 if m >> i & 1 else x for i, x in enumerate(b)]
        elif k == 2:
            a, b = [0] * 4, rng.choice(([0] * 4, b))
        elif k == 3:
            z = rng.randrange(4)
            a[z] = 0
        elif k == 4:
            a, b = [255] * 4, [rng.choice((255, 254, 128, 1)) for _ in range(4)]
        elif k == 5:
            a, b = [rng.randint(1, 255) for _ in range(4)], [rng.randint(1, 255) for _ in range(4)]
        out.append((energy.pack(a), energy.pack(b)))
    return out


# -------------------------------------------------------------------- studies

def crosscheck(exe):
    """Settled counts from the event simulator must equal the exact accounting."""
    rng = Random(11)
    tokens = [(0, 0)] + mixed(rng, 400)
    out = {}
    for top in ASYNC + SYNC:
        nl = load(top)
        b = Bench(exe, nl, [tokens])
        rows = b.run(["C 0 200000" if b.sync else "R 0 1 1 0", "N"])
        need(rows[0][0] == "ok" and rows[0][1] == "0", top + " " + " ".join(rows[0]))
        got = b.charge(rows[2])
        full = b.charge(rows[1])
        if b.sync:
            got[1:] = full[1:]
        net = (energy.Sync if b.sync else energy.Nrz)(nl)
        want = net.count(*energy.trace(net, tokens))
        if not b.sync:
            # Two XOR outputs in the select pulse once per token between marks, and the enable returns to
            # zero. Actual counts replace settled ones on control nets, and the Muller interior adds 4.
            idx = {y for (_, name, _, y), c in zip(nl["cells"], b.cls) if c in (CTL, LEN) and "u_tz" not in name}
            act = list(rows[2])
            for y in idx:
                act[b.nets[y]] = rows[1][b.nets[y]]
            got = b.charge(act)
            got[0] += 4 * len(tokens)
            full[0] += 4 * len(tokens)
            r = result(rows[0])
            need(r["zero_activity"] == 0, "datapath moved on a zero tile")
        out[top] = {"settled": got, "expected": want, "with_glitches": full}
    return out


def ok(row):
    return row[0] == "ok" and row[1] == "0"


def glitches(exe, pool):
    """Transport-delay switching with every hazard counted, unit arcs. An upper bound on glitch energy."""
    chosen = {k: v[:300] for k, v in energy.workloads().items()
              if k in ("dense", "weights 2:4", "ReLU 75%", "2:4 and ReLU 90%", "block 1x4 at 75%, ReLU 50%")}
    names = list(chosen)

    def one(top):
        b = Bench(exe, load(top), [[(0, 0)] + chosen[k] for k in names])
        rows = b.run([x for i in range(len(names)) for x in
                      ([f"C {i} 200000"] if b.sync else [f"R {i} 1 1 0"]) + ["N"]])
        out = {}
        for i, k in enumerate(names):
            need(ok(rows[3 * i]), top + " " + " ".join(rows[3 * i]))
            v = b.charge(rows[3 * i + 1])
            out[k] = [v[0] + (0 if b.sync else 4 * (len(chosen[k]) + 1))] + v[1:]
        return out
    raw = dict(zip(ASYNC + SYNC, pool.map(one, ASYNC + SYNC)))
    tiles = [(energy.Nrz if t in ASYNC else energy.Sync)(load(t)) for t in ASYNC + SYNC]
    ratio = {}
    for k in names:
        for label, lam in (("no local tree", 0), ("equal leaf tree", 1)):
            for tree in energy.TREES:
                e = [energy.cost(n, raw[n.top][k], energy.F(tree, 100), 1, lam) for n in tiles]
                ratio[f"{k}/{label}/{tree}"] = {n: str(e[i] / e[j]) for n, i, j in energy.PAIRS}
    return {"raw": raw, "ratio": ratio}


def campaign(exe, pool):
    """Random and adversarial delays with zero-latency and random senders."""
    rng = Random(99)
    sets = [mixed(rng, 100) for _ in range(8)]
    plan = [(sc, kind, k) for sc in (500, 750, 1000, 1500, 2000, 3000) for kind in range(4) for k in range(3)]

    def one(job):
        top, part = job
        b = Bench(exe, load(top), sets)
        lines = []
        for i, (sc, kind, k) in enumerate(plan):
            if i % 2 == part:
                lines += [f"D {1000 + i} {sc} {10 * MIS} {kind} 1000", f"R {i % 8} {i} {int(k == 2)} 1"]
        return b.run(lines)
    jobs = [(t, p) for t in ASYNC for p in (0, 1)]
    out = {}
    for (top, _), rows in zip(jobs, pool.map(one, jobs)):
        o = out.setdefault(top, {"runs": 0, "tokens": 0, "zero": 0, "live": 0, "events": 0, "faults": 0, "zero_activity": 0})
        for row in rows:
            r = result(row)
            o["runs"] += 1
            o["faults"] += not ok(row)
            for k in ("tokens", "zero", "live", "events", "zero_activity"):
                o[k] += r[k]
    for top, o in out.items():
        need(o["faults"] == 0 and o["zero_activity"] == 0, f"{top} campaign {o}")
    need(sum(o["tokens"] for o in out.values()) >= 10000, "campaign size")
    return out


def witness_tokens(w):
    """Tokens from reset that drive the tile into the SAT witness transition."""
    goal = (w["acc"] - energy.dot(w["ar0"], w["br0"])) & energy.MASK
    out = []
    while goal:
        a, b = [], []
        for _ in range(4):
            y = min(255, goal)
            x = min(255, goal // y) if y else 0
            a.append(x)
            b.append(y)
            goal -= x * y
        out.append((energy.pack(a), energy.pack(b)))
    return out + [(w["ar0"], w["br0"]), (w["ar1"], w["br1"])]


def bounds(exe, pool, witness):
    """Where the timing contract starts to fail in simulation."""
    rng = Random(5)
    dense = [[(energy.pack(rng.randint(1, 255) for _ in range(4)), energy.pack(rng.randint(1, 255) for _ in range(4)))
              for _ in range(3)] for _ in range(100)]
    hold = mixed(rng, 60)
    crit = witness_tokens(witness)
    nl = load(ASYNC[1])
    out = {"unit": {}, "corner": {}}

    def length(n):
        b = Bench(exe, shorten(nl, "u_dly", n), [crit])
        return b.run(["D 1 1000 0 0 1000", "R 0 1 1 0", f"D 1 1000 {10*MIS} 2 1000", "R 0 1 1 0"])
    size = [n for n in range(44, 63)]
    for n, rows in zip(size, pool.map(length, size)):
        for k, row in zip(("unit", "corner"), rows):
            out[k][n] = "clean" if ok(row) else row[0] if row[0] != "ok" else "setup_violation"

    def drift(k):
        b = Bench(exe, nl, [crit] + dense)
        rows = b.run([f"D 1 1000 0 0 {k}"] + [f"R {i} 1 1 0" for i in range(101)])
        return ["clean" if ok(rows[0]) else "fails", sum(not ok(r) for r in rows[1:]), sum(r[0] != "ok" for r in rows[1:])]
    ratios = [1000, 1100, 1200, 1276, 1277, 1300, 1500, 2000, 3000, 10000, 100000]
    out["drift"] = dict(zip(ratios, pool.map(drift, ratios)))

    def slow(job):
        extra, part = job
        b = Bench(exe, nl, [crit + dense[0]])
        arcs = [(i, k) for i, c in enumerate(nl["cells"]) if b.cls[i] == DP for k in range(len(c[2]))]
        arcs = Random(17).sample(arcs, 400)[part::2]
        rows = b.run([x for i, k in arcs for x in ("D 1 1000 0 0 1000", f"A {i} {k} {extra}", "R 0 1 1 0")])
        return [sum(not ok(r) for r in rows), len(rows)]
    jobs = [(e, p) for e in (12000, 99000) for p in (0, 1)]
    got = list(pool.map(slow, jobs))
    out["one_slow_arc"] = {e: [sum(g[i] for g, j in zip(got, jobs) if j[0] == e) for i in (0, 1)] for e in (12000, 99000)}

    def trimmed(job):
        top, line, less, kind = job
        net = load(top)
        n = sum(1 for c in net["cells"] if "." + line + "." in c[1])
        b = Bench(exe, shorten(net, line, n - less), [hold])
        rows = b.run([x for s in range(6) for x in (f"D {s} 1000 {10*MIS} {kind} 1000", f"R 0 {s} 0 1")])
        return "clean" if all(ok(r) for r in rows) else next(r[0] if r[0] != "ok" else "timing_violation" for r in rows if not ok(r))
    jobs = [(ASYNC[0], "u_nz", 1, 2), (ASYNC[1], "u_nz", 1, 2), (ASYNC[0], "u_hold", 1, 3), (ASYNC[1], "u_hold", 1, 3),
            (ASYNC[1], "u_zhold", 1, 3), (ASYNC[1], "u_zhold", 2, 3)]
    out["shorter_guards"] = {f"{t} {l} -{n}": v for (t, l, n, _), v in zip(jobs, pool.map(trimmed, jobs))}
    return out


def latency(exe):
    """Unit-arc request-to-acknowledge times beside the clocked critical period."""
    rng = Random(3)
    toks = mixed(rng, 200)
    out = {}
    for top in ASYNC:
        r = result(Bench(exe, load(top), [toks]).run(["R 0 1 1 0"])[0])
        out[top] = {"zero": r["zero_max"] / 1000, "live": r["live_max"] / 1000}
    return out


def variants(cell):
    t = cell[0]
    if t in TWO:
        return [x for x in TWO if x != t] + ["ZERO", "ONE"]
    return {"NOT": ["BUF", "ZERO", "ONE"], "BUF": ["NOT", "ZERO", "ONE"],
            "MUX": ["MUXSWAP", "BUF", "PASSB", "ZERO", "ONE"],
            "C2": ["AND", "OR", "XOR", "XNOR", "BUF", "PASSB", "ZERO", "ONE"],
            "DLAT": ["LAT_OPEN", "LAT_SHUT", "LAT_NEG", "INVQ_LAT", "ZERO", "ONE"],
            "DFFN": ["DFF", "FF_HOLD", "INVQ_FFN", "ZERO", "ONE"]}[t]


def mutations(exe, pool):
    """Every single-cell substitution in both mapped clockless tiles."""
    rng = Random(77)
    quick, more = mixed(rng, 30), mixed(rng, 700)
    out = {}
    for top in ASYNC:
        nl = load(top)
        every = [(i, v) for i, c in enumerate(nl["cells"]) for v in variants(c)]

        def one(part, tokens=quick, todo=every):
            b = Bench(exe, nl, [tokens])
            mine = todo[part::JOBS]
            rows = b.run(["D 7 1000 0 0 1000"] + [f"M {i} {CODE[v]} 0" for i, v in mine])
            return [(m, r[0]) for m, r in zip(mine, rows)]
        first = [x for r in pool.map(one, range(JOBS)) for x in r]
        need(len(first) == len(every), "mutation count")
        left = sorted(m for m, r in first if r == "ok")
        second = [x for r in pool.map(lambda p: one(p, more, left), range(JOBS)) for x in r] if left else []
        verdict = {}
        for m, r in first + second:
            if r != "ok":
                verdict[r] = verdict.get(r, 0) + 1
        alive = sorted(m for m, r in second if r == "ok")
        out[top] = {"injected": len(every), "killed": sum(verdict.values()), "by": verdict,
                    "second_stage": len(left), "alive": [[i, v, nl["cells"][i][:2]] for i, v in alive]}
    return out


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="asynctile_sim_") as d, ThreadPoolExecutor(JOBS) as pool:
        exe = os.path.join(d, "sim")
        subprocess.run(["g++", "-O2", "-std=c++17", "-o", exe, os.path.join(HERE, "events.cpp")], check=True)
        with open(os.path.join(HERE, "FORMAL.json")) as f:
            w = json.load(f)["critical"][ASYNC[1]]["witness"]
        parts = {"crosscheck": lambda: crosscheck(exe), "glitch_energy": lambda: glitches(exe, pool),
                 "campaign": lambda: campaign(exe, pool), "bounds": lambda: bounds(exe, pool, w),
                 "latency": lambda: latency(exe), "mutations": lambda: mutations(exe, pool)}
        want = sys.argv[1:] or list(parts)
        print(json.dumps({k: parts[k]() for k in want}, sort_keys=True, indent=1))
