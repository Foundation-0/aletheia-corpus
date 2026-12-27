#!/usr/bin/env python3
"""Synthesize AsyncCore-ZeroSkip with Yosys and prove it with Yosys SAT.

Every proof runs on the mapped gate netlist.  Clockless checkers use one free state bit per
gate, per input rail and per receiving pin, so a query covers every reachable intermediate
state under arbitrary gate and wire delays.  THEOREMS.md states the argument.

Usage: python3 -I -B yosys_verify_zeroskip.py        (stdout is deterministic)
Yosys lookup: $ZEROSKIP_YOSYS, PATH, a sibling YoWASP environment.  Exit 0 iff all pass.
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from random import Random

HERE = os.path.dirname(os.path.abspath(__file__))
NETDIR = os.path.join(HERE, "netlists")
RTL = ["di_zeroskip_mac8.sv", "sync_mac8_baseline.sv", "sync_mac8_clockgated.sv"]
DI = ["di_zeroskip_mac8", "di_zs_encode"]
SYNC = ["sync_mac8_baseline", "sync_mac8_clockgated", "sync_mac8_clockgated_flag"]
LIB = "AND,OR,XOR,NAND,NOR,XNOR,MUX"
CHAIN = 8                      # receiving pins per daisy chain before a join
JOBS = int(os.environ.get("ZEROSKIP_JOBS", max(2, min(12, (os.cpu_count() or 2) - 4 - int(os.getloadavg()[0])))))
FAILURES = []


def find_yosys():
    near = os.path.join(HERE, "../../civ_strike2_asynccore_di/work/venv/bin/yowasp-yosys")
    for c in (os.environ.get("ZEROSKIP_YOSYS"), shutil.which("yosys"),
              shutil.which("yowasp-yosys"), os.path.abspath(near)):
        if c and os.access(c, os.X_OK):
            return c
    sys.exit("yosys not found: set ZEROSKIP_YOSYS (pip package yowasp-yosys 0.72 works)")


YOSYS = find_yosys()


def yosys(script, files):
    """Run one Yosys process in a private directory; return (log, JSON outputs)."""
    with tempfile.TemporaryDirectory(prefix="zeroskip_") as d:
        for name, text in files.items():
            with open(os.path.join(d, name), "w") as f:
                f.write(text)
        with open(os.path.join(d, "run.ys"), "w") as f:
            f.write(script)
        r = subprocess.run(["nice", "-n", "10", YOSYS, "-Q", "-T", "-s", "run.ys"], cwd=d, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if r.returncode != 0:
            raise RuntimeError("yosys failed:\n" + r.stdout[-3000:])
        out = {}
        for name in sorted(os.listdir(d)):
            if name.endswith(".json"):
                with open(os.path.join(d, name)) as f:
                    out[name] = json.load(f)
        return r.stdout, out


def check(label, ok, detail=""):
    print("  [%s] %s%s" % ("PASS" if ok else "FAIL", label, (": " + detail) if detail else ""))
    if not ok:
        FAILURES.append(label)
    return ok


def read_rtl():
    src = {}
    for name in RTL:
        with open(os.path.join(HERE, name)) as f:
            src[name] = f.read()
    return src


# ---------------------------------------------------------------- synthesis

GATE = {"AND": lambda a, b: a & b, "OR": lambda a, b: a | b, "XOR": lambda a, b: a ^ b,
        "NAND": lambda a, b: 1 - (a & b), "NOR": lambda a, b: 1 - (a | b),
        "XNOR": lambda a, b: 1 - (a ^ b), "NOT": lambda a: 1 - a, "BUF": lambda a: a,
        "MUX": lambda a, b, s: b if s else a}
VEXPR = {"AND": "%s & %s", "OR": "%s | %s", "XOR": "%s ^ %s", "NAND": "~(%s & %s)",
         "NOR": "~(%s | %s)", "XNOR": "~(%s ^ %s)", "NOT": "~%s", "BUF": "%s"}


def synth(top, src):
    """One gate flow for every design, clockless and synchronous alike.

    Netlist format: cells are [type, input bits, output bit]; bits are integers or "0"/"1".
    Flip-flops are ["DFF", [D, CK], Q] and clock gates ["ICG", [CK, EN], GCK].
    """
    ys = "read_verilog -sv -DSYNTHESIS %s\nhierarchy -top %s\nproc\nflatten -noscopeinfo\nopt\n" \
         "techmap\nopt\nabc -g %s\nopt_clean\nsetattr -mod -unset keep_hierarchy A:di_boundary\n" \
         "flatten -noscopeinfo\nopt_clean\nwrite_json n.json\n" % (" ".join(RTL), top, LIB)
    _, out = yosys(ys, src)
    mods = out["n.json"]["modules"]
    m = mods[top]
    nl = {"top": top, "protected": False, "cells": [], "taps": {}, "groups": [], "excl": [],
          "ports": {p: [v["direction"], v["bits"]] for p, v in sorted(m["ports"].items())}}
    anchors = []
    for _, c in sorted(m["cells"].items(), key=lambda kv: natural(kv[0])):
        con, ty = c["connections"], c["type"].split("\\")[-1].split("=")[0]
        kind = next((k for k in ("di_code", "di_excl", "di_anchor") if k in c["type"]), None)
        if kind == "di_code":
            nl["groups"].append([con["r"], [b for b in con["when"] if b != "0"]])
        elif kind == "di_excl":
            nl["excl"].append(con["r"])
        elif kind == "di_anchor":
            anchors.append([con["d"][0], [b for b in con["when"] if b != "0"], con["q"][0]])
        elif c["type"] == "c2":
            nl["cells"].append(["c2", [con["a"][0], con["b"][0]], con["q"][0]])
        elif c["type"] == "icg":
            nl["cells"].append(["ICG", [con["ck"][0], con["en"][0]], con["gck"][0]])
        elif c["type"] in ("$_DFF_PN0_",):
            nl["cells"].append(["DFF", [con["D"][0], con["C"][0]], con["Q"][0]])
            if con["R"] != m["ports"]["rst_n"]["bits"]:
                raise ValueError("unexpected reset")
        else:
            ty = c["type"].strip("$_")
            nl["cells"].append([ty, [con[p][0] for p in ("A", "B", "S") if p in con], con["Y"][0]])
            if ty not in GATE:
                raise ValueError("unexpected cell " + c["type"])
    if "c2" in mods and any(c[0] == "c2" for c in nl["cells"]):
        nl["c2_cells"] = [[c["type"].strip("$_"),
                           [c["connections"][p][0] for p in ("A", "B", "S") if p in c["connections"]],
                           c["connections"]["Y"][0]] for _, c in sorted(mods["c2"]["cells"].items())]
        nl["c2_ports"] = {p: v["bits"][0] for p, v in mods["c2"]["ports"].items()}
    if top in SYNC or top.startswith("sync"):
        nl["regs"] = {n: m["netnames"][k]["bits"] for k in m["netnames"]
                      for n in ("ar", "br", "acc", "en") if k in (n, "u." + n)}
    nl["groups"] = dedupe(nl["groups"])
    return nl, anchors


def natural(s):
    return [int(x) if x.isdigit() else x for x in re.split(r"(\d+)", s)]


def dedupe(groups):
    seen, out = set(), []
    for r, when in groups:
        r = [b for b in r if b != "0"]
        key = (tuple(sorted(map(str, r))), tuple(sorted(map(str, when))))
        if r and key not in seen:
            seen.add(key)
            out.append([r, sorted(when, key=str)])
    return out


def rename(nl, alias):
    """Replace every aliased net by its final target."""
    def f(b):
        while b in alias:
            b = alias[b]
        return b
    nl["cells"] = [[t, [f(b) for b in ins], y] for t, ins, y in nl["cells"]]
    nl["groups"] = dedupe([[[f(b) for b in r], [f(b) for b in w]] for r, w in nl["groups"]])
    nl["excl"] = [[f(b) for b in r] for r in nl["excl"]]
    for p, (d, bits) in nl["ports"].items():
        if d == "output":
            nl["ports"][p] = [d, [f(b) for b in bits]]
    return nl


def local_view(nl, anchors):
    """The unprotected circuit: every anchor is a plain wire."""
    nl = json.loads(json.dumps(nl))
    return rename(nl, {q: d for d, _, q in anchors})


# ---------------------------------------------------------------- settled evaluation

def legal_inputs(top, ops):
    """Settled legal input rails for (a, b, acc, tag) operations, packed one bit per op."""
    rails = defaultdict(int)

    def digit(port, i, v, k):
        rails[port, 4 * i + v] |= 1 << k
    for k, (a, b, acc, tag) in enumerate(ops):
        if top == "di_zs_encode":
            for i in range(4):
                digit("a", i, a >> 2 * i & 3, k)
                digit("b", i, b >> 2 * i & 3, k)
            continue
        rails["op", tag] |= 1 << k
        if tag == 0:
            continue
        for i in range(2 if tag == 1 else 4):
            digit("a", i, a >> 2 * i & 3, k)
            digit("b", i, b >> 2 * i & 3, k)
        for i in range(8):
            if i < 4 or tag == 2 or (acc & ((1 << 2 * i) - 1)) + a * b >> 2 * i:
                digit("acc", i, acc >> 2 * i & 3, k)
    return rails


def tag_of(a, b):
    return 0 if a == 0 or b == 0 else 1 if a < 16 and b < 16 else 2


def sample_ops(n, seed):
    r = Random(seed)
    ops = []
    for k in range(n):
        a, b = (r.randrange(16), r.randrange(16)) if k % 3 == 0 else (r.randrange(256), r.randrange(256))
        tag = tag_of(a, b)
        if tag == 1 and k % 2:
            tag = 2                                     # a sender may decline to narrow
        # half the accumulators make a carry walk up to a chosen digit and stop there
        stop = r.randrange(4, 8)
        walk = 255 | (1 << 2 * stop) - 256 | r.randrange(4) << 2 * stop
        ops.append((a, b, r.choice((r.randrange(65536), walk ^ r.randrange(16))), tag))
    return ops


def topo(nl):
    drv = {y: ins for _, ins, y in nl["cells"]}
    return [b for b in TopologicalSorter({y: [i for i in ins if i in drv] for y, ins in drv.items()})
            .static_order()]


def settle(nl, ops):
    """Packed deviation-from-spacer of every net in the settled DATA state."""
    full = (1 << len(ops)) - 1
    val = {"0": 0, "1": full}
    null = {"0": 0, "1": 1}
    rails = legal_inputs(nl["top"], ops)
    for p, (d, bits) in nl["ports"].items():
        if d == "input":
            for i, b in enumerate(bits):
                val[b], null[b] = rails.get((p, i), 0), 0
    cell = {y: (t, ins) for t, ins, y in nl["cells"]}
    for y in topo(nl):
        t, ins = cell[y]
        v = [val[b] for b in ins]
        if t == "c2":
            val[y], null[y] = v[0] & v[1], 0
        else:
            f = {"AND": lambda a, b: a & b, "OR": lambda a, b: a | b, "NAND": lambda a, b: full ^ (a & b),
                 "NOR": lambda a, b: full ^ (a | b), "NOT": lambda a: full ^ a, "BUF": lambda a: a,
                 "XOR": lambda a, b: a ^ b, "XNOR": lambda a, b: full ^ a ^ b,
                 "MUX": lambda a, b, s: (a & ~s) | (b & s)}[t]
            val[y], null[y] = f(*v), GATE[t](*[null[b] for b in ins])
    return {b: v ^ (full if null[b] else 0) for b, v in val.items() if b not in ("0", "1")}, null


# ---------------------------------------------------------------- receiver protection

def protect(nl, anchors, chain=CHAIN, drop=(), prune=True):
    """Tap every C pin that can receive an edge its cell never answers, and join the returns.

    A tapped pin is a buffer whose output is both the local C input and the driver of the next
    wire.  Taps of one rail form daisy chains, so the end of a chain certifies every pin on
    it.  Chain ends of the exclusive rails of a code group meet in OR gates.  Group receipts
    meet in a C tree at the anchor declared for the same activity condition.
    `drop` names tap indices to bypass, used only to build broken controls.
    """
    nl = json.loads(json.dumps(nl))
    flat = local_view(nl, anchors)
    alias = {q: d for d, _, q in anchors}
    canon = lambda b: canon(alias[b]) if b in alias else b
    every = [(a, b, 0, tag_of(a, b)) for a in range(256) for b in range(256)]
    act, null = settle(flat, every if nl["top"] == "di_zs_encode" else sample_ops(6000, 99))
    cells = nl["cells"]
    if any(null[b] for t, ins, _ in flat["cells"] if t == "c2" for b in ins if b != "0"):
        raise ValueError("C-element input high at spacer")
    fresh = max(b for _, ins, y in cells for b in [*ins, y] if isinstance(b, int))
    fresh = max([fresh] + [b for _, bits in nl["ports"].values() for b in bits if isinstance(b, int)])

    def emit(ty, *ins):
        nonlocal fresh
        fresh += 1
        cells.append([ty, list(ins), fresh])
        return fresh

    def tree(terms, ty):
        while len(terms) > 1:
            terms = [emit(ty, a, b) for a, b in zip(terms[::2], terms[1::2])] + \
                    (terms[-1:] if len(terms) % 2 else [])
        return terms[0]

    pins = defaultdict(list)
    for i, (t, ins, y) in enumerate(list(cells)):
        if t == "c2":
            for j, b in enumerate(ins):
                if b != "0" and (not prune or act[canon(b)] & ~act[canon(y)]):
                    pins[b].append((i, j))
    ends, count = {}, 0
    for b, readers in sorted(pins.items()):
        lines = []
        for lo in range(0, len(readers), chain):
            wire = b
            for i, j in readers[lo:lo + chain]:
                src = wire
                wire = emit("BUF", src)
                cells[i][1][j] = wire
                nl["taps"][str(wire)] = [cells[i][2], j]
                if count in drop:                       # broken control: echo taken at the sender
                    wire = src
                count += 1
            lines.append(wire)
        ends[b] = tree(lines, "c2")
    receipts = defaultdict(list)
    claimed = set()

    def join(terms, when):
        """C tree whose every node is recorded: it is high exactly when `when` is."""
        while len(terms) > 1:
            terms = [emit("c2", a, b) for a, b in zip(terms[::2], terms[1::2])] + \
                    (terms[-1:] if len(terms) % 2 else [])
            nl["groups"] += [[[x], list(when)] for x in terms]
        return terms[0]
    for r, when in sorted(nl["groups"], key=lambda g: (len(g[0]) > 1, str(g))):
        hit = [b for b in r if b in ends and b not in claimed]
        if hit:
            claimed.update(hit)
            got = tree([ends[b] if b in hit else b for b in r], "OR")
            nl["groups"].append([[got], list(when)])
            receipts[tuple(when)].append((hit[0], got))
    if set(ends) - claimed:
        raise ValueError("tapped nets without a code group: %s" % sorted(set(ends) - claimed))
    new_alias = {}
    for d, when, q in anchors:
        got = receipts.pop(tuple(sorted(when, key=str)), [])
        terms = [x for _, x in got]
        if not (len(got) and d in ends and [d] in [g[0] for g in nl["groups"]]):
            terms = [d] + terms                         # the chain end already implies d otherwise
        new_alias[q] = join(terms, when) if terms else d
        nl["groups"].append([[q], list(when)])
    if receipts:
        raise ValueError("no anchor for %s" % list(receipts))
    nl["protected"] = True
    return rename(nl, new_alias)


def depth_of(nl):
    cell = {y: ins for _, ins, y in nl["cells"]}
    dep = {}
    for y in topo(nl):
        dep[y] = 1 + max((dep.get(b, 0) for b in cell[y]), default=0)
    return max(dep.values())


def write_rx(nl):
    """Structural RTL of a protected netlist, one instance per cell, tapped C-elements as di_rx."""
    net = lambda b: "n%d" % b if isinstance(b, int) else "1'b" + b
    by_cell = defaultdict(dict)
    src = {y: ins[0] for t, ins, y in nl["cells"] if t == "BUF"}
    for tap, (q, j) in nl["taps"].items():
        by_cell[q][j] = int(tap)
    decl, body, wires = [], [], sorted({y for _, _, y in nl["cells"]} |
        {b for _, bits in nl["ports"].values() for b in bits if isinstance(b, int)})
    for p, (d, bits) in nl["ports"].items():
        decl.append("%s wire [%d:0] %s" % (d, len(bits) - 1, p))
        vec = "{%s}" % ", ".join(map(net, reversed(bits)))
        body.append("  assign %s = %s;" % ((vec, p) if d == "input" else (p, vec)))
    for i, (t, ins, y) in enumerate(nl["cells"]):
        if str(y) in nl["taps"]:
            continue
        tap = by_cell.get(y, {})
        if tap:
            a, b = (src[tap[j]] if j in tap else ins[j] for j in (0, 1))
            body.append("  di_rx #(.TAP_A(%d), .TAP_B(%d)) g%d (.a(%s), .b(%s), .q(%s), .ra(%s), .rb(%s));"
                        % (0 in tap, 1 in tap, i, net(a), net(b), net(y),
                           net(tap[0]) if 0 in tap else "", net(tap[1]) if 1 in tap else ""))
        else:
            pins = ["a", "b"][:len(ins)]
            q = "q" if t == "c2" else "y"
            body.append("  %s g%d (%s, .%s(%s));" % ("c2" if t == "c2" else "zs_" + t.lower(), i,
                        ", ".join(".%s(%s)" % (n, net(b)) for n, b in zip(pins, ins)), q, net(y)))
    return "module %s_rx (\n  %s);\n%s\n%s\nendmodule\n" % (
        nl["top"], ",\n  ".join(decl), "\n".join("  wire %s;" % net(b) for b in wires), "\n".join(body))


def readback(nl, src):
    """Read the generated RTL through Yosys and compare every instance and connection."""
    top = nl["top"]
    text = write_rx(nl)
    _, out = yosys("read_verilog -sv -DZEROSKIP_RX %s rx.sv\nhierarchy -check -top %s\nproc\n"
                   "check -assert %s %s_rx\nwrite_json n.json\n" % (RTL[0], top, top, top), {RTL[0]: src[RTL[0]], "rx.sv": text})
    mods = out["n.json"]["modules"]
    m = mods[top + "_rx"]
    name = {}
    for n, v in m["netnames"].items():
        if re.fullmatch(r"n\d+", n):
            name[v["bits"][0]] = int(n[1:])
    back = lambda b: name[b] if isinstance(b, int) else b
    want, got = {}, {}
    src_of = {y: ins[0] for t, ins, y in nl["cells"]}
    for i, (t, ins, y) in enumerate(nl["cells"]):
        if str(y) in nl["taps"]:
            continue
        taps = [b if str(b) in nl["taps"] and nl["taps"][str(b)][0] == y else None for b in ins]
        want["g%d" % i] = [t, [src_of[b] if x else b for b, x in zip(ins, taps)], y, taps if any(taps) else []]
    for k, c in m["cells"].items():
        con = {p: back(v[0]) if v else None for p, v in c["connections"].items()}
        if "di_rx" in c["type"]:
            prim = mods[c["type"]]
            for j, p in enumerate("ab"):
                pin = prim["cells"]["decision"]["connections"][p]
                if pin != prim["ports"][p]["bits"] or (con["r" + p] is not None and prim["ports"]["r" + p]["bits"] != pin):
                    raise ValueError("receiver does not echo its own pin")
            got[k] = ["c2", [con["a"], con["b"]], con["q"], [con["ra"], con["rb"]]]
        else:
            ty = c["type"].split("\\")[-1]
            got[k] = ["c2" if ty == "c2" else ty[3:].upper(),
                      [con[p] for p in ("a", "b") if p in con], con.get("q", con.get("y")), []]
    ports = all(m["ports"][p]["direction"] == d and [back(b) for b in m["ports"][p]["bits"]] == bits
                for p, (d, bits) in nl["ports"].items())
    return text, got == want and ports, len(nl["taps"])


def save(name, nl):
    path = os.path.join(NETDIR, name + ".json")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        json.dump(nl, f, separators=(",", ":"), sort_keys=True)
        f.write("\n")


# ---------------------------------------------------------------- proof model

class Core:
    """Flat view of a clockless netlist: input rails X[0..nx-1] and gates s[0..n-1]."""

    def __init__(self, nl):
        self.nl, self.src, self.nx, self.base = nl, {}, 0, {}
        for p, (d, bits) in nl["ports"].items():
            if d == "input":
                self.base[p] = self.nx
                for b in bits:
                    self.src[b] = ("x", self.nx)
                    self.nx += 1
        self.gates = []
        for t, ins, y in nl["cells"]:
            if y in self.src or any(isinstance(b, str) and b not in ("0", "1") for b in ins):
                raise ValueError("multiple driver or unknown value")
            self.src[y] = ("s", len(self.gates))
            self.gates.append([t, ins])
        self.order = [self.src[y][1] for y in topo(nl)]
        null = {"0": 0, "1": 1}
        null.update({b: 0 for b, (k, _) in self.src.items() if k == "x"})
        for i in self.order:
            t, ins = self.gates[i]
            null[nl["cells"][i][2]] = 0 if t == "c2" else GATE[t](*[null[b] for b in ins])
        self.null = null
        self.done = nl["ports"]["done"][1][0]

    def ref(self, bit, x="x", s="s"):
        if isinstance(bit, str):
            return "1'b" + bit
        kind, i = self.src[bit]
        return "%s[%d]" % (x if kind == "x" else s, i)

    def next(self, x, s, hold=None):
        """Next value of every gate in deviation-from-spacer coordinates.

        A C-element is AND while DATA arrives, or a majority with `hold` as its state.  A gate
        that is not monotone in these coordinates could glitch and is reported.
        """
        out, problems = [], []
        for i, (t, pins) in enumerate(self.gates):
            r = ["1'b0" if isinstance(p, str) else self.ref(p, x, s) for p in pins]
            nv = [self.null[p] for p in pins]
            if t == "c2":
                if any(nv):
                    problems.append("C-element input high at spacer")
                e = "%s & %s" % tuple(r)
                if hold:
                    e = "(%s) | (%s[%d] & (%s | %s))" % (e, hold, i, r[0], r[1])
                out.append(e)
                continue
            k, y0 = len(pins), self.null[self.nl["cells"][i][2]]
            tab = [GATE[t](*[(v >> j & 1) ^ nv[j] for j in range(k)]) ^ y0 for v in range(1 << k)]
            if any(tab[v] > tab[v | 1 << j] for v in range(1 << k) for j in range(k)):
                problems.append("non-monotone gate " + t)
            terms = [" & ".join(r[j] for j in range(k) if v >> j & 1) for v in range(1 << k)
                     if tab[v] and not any(tab[v & ~(1 << j)] for j in range(k) if v >> j & 1)]
            out.append(" | ".join("(%s)" % q if q else "1'b1" for q in terms) or "1'b0")
        return out, problems


SLICE = 48
ACK = 24


def none(bits, prefix):
    return "~|{1'b0, %s}" % ", ".join("%s%d" % (prefix, k) for k in bits)


def compact(text, core):
    """Renumber the vectors of one checker to the bits it mentions.  Purely an input-size cut."""
    for names, size in (("X|m2|m|xp|x", core.nx), ("fire|sp|s|f", len(core.gates))):
        pat = re.compile(r"\b(%s)\[(\d+)\]" % names)
        new = {k: i for i, k in enumerate(sorted({int(b) for _, b in pat.findall(text)}))}
        text = pat.sub(lambda e: "%s[%d]" % (e[1], new[int(e[2])]), text)
        text = text.replace("[%d:0]" % (size - 1), "[%d:0]" % max(0, len(new) - 1))
    return text


def step_checkers(core):
    """Induction over arbitrary interleavings.  X and the settled f are free, apart from
    f = F(X, f) at the gates in view, so the proved step is stronger than the reachable one."""
    n, nx = len(core.gates), core.nx
    F, problems = core.next("x", "s")
    Fp, _ = core.next("xp", "sp")
    N, _ = core.next("x", "s", "s")
    Np, _ = core.next("xp", "sp", "sp")
    Ff, _ = core.next("X", "f")
    if core.null[core.done]:
        problems.append("done high at spacer")

    def high(k, x, s):
        return " | ".join("(%s)" % core.ref(p, x, s) for p in core.gates[k][1])

    def reset_bad(k, F_k, x, s):
        e = "(%s[%d] & ~f[%d])" % (s, k, k)
        if core.gates[k][0] == "c2":
            return e + " | (f[%d] & ~%s[%d] & (%s))" % (k, s, k, high(k, x, s))
        return e + " | (~%s[%d] & (%s))" % (s, k, F_k)

    text, goals = {}, []
    for phase in ("set", "reset"):
        for q, lo in enumerate(range(0, n, SLICE)):
            own = list(range(lo, min(n, lo + SLICE)))
            hyp = set(own)
            for _ in range(1 if phase == "set" else 2):
                hyp |= {core.src[p][1] for k in hyp for p in core.gates[k][1]
                        if not isinstance(p, str) and core.src[p][0] == "s"}
            hyp = sorted(hyp)
            nm = "%s_step_%d" % (phase, q)
            L = ["module %s(input [%d:0] X, m, m2, input [%d:0] s, f, fire, output step, base, vac, vacb);"
                 % (nm, nx - 1, n - 1), "wire [%d:0] x = X & m;" % (nx - 1),
                 "wire [%d:0] xp = X & %s;" % (nx - 1, "(m | m2)" if phase == "set" else "m & m2"),
                 "wire [%d:0] sp;" % (n - 1)]
            for k in hyp:
                L.append("wire N%d = %s; assign sp[%d] = fire[%d] ? N%d : s[%d];" % (k, N[k], k, k, k, k))
                L.append("wire h%d = s[%d] & ~(%s);" % (k, k, F[k]) if phase == "set" else
                         "wire h%d = %s | (f[%d] ^ (%s));" % (k, reset_bad(k, F[k], "x", "s"), k, Ff[k]))
            for k in own:
                withdrawn = "((s[%d] ^ N%d) & ~fire[%d] & ~(sp[%d] ^ (%s)))" % (k, k, k, k, Np[k])
                if phase == "set":
                    wrong, nxt, b0 = "(s[%d] & ~N%d)" % (k, k), "(sp[%d] & ~(%s))" % (k, Fp[k]), "1'b0"
                else:
                    wrong, nxt = "(N%d & ~s[%d])" % (k, k), reset_bad(k, Fp[k], "xp", "sp")
                    b0 = "(f[%d] ~^ (%s)) & (%s)" % (k, Ff[k], reset_bad(k, Ff[k], "X", "f"))
                L.append("wire g%d = %s | %s | %s; wire b%d = %s; wire c%d = ~(f[%d] ~^ (%s));"
                         % (k, withdrawn, wrong, nxt, k, b0, k, k, Ff[k]))
            # witness: the hypothesis holds together with a gate that really moves
            L += ["wire hyp = %s;" % none(hyp, "h"), "assign step = ~hyp | (%s);" % none(own, "g"),
                  "assign vac = ~(hyp & (%s));" % " | ".join("(s[%d] ^ sp[%d])" % (k, k) for k in own), "assign base = %s;" % none(own, "b"),
                  "assign vacb = ~(%s & (%s));" % (none(own, "c"), " | ".join("f[%d]" % k for k in own)), "endmodule"]
            text[nm] = compact("\n".join(L), core)
            goals.append(("%s.step" % phase, nm, "step", "vac", ""))
            if phase == "reset":
                goals.append(("reset.base", nm, "base", "vacb", ""))
    text["set_bound"] = "\n".join(
        ["module set_bound(input [%d:0] X, m, input [%d:0] s, output ok, vac);" % (nx - 1, n - 1),
         "wire [%d:0] x = X & m; wire [%d:0] f;" % (nx - 1, n - 1)] +
        ["assign f[%d] = %s;" % (k, e) for k, e in enumerate(Ff)] +
        ["wire h%d = s[%d] & ~(%s);" % (k, k, F[k]) for k in range(n)] +
        ["wire inv = %s;" % none(range(n), "h"), "assign ok = ~inv | ~|(s & ~f);",
         "assign vac = ~(inv & |s);", "endmodule"])
    goals.append(("set.bound", "set_bound", "ok", "vac", ""))
    return text, goals, problems


def acknowledgement(core):
    """Local lemmas that compose to indication.

    codeword: each named group is one-hot exactly when its activity condition holds.
    acknowledge: every active net is essential to each reader it is routed to, and that reader
    cannot reset before the net does.  Settled values are free variables tied only by the gate
    equations and the group lemmas in scope.
    """
    nl = core.nl
    F, _ = core.next("X", "f")
    n, problems = len(core.gates), []
    sig = lambda b: core.src.get(b) if not isinstance(b, str) else None
    name = lambda q: "%s[%d]" % ("X" if q[0] == "x" else "f", q[1])
    pins = lambda k: [q for q in (sig(b) for b in core.gates[k][1]) if q]
    groups, owner = [], {}
    for r, when in nl["groups"]:
        if r == when or any(isinstance(b, int) and core.null[b] for b in r):
            continue                                     # tautology, or an inverted internal node
        groups.append((tuple(sig(b) for b in r), None if "1" in when else tuple(sig(b) for b in when)))
    for gi, (g, _) in sorted(enumerate(groups), key=lambda e: -len(e[1][0])):
        for q in g:
            owner.setdefault(q, gi)
    readers = defaultdict(set)
    for k in range(n):
        for q in pins(k):
            readers[q].add(k)

    def close(used):
        while True:
            more = {owner[w] for gi in used if groups[gi][1] for w in groups[gi][1] if w in owner} - used
            if not more:
                return used
            used |= more

    def scope(roots, expand):
        """Gates to unfold and groups to assume, walking back from roots to group boundaries."""
        force = set(expand)
        while True:
            gates, touched, todo = set(), set(), list(roots)
            while todo:
                q = todo.pop()
                if q in owner:
                    touched.add(q)
                    if q not in force:
                        continue
                if q[0] == "s" and q[1] not in gates:
                    gates.add(q[1])
                    todo += pins(q[1])
            used = {owner[q] for q in touched if q not in force}
            more = {q for q in touched - force if q[0] == "s" and not set(groups[owner[q]][0]) <= touched
                    and not all(core.gates[p[1]][0] == "c2" for p in groups[owner[q]][0])}
            if not more:
                break
            force |= more
        return gates, used, touched

    def valid(gi):
        g, when = groups[gi]
        v = [name(q) for q in g]
        one = "(%s)" % " | ".join("(%s)" % " & ".join(w if a == b else "~" + w for b, w in enumerate(v))
                                  for a in range(len(v)))
        if when is None:
            return one
        return "((%s) ? %s : ~(%s))" % (" | ".join(name(w) for w in when), one, " | ".join(v))

    excl = [tuple(sig(b) for b in r) for r in nl["excl"]]
    texts, goals, uses = {}, [], {}

    def module(nm, gates, used, goal, live):
        seen = {("s", k) for k in gates} | {q for k in gates for q in pins(k)} | \
            {q for gi in used for q in groups[gi][0]}
        hyp = ["(f[%d] ~^ (%s))" % (k, F[k]) for k in sorted(gates)] + [valid(g) for g in sorted(used)] + \
              ["~(%s & %s)" % (name(a), name(b)) for a, b in excl if a in seen and b in seen]
        texts[nm] = compact("module %s(input [%d:0] X, input [%d:0] f, output ok, vac);\nwire hyp = &{%s};\n"
                     "assign vac = ~(hyp & (%s));\nassign ok = ~hyp | (%s);\nendmodule\n"
                     % (nm, core.nx - 1, n - 1, ",\n ".join(hyp) or "1'b1", live, goal), core)
    for gi, (g, when) in enumerate(groups):
        if all(q[0] == "x" for q in g):
            continue                                     # the sender's contract
        gates, used, _ = scope(g, set(g))
        used = close(set(used) | ({owner[w] for w in when if w in owner} if when else set()))
        used.discard(gi)
        uses[gi] = used
        nm = "code_%d" % gi
        module(nm, gates, used, valid(gi), " | ".join(name(q) for q in g))
        goals.append(("indication.codeword", nm, "ok", "vac", ""))
    # a cyclic lemma order would make the local proofs circular; gate depth must break every tie
    rank = {}
    for i in core.order:
        rank["s", i] = 1 + max((rank.get(q, 0) for q in pins(i)), default=0)
    top = lambda gi: max(rank.get(q, 0) for q in groups[gi][0])
    try:
        TopologicalSorter({gi: [u for u in us if u in uses] for gi, us in uses.items()}).prepare()
    except ValueError as e:
        problems.append("cyclic codeword lemma %s" % [groups[g] for g in e.args[1]])
    env = {sig(b) for b in nl["ports"].get("acc_req", [None, []])[1]} | {sig(core.done)}
    local = {(core.src[int(t)], core.src[q][1]) for t, (q, _) in nl["taps"].items()}
    signals = [q for q in [("x", i) for i in range(core.nx)] + [("s", core_i) for core_i in range(n)]
               if q not in env]
    silent = [q for q in signals if q not in readers]
    if silent:
        problems.append("unread nets %s" % silent[:4])
    for part in range(0, len(signals), ACK):
        gates, used, goal = set(), set(), []
        for q in signals[part:part + ACK]:
            terms, roots = [], [q]
            for r in sorted(readers[q]):
                roots += [("s", r)] + pins(r)
                if (q, r) in local:
                    continue
                keep = "1'b1" if core.gates[r][0] == "c2" else \
                    re.sub(r"\b[Xf]\[\d+\]", "1'b0", F[r].replace(name(q), "1'b1"))
                terms.append("(f[%d] & ~(%s) & (%s))" % (r, F[r].replace(name(q), "1'b0"), keep))
            if not terms:
                problems.append("missing receipt")
            g2, _, seen = scope(roots, {("s", r) for r in readers[q]})
            gates |= g2
            used |= {owner[p] for p in seen | {q} if p in owner}
            goal.append("(~%s | (%s))" % (name(q), " & ".join(terms) or "1'b0"))
        nm = "ack_%d" % part
        module(nm, gates, close(used), "&{%s}" % ",\n ".join(goal),
               " | ".join(name(q) for q in signals[part:part + ACK]))
        goals.append(("indication.acknowledge", nm, "ok", "vac", ""))
    return texts, goals, problems


ENC = """module enc #(parameter D=4)(input [2*D-1:0] v, input [D-1:0] g, output [4*D-1:0] r);
genvar i; generate for (i=0;i<4*D;i=i+1) begin : b assign r[i] = g[i/4] & (v[2*(i/4)+:2] == (i%4)); end
endgenerate endmodule
module dec(input [3:0] r, input [1:0] old, output [1:0] v, output legal);
assign v = |r ? {r[3]|r[2], r[3]|r[1]} : old; assign legal = ~|(r & (r - 4'd1)); endmodule
"""


def settled(core):
    """The absolute settled value of every gate, a C-element having seen both inputs rise."""
    out = ["wire [%d:0] s;" % (len(core.gates) - 1)]
    for i, (t, pins) in enumerate(core.gates):
        r = tuple(core.ref(p, "X", "s") for p in pins)
        out.append("assign s[%d] = %s;" % (i, "%s & %s" % r if t == "c2" else VEXPR[t] % r))
    return out


def vec(core, bits):
    return "{%s}" % ", ".join(core.ref(b, "X", "s") for b in reversed(bits))


def function_checker(core):
    """Settled behavior against the word-level reference, for every legal input."""
    nl = core.nl
    out = {p: vec(core, bits) for p, (d, bits) in nl["ports"].items() if d == "output"}
    L = ["wire [%d:0] X;" % (core.nx - 1)] + settled(core)
    at = lambda p, w: "X[%d:%d]" % (core.base[p] + w - 1, core.base[p])
    if nl["top"] == "di_zs_encode":
        L += ["enc #(8) ei(.v({B, A}), .g(8'hff), .r({%s, %s}));" % (at("b", 16), at("a", 16)),
              "wire z = A==0 || B==0; wire n = !z && A<16 && B<16; wire w = !z && !n; wire [31:0] e;",
              "enc #(8) eo(.v({B, A}), .g({w,w,n|w,n|w,w,w,n|w,n|w}), .r(e));",
              "assign ok = %s && %s=={w,n,z} && {%s,%s}==e;" % (out["done"], out["op"], out["be"], out["ae"]),
              "assign vac = ~(ok && T==(z?0:n?1:2)); assign apart = 1'b1;"]
        head = "module fn(input [7:0] A, B, input [1:0] T, output ok, vac, apart);"
        return "%s\n%s\nendmodule\n" % (head, "\n".join(L))
    L += ["wire z = T==0; wire n = T==1; wire w = T==2;",
          "wire legal = w || (n && A<16 && B<16) || (z && (A==0 || B==0));",
          "wire [15:0] want = ACC + A*B; wire [15:0] P = A*B; wire [7:0] need;",
          "assign need[3:0] = {4{n|w}}; assign %s = {w,n,z};" % at("op", 3)]
    for k in range(4, 8):
        L.append("wire [16:0] c%d = ACC[%d:0] + P; assign need[%d] = w | (n & |c%d[16:%d]);"
                 % (k, 2 * k - 1, k, k, 2 * k))
    L += ["enc #(4) ea(.v(A), .g({w,w,n|w,n|w}), .r(%s));" % at("a", 16),
          "enc #(4) eb(.v(B), .g({w,w,n|w,n|w}), .r(%s));" % at("b", 16),
          "enc #(8) ec(.v(ACC), .g(need), .r(%s));" % at("acc", 32),
          "wire [31:0] q = %s; wire [15:0] store; wire [7:0] lg, mv;" % out["acc_next"],
          "genvar i; generate for (i=0;i<8;i=i+1) begin : d",
          "dec u(.r(q[4*i+:4]), .old(ACC[2*i+:2]), .v(store[2*i+:2]), .legal(lg[i])); assign mv[i] = |q[4*i+:4];",
          "end endgenerate",
          "assign ok = ~legal | (%s && &lg && mv==need && store==want && %s==({4{n}} & need[7:4]));"
          % (out["done"], out["acc_req"]),
          "assign vac = ~(legal && ok);"]
    pair = " | ".join("(%s & %s)" % tuple(core.ref(b, "X", "s") for b in r) for r in nl["excl"]) or "1'b0"
    L.append("assign apart = ~legal | ~(%s);" % pair)
    head = "module fn(input [7:0] A, B, input [15:0] ACC, input [1:0] T, output ok, vac, apart);"
    return "%s\n%s\nendmodule\n" % (head, "\n".join(L))


def lanes(core):
    """Gates that no input permitted by a token can move, by monotone closure from the spacer."""
    F, _ = core.next("X", "f")
    out = {}
    for tag, live in (("zero", lambda p, i: p == "op" and i == 0),
                      ("narrow", lambda p, i: (p == "op" and i == 1) or p == "acc" or (p in "ab" and i < 8))):
        on = {}
        for p, (d, bits) in core.nl["ports"].items():
            if d == "input":
                on.update({core.src[b]: live(p, i) for i, b in enumerate(bits)})
        for i in core.order:
            v = [on[core.src[b]] if isinstance(b, int) else False for b in core.gates[i][1]]
            on["s", i] = all(v) if core.gates[i][0] == "c2" else any(v)
        out[tag] = [i for i in range(len(core.gates)) if not on["s", i]]
    return out


def quench_checker(core):
    """In any state reachable under a zero (narrow) token the idle gates are at spacer."""
    F, _ = core.next("x", "s")
    n, nx = len(core.gates), core.nx
    silent = lanes(core)
    a, b, acc, op = (core.base[p] for p in ("a", "b", "acc", "op"))
    L = ["module quench(input [%d:0] X, m, input [%d:0] s, output zero, narrow, vz, vn);" % (nx - 1, n - 1),
         "wire [%d:0] x = X & m;" % (nx - 1)] + \
        ["wire h%d = s[%d] & ~(%s);" % (k, k, F[k]) for k in range(n)] + \
        ["wire inv = %s;" % none(range(n), "h"),
         "wire hz = inv & X[%d:%d]==3'b001 & ~|{X[%d:%d],X[%d:%d],X[%d:%d]};" % (
             op + 2, op, a + 15, a, b + 15, b, acc + 31, acc),
         "wire hn = inv & X[%d:%d]==3'b010 & ~|{X[%d:%d],X[%d:%d]};" % (op + 2, op, a + 15, a + 8, b + 15, b + 8)]
    done = core.ref(core.done)
    for tag, h, v in (("zero", "hz", "vz"), ("narrow", "hn", "vn")):
        L.append("assign %s = ~%s | ~|{%s};" % (tag, h, ", ".join("s[%d]" % i for i in silent[tag])))
        L.append("assign %s = ~(%s & %s);" % (v, h, done))
    return "\n".join(L + ["endmodule"]), silent


# ---------------------------------------------------------------- synchronous designs

def sync_checker(nl):
    """Next state of every register, clock gates included, against the word-level reference."""
    regs, ports = nl["regs"], {p: b for p, (_, b) in nl["ports"].items()}
    reg = {b: "%s[%d]" % (r.upper(), i) if r != "en" else "EN" for r, bits in regs.items() for i, b in enumerate(bits)}
    nets = {b: "%s[%d]" % (p.upper(), i) if p != "nz" else "NZ"
            for p in ("a", "b", "nz") if p in ports for i, b in enumerate(ports[p])}
    net = lambda b: "1'b" + b if isinstance(b, str) else reg.get(b) or nets.setdefault(b, "w%d" % b)
    icg = {y: ins for t, ins, y in nl["cells"] if t == "ICG"}
    body, dval = [], {}

    def enable(ck):
        return "1'b1" if ck == ports["clk"][0] else "%s & %s" % (enable(icg[ck][0]), net(icg[ck][1]))
    for t, ins, y in nl["cells"]:
        if t == "DFF":
            dval[y] = "((%s) ? %s : %s)" % (enable(ins[1]), net(ins[0]), reg[y])
        elif t == "MUX":
            body.append("assign %s = %s ? %s : %s;" % (net(y), net(ins[2]), net(ins[1]), net(ins[0])))
        elif t != "ICG":
            body.append("assign %s = %s;" % (net(y), VEXPR[t] % tuple(map(net, ins))))
    gated = "en" in regs
    nz = "NZ" if "nz" in ports else "((|A) & (|B))"
    want = {"acc": "EN ? ref_acc : ACC" if gated else "ref_acc", "en": nz,
            "ar": "%s ? A : AR" % nz if gated else "A", "br": "%s ? B : BR" % nz if gated else "B"}
    checks = ["{%s} == (%s)" % (", ".join(dval[b] for b in reversed(bits)), want[r]) for r, bits in regs.items()]
    if len(dval) != sum(map(len, regs.values())):
        raise ValueError("unmapped register")
    moves = " & ".join("(%s)" % c for c in checks)
    decl = ["wire %s;" % w for w in sorted(set(nets.values())) if w.startswith("w")]
    return "module sy(input [7:0] A,B,AR,BR, input EN, NZ, input [15:0] ACC, output ok, vac);\n%s\n" \
           "wire [15:0] ref_acc = ACC + AR*BR;\nassign ok = %s;\nassign vac = ~(ok & %s);\nendmodule\n" \
           % ("\n".join(decl + body), moves, "EN" if gated else "1'b1")


# ---------------------------------------------------------------- wire lemma

# One route: source x, receiving pin p, reader y (a C-element or an OR).  All delivery and
# firing subsets are free.  This licenses inserting an arbitrary delay on every wire, receipt
# hops of a daisy chain included, wherever the reader acknowledges the net.
PINS = """
module pin(input [1:0] f, x, p, change, fire, input c, y, enable, reset,
           output induction, persist, ack, base, vac, vack, vpersist);
  wire settled = c ? &f : |f;
  wire [1:0] xn = reset ? x & change : x | (change & f);
  wire [1:0] pn = (fire & x) | (~fire & p);
  wire want = c ? ((&p) | (y & (|p))) : |p;
  wire yn = enable ? want : y;
  wire want_n = c ? ((&pn) | (yn & (|pn))) : |pn;
  function automatic good(input [1:0] a, b, input z, phase, join_c, input [1:0] full);
    reg g;
    begin
      g = join_c ? &full : |full;
      if (phase) good = !(|(a & ~b)) && !(|(b & ~full)) && (!z || g) && (z || !(|b) || (join_c && !g));
      else       good = !(|(b & ~a)) && !(|(a & ~full)) && (!z || (join_c ? &b : |b));
    end
  endfunction
  wire hyp = good(x, p, y, reset, c, f);
  assign base = good(0,0,0,0,c,f) && good(f,f,settled,1,c,f);
  assign induction = !hyp || (good(xn,pn,yn,reset,c,f) && (reset ? (!yn || y) : (yn || !y)));
  assign persist = !hyp || enable || (want==y) || (want_n==want);
  wire essential = f[0] && settled && (c || !f[1]);
  assign ack = !hyp || !essential || (reset ? y || !(x[0] || p[0]) : !y || (x[0] && p[0]));
  assign vac = ~(hyp && yn != y);
  assign vack = ~(hyp && essential && reset && !y);
  assign vpersist = ~(hyp && !enable && want != y);
endmodule
"""


# ---------------------------------------------------------------- SAT driver

def sat_run(vlog, goals):
    """goals: (label, module, output, witness output, extra).  Returns [(label, proved, witnessed)]."""
    ys = ["read_verilog -sv chk.v", "hierarchy -check", "proc", "flatten -noscopeinfo", "opt_clean", "check -assert"]
    for k, (_, mod, out, vac, extra) in enumerate(goals):
        ys += ["log @@%d" % (2 * k), "sat %s -prove %s 1 %s" % (extra, out, mod),
               "log @@%d" % (2 * k + 1), "sat %s -prove %s 1 %s" % (extra, vac, mod)]
    log, _ = yosys("\n".join(ys) + "\n", {"chk.v": ENC + vlog})
    parts = re.split(r"^@@(\d+)\s*$", log, flags=re.M)
    res = {}
    for i in range(1, len(parts), 2):
        ok = "SAT proof finished - no model found: SUCCESS!" in parts[i + 1]
        if ok == ("SAT proof finished - model found: FAIL!" in parts[i + 1]):
            raise RuntimeError("inconclusive SAT run:\n" + parts[i + 1][-1500:])
        res[int(parts[i])] = ok
    if len(res) != 2 * len(goals):
        raise RuntimeError("missing SAT results")
    return [(g[0], res[2 * k], not res[2 * k + 1]) for k, g in enumerate(goals)]


def di_jobs(core, a_values=range(256), steps=True):
    """Every obligation of one clockless design as (verilog, goals) jobs, plus structure problems."""
    jobs, problems, info = [], [], {}
    if steps:
        t1, g1, p1 = step_checkers(core)
    else:
        t1, g1, p1 = {}, [], core.next("x", "s")[1]
    t2, g2, p2 = acknowledgement(core)
    t1.update(t2)
    for i in range(0, len(g1 + g2), 8):
        part = (g1 + g2)[i:i + 8]
        jobs.append(("\n".join(t1[k] for k in sorted({g[1] for g in part})), part))
    fn = function_checker(core)
    if core.nl["top"] == "di_zs_encode":
        jobs.append((fn, [("function.encode", "fn", "ok", "vac", "")]))
    else:
        jobs.append((fn, [("function.zero", "fn", "ok", "vac", "-set T 0"),
                          ("function.exclusive", "fn", "apart", "vac", "")]))
        jobs.append((fn, [("function.narrow", "fn", "ok", "vac", "-set T 1 -set A %d" % v) for v in range(16)]))
        vals = list(a_values)
        for i in range(0, len(vals), 8):
            jobs.append((fn, [("function.wide", "fn", "ok", "vac", "-set T 2 -set A %d" % v) for v in vals[i:i + 8]]))
        text, info = quench_checker(core)
        jobs.append((text, [("quench.zero", "quench", "zero", "vz", ""), ("quench.narrow", "quench", "narrow", "vn", "")]))
    return jobs, sorted(set(p1 + p2)), info
