"""Yosys SAT obligations on the mapped netlists. Each proof is paired with a satisfiable witness,
and each family has a sabotaged copy that the same query must refute.

  products   every lane multiplier of every eight-lane netlist equals a * b
  sums       the masked wrapping sum of nine terms, per netlist
  detectors  lane and tile zero flags
  step       one clock cycle of the clock-gated tile, gates folded into load enables
  capture    enables, operand latch and accumulator wiring of the two-phase tiles (structural)
  verifier   mapped W = 3, 5 and 31 digit logic: D + X = D' + (2^W - 1) c and 2D = D' + (2^W - 1) c
  dual rail  DATA phase of the pure dual-rail MAC, one-of-four rails decode to acc + a * b mod 2^16
"""
import json
import os
import re
import sys
from concurrent.futures import ThreadPoolExecutor

sys.dont_write_bytecode = True
from flow import COMB, HERE, JOBS, load, need, yosys

V = {"AND": "{0} & {1}", "OR": "{0} | {1}", "XOR": "{0} ^ {1}", "NAND": "~({0} & {1})", "NOR": "~({0} | {1})",
     "XNOR": "~({0} ^ {1})", "NOT": "~{0}", "BUF": "{0}", "MUX": "{2} ? {1} : {0}", "NOR3": "~({0} | {1} | {2})",
     "NOR4": "~({0} | {1} | {2} | {3})"}
TILES = ("sync_tile_clockgated", "reference_nrz", "prover_nrz", "proof_tile")


def sat(text, goals):
    """goals: (name, module, assumptions, ok, hit). Returns (name, proved, witnessed)."""
    s = "read_verilog -sv m.sv\nhierarchy\nproc\nflatten -noscopeinfo\nopt_expr\nopt_clean\n"
    for _, mod, given, ok, hit in goals:
        s += f"sat -set {ok} 0 {given} {mod}\n" + (f"sat -set {hit} 1 {given} {mod}\n" if hit else "")
    log, _ = yosys(s, {"m.sv": text})
    v = ["no model found" not in x for x in log.splitlines() if x.startswith("SAT solving finished")]
    need(len(v) == sum(1 + bool(g[4]) for g in goals), "missing SAT verdict")
    it = iter(v)
    return [(g[0], not next(it), next(it) if g[4] else None) for g in goals]


def tail(nl, *names):
    for n in names:
        for k, v in nl["names"].items():
            if k == n or k.endswith("." + n):
                return v
    raise KeyError(names)


def bus(name, bits):
    return {b: f"{name}[{i}]" for i, b in enumerate(bits)}


def cat(xs):
    return "{" + ", ".join(reversed(xs)) + "}"


def cone(nl, outs, cut):
    """Mapped gates between the cut and outs as Verilog, internal wires renamed by first use."""
    drv = {c[3][0]: c for c in nl["cells"] if c[0] in COMB}
    name, lines, state = dict(cut, **{"0": "1'b0", "1": "1'b1"}), [], {}
    todo = list(reversed(outs))
    while todo:
        b = todo[-1]
        if b in name:
            todo.pop()
            continue
        need(b in drv, f"cone leaves the cut at net {b}")
        miss = [x for x in drv[b][2] if x not in name]
        if miss:
            need(state.get(b, 0) < 2, "combinational loop")
            state[b] = state.get(b, 0) + 1
            todo += miss
            continue
        name[b] = f"k{len(lines)}"
        lines.append(f"  wire {name[b]} = {V[drv[b][0]].format(*[name[x] for x in drv[b][2]])};")
        todo.pop()
    return "\n".join(lines), [name[b] for b in outs]


def mul_mod(body, outs):
    return f"module mul(input [7:0] a, b, output ok, hit);\n{body}\n  wire [15:0] p = {cat(outs)};\n" \
           "  assign ok = p == a * b;\n  assign hit = ok & a == 8'd255 & b[3:0] == 4'd15;\nendmodule\n"


def tile_items(nl):
    """Distinct product, sum and detector obligations of one eight-lane netlist."""
    out = {}
    ar, br, v, acc = (tail(nl, k) for k in ("ar", "br", "v", "acc"))
    p = tail(nl, "u_dp.p", "p")
    drv = {c[3][0]: c for c in nl["cells"]}
    for k in range(8):
        r = slice(8 * k, 8 * k + 8)
        body, outs = cone(nl, p[16 * k:16 * k + 16], bus("a", ar[r]) | bus("b", br[r]))
        out.setdefault(("mul", mul_mod(body, outs)), []).append(k)
    s = [drv[b][2][0] for b in acc]
    body, outs = cone(nl, s, bus("p", p) | bus("acc", acc) | bus("v", v))
    term = " + ".join(f"(v[{k}] ? p[{16*k} +: 16] : 16'd0)" for k in range(8))
    out["sum", f"module sum(input [7:0] v, input [127:0] p, input [19:0] acc, output ok, hit);\n{body}\n"
        f"  wire [19:0] s = {cat(outs)};\n  wire [20:0] w = {{1'b0, acc}} + {term};\n  assign ok = s == w[19:0];\n"
        "  assign hit = ok & w[20] & v == 8'h5a;\nendmodule\n"] = [0]
    body, outs = cone(nl, tail(nl, "nz") + tail(nl, "tnz"), bus("a", nl["ports"]["a"][1]) | bus("b", nl["ports"]["b"][1]))
    lane = cat([f"(a[{8*k} +: 8] * b[{8*k} +: 8] != 16'd0)" for k in range(8)])
    out["zdet", f"module zdet(input [63:0] a, b, output ok, hit);\n{body}\n  wire [8:0] z = {cat(outs)};\n"
        f"  wire [7:0] w = {lane};\n  assign ok = z == {{|w, w}};\n  assign hit = ok & w == 8'd5;\nendmodule\n"] = [0]
    return out


def goals_of(kind, name):
    if kind == "mul":
        return [(f"{name}, b[7:4]={v}", "mul", f"-set b[7:4] {v}", "ok", "hit") for v in range(16)]
    return [(name, kind, "", "ok", "hit")]


def sync_step(nl):
    """Next state of every register of the clocked tile, for all states and operands."""
    seq = {c[3][0]: c for c in nl["cells"] if c[0] in ("DFF", "ICG")}
    clk = nl["ports"]["clk"][1][0]
    regs = {r: tail(nl, r) for r in ("ar", "br", "v", "acc")} | {"en": tail(nl, "en")[:1]}
    regs["en"] = [b for b in tail(nl, "u.en", "en") if b in seq]
    cut = {}
    for r, bits in regs.items():
        cut |= bus(r, bits)
    cut |= bus("a", nl["ports"]["a"][1]) | bus("b", nl["ports"]["b"][1])
    cut |= bus("s", [seq[b][2][0] for b in regs["acc"]])

    def gates(ck):
        g = []
        while ck != clk:
            g.append(seq[ck][2][1])
            ck = seq[ck][2][0]
        return g
    flat = [(r, i, seq[b]) for r, bits in regs.items() for i, b in enumerate(bits)]
    nets = list(dict.fromkeys(x for _, _, c in flat for x in [c[2][0]] + gates(c[2][1])))
    body, names = cone(nl, nets, cut)
    nm = dict(zip(nets, names))
    lines = []
    for r, bits in regs.items():
        nxt = [f"(({' & '.join(nm[e] for e in gates(c[2][1]))}) ? {nm[c[2][0]]} : {r}[{i}])" for q, i, c in flat if q == r]
        lines.append(f"  wire [{len(bits)-1}:0] {r}_n = {cat(nxt)};")
    lane = " & ".join(f"{r}_n[{8*k} +: 8] == (nz[{k}] ? {x}[{8*k} +: 8] : {r}[{8*k} +: 8])" for k in range(8) for r, x in (("ar", "a"), ("br", "b")))
    flags = cat([f"((|a[{8*k} +: 8]) & (|b[{8*k} +: 8]))" for k in range(8)])
    ports = ", ".join(f"input [{len(b)-1}:0] {r}" for r, b in regs.items())
    return f"module step({ports}, input [63:0] a, b, input [19:0] s, output ok, hit);\n{body}\n" + "\n".join(lines) + \
           f"\n  wire [7:0] nz = {flags};\n  wire live = |nz;\n  assign ok = {lane} & v_n == (live ? nz : v) & en_n == live & acc_n == (en ? s : acc);\n" \
           "  assign hit = ok & !live & en & acc_n != acc & a != 0 & b != 0;\nendmodule\n"


def two_phase_wiring(nl):
    """Operand latches, masks and accumulator pins of a two-phase tile, read from the netlist."""
    drv = {o: c for c in nl["cells"] for o in c[3]}
    nz, v, acc = tail(nl, "nz"), tail(nl, "v"), tail(nl, "acc")
    opens = {drv[b][2][1] for b in v}
    need(len(opens) == 1, "one opening net")
    x = opens.pop()
    need([drv[b][2][0] for b in v] == nz, "lane masks")
    for r, port in (("ar", "a"), ("br", "b")):
        for i, b in enumerate(tail(nl, r)):
            c = drv[b]
            need(c[0] == "DLAT" and c[2][0] == nl["ports"][port][1][i], "operand latch")
            e = drv[c[2][1]]
            need(e[0] == "AND" and set(e[2]) == {x, nz[i // 8]}, "lane enable")
    need(len({drv[b][2][1] for b in acc}) == 1, "one accumulator clock")
    return 128 + 8 + 20


def verifier_mod(nl, W, pre=""):
    """Digit update of the mapped verifier with all slices together. The new digit is the sum rail of a slice
    plus the carry rail that arrives from its lower neighbour. That is what the slice stores (hazard.py)."""
    n = nl["names"]
    q = [[n[f"{pre}s[{j}].u.q{d}"][0] for j in range(W)] for d in range(3)]
    port = lambda p: nl["ports"][p][1]
    cut = bus("q0", q[0]) | bus("q1", q[1]) | bus("q2", q[2]) | bus("x0", port("x0")) | bus("x1", port("x1")) | bus("dbl", port("dbl"))
    pin = lambda r: [n[f"{pre}s[{j}].u.{r}"][0] for j in range(W)]
    body, outs = cone(nl, pin("st") + pin("sf") + pin("cit") + pin("cif") + pin("ct"), cut)
    st, sf, ci, cf, ct = (cat(outs[i * W:i * W + W]) for i in range(5))
    r = f"[{W-1}:0]"
    val = lambda one, two: f"({{2'b0, {one}}} + {{1'b0, {two}, 1'b0}})"
    head = f"  wire {r} st = {st}, sf = {sf}, ci = {ci}, cf = {cf}, ct = {ct};\n" \
           f"  wire hot = (q0 ^ q1 ^ q2) == ~{W}'d0 & (q0 & q1) == 0 & (q0 & q2) == 0 & (q1 & q2) == 0;\n" \
           f"  wire rails = (st ^ sf) == ~{W}'d0 & (ci ^ cf) == ~{W}'d0;\n" \
           f"  wire [{W+1}:0] D = {val('q1', 'q2')}, N = {{2'b0, st}} + {{2'b0, ci}} + (ct[{W-1}] ? {W+2}'d{(1 << W) - 1} : {W+2}'d0);\n"
    inp = f"input {r} q0, q1, q2, x0, x1, input [0:0] dbl, output ok, hit"
    add = f"module vadd({inp});\n{body}\n{head}  wire legal = hot & !dbl & x0 == ~x1;\n" \
          f"  assign ok = !legal | (rails & N == D + {{2'b0, x1}});\n  assign hit = legal & ok & ct[{W-1}] & x1 != 0;\nendmodule\n"
    dbl = f"module vdbl({inp});\n{body}\n{head}  wire legal = hot & dbl & x0 == 0 & x1 == 0;\n" \
          f"  wire [{W+2}:0] E = {{D, 1'b0}}, F = {{1'b0, st}} + {{1'b0, ci}} + (q2[{W-1}] ? {W+3}'d{2 * ((1 << W) - 1)} : q1[{W-1}] ? {W+3}'d{(1 << W) - 1} : {W+3}'d0);\n" \
          f"  assign ok = !legal | (rails & F == E);\n  assign hit = legal & ok & q2[{W-1}];\nendmodule\n"
    return add + dbl, [(f"verifier W={W} add", "vadd", "", "ok", "hit"), (f"verifier W={W} double", "vdbl", "", "ok", "hit")]


def slices_identical(nl, W, pre="u_v."):
    """Every slice is the slice that hazard.py explores, wired into one ring, with a join tree over all slices."""
    drv = {c[3][0]: c for c in nl["cells"]}
    n, forms = nl["names"], set()
    for j in range(W):
        p = f"{pre}s[{j}].u."
        role = {bits[0]: k[len(p):] for k, bits in n.items() if k.startswith(p) and "." not in k[len(p):]}
        cs = [(c[0], c[1][len(p):], tuple(role[b] for b in c[2]), role[c[3][0]]) for c in nl["cells"] if c[1].startswith(p)]
        need(len(cs) == 54, "slice size")
        forms.add(tuple(sorted(cs)))
        lo = f"{pre}s[{(j + W - 1) % W}].u."
        for a, b in (("cit", "ct"), ("cif", "cf"), ("zit", "zt"), ("zif", "y0")):
            need(n[p + a] == n[lo + b], "ring")
    need(len(forms) == 1, "slices differ")
    leaves, todo, joins = [], [nl["ports"]["vack" if pre else "ack"][1][0]], 0
    while todo:
        c = drv[todo.pop()]
        if c[0] == "C2" and "u_tree" in c[1]:
            joins += 1
            todo += c[2]
        else:
            leaves.append(c[1])
    need(sorted(leaves) == sorted(f"{pre}s[{j}].u.u_dn" for j in range(W)) and joins == W - 1, "join tree")
    return W


def dual_rail():
    """Mapped dual-rail MAC. From an all-low spacer inputs only rise and all gates are monotone, so a Muller
    join settles in the DATA phase to the AND of its pins. Returns its size and the SAT jobs: operand gating,
    four carry-save rows, carry completion and done. Their composition is acc + a * b mod 2^16."""
    src = {}
    for n in ("di_cca.sv", "di_mac8.sv"):
        with open(os.path.join(HERE, "baselines", n)) as f:
            src[n] = f.read()
    # The C-element model has feedback. As a black box it stays one cell, as in every other tile.
    src["di_cca.sv"] = re.sub(r"module c2\s*\(.*?endmodule", "(* blackbox *) module c2 (input wire a, input wire b, output wire q); endmodule",
                              src["di_cca.sv"], count=1, flags=re.S)
    _, out = yosys("read_verilog -sv -DSYNTHESIS di_cca.sv di_mac8.sv\nhierarchy -top di_mac8\nproc\nopt\ntechmap\nopt\nopt_clean\n"
                   "setattr -mod -unset keep_hierarchy *\nflatten -noscopeinfo\nopt_clean\nwrite_json n.json\n", src)
    m = json.loads(out["n.json"])["modules"]["di_mac8"]
    cs, joins = [], 0
    for i, c in enumerate(m["cells"].values()):
        t, con = c["type"].strip("$_"), c["connections"]
        joins += t == "c2"
        need(t in ("c2", "AND", "OR"), "not monotone: " + t)
        pins, y = ([con["a"][0], con["b"][0]], con["q"]) if t == "c2" else ([con["A"][0], con["B"][0]], con["Y"])
        cs.append(["AND" if t == "c2" else t, str(i), pins, y])
    nl = {"cells": cs}
    n = {k.lstrip("\\"): v["bits"] for k, v in m["netnames"].items() if "$" not in k}
    enc = lambda x, w: cat([f"({x}[{2 * (i // 4) + 1}:{2 * (i // 4)}] == 2'd{i % 4})" for i in range(2 * w)])
    real = lambda d: {b: x for b, x in d.items() if b not in ("0", "1", "x")}
    jobs = []

    def lemma(name, ports, wires, cut, outs, spec, hit):
        body, got = cone(nl, outs, real(cut))
        jobs.append((f"module m({ports}, output ok, hit);\n{wires}{body}\n  wire [{len(outs)-1}:0] o = {cat(got)};\n"
                     f"  assign ok = {spec};\n  assign hit = ok & {hit};\nendmodule\n", [("dual-rail MAC, " + name, "m", "", "ok", "hit")]))
    abc = "input [7:0] a, b, input [15:0] c"
    rails = f"  wire [15:0] ar = {enc('a', 8)}, br = {enc('b', 8)};\n  wire [31:0] cr = {enc('c', 16)};\n  wire go = a != 0 & b != 0;\n"
    lemma("operand gating", abc, rails, bus("ar", n["a"]) | bus("br", n["b"]) | bus("cr", n["acc"]),
          n["ga"] + n["gb"] + n["gacc"] + n["bypass"] + [n["go"][0], n["skip"][0]],
          "o == {!go, go, {32{!go}} & cr, {32{go}} & cr, {16{go}} & br, {16{go}} & ar}", "!go & c == 16'd77")
    for j in range(4):
        # carry into digit i of row j is dual rail for i in j..j+4 and absent in row 0
        live = [i for i in range(j, min(j + 5, 8))] if j else []
        nxt = [i for i in range(j + 1, min(j + 6, 8))]
        kr = {}
        for i in live:
            kr[n[f"c[{j}]"][2 * i]], kr[n[f"c[{j}]"][2 * i + 1]] = f"~k[{i}]", f"k[{i}]"
        cut = bus("ar", n["ga"]) | {b: f"br[{i}]" for i, b in enumerate(n["gb"][4 * j:4 * j + 4])} | bus("cr", n[f"x[{j}]"]) | kr
        w = f"  wire [15:0] ar = {enc('a', 8)};\n  wire [3:0] br = {enc('b', 2)};\n  wire [31:0] cr = {enc('c', 16)};\n"
        outs = n[f"x[{j+1}]"] + [n[f"c[{j+1}]"][2 * i + r] for i in nxt for r in (0, 1)]
        dig = cat([f"(o[{4*i+3}] | o[{4*i + (1 if h == 0 else 2)}])" for i in range(8) for h in (0, 1)])
        old = " + ".join(["16'd0"] + [f"{{15'd0, k[{i}]}} * 16'd{4**i}" for i in live])
        new = " + ".join([f"{{15'd0, o[{32 + 2*q + 1}]}} * 16'd{4**i}" for q, i in enumerate(nxt)])
        w += f"  wire [15:0] s = {dig};\n  wire [15:0] ab = a * b;\n"
        legal = " & ".join([f"o[31:0] == {enc('s', 16)}"] + [f"(o[{32+2*q}] ^ o[{33+2*q}])" for q in range(len(nxt))])
        lemma(f"row {j}", "input [7:0] a, input [1:0] b, input [15:0] c, input [7:0] k", w, cut, outs,
              f"{legal} & (s + {new}) == (c + {old} + (ab << {2*j}))".replace("(s + )", "s"), "b == 3 & a == 8'd255 & c == 16'hffff")
    kr = {}
    for i in range(4, 8):
        kr[n["c[4]"][2 * i]], kr[n["c[4]"][2 * i + 1]] = f"~k[{i}]", f"k[{i}]"
    lemma("carry completion", "input [15:0] c, input [7:0] k", f"  wire [31:0] cr = {enc('c', 16)};\n  wire [15:0] s = c + "
          + " + ".join(f"{{15'd0, k[{i}]}} * 16'd{4**i}" for i in range(4, 8)) + ";\n", bus("cr", n["x[4]"]) | kr, n["sum"],
          f"o == {enc('s', 16)}", "k[7:4] == 4'hf & c == 16'hffff")
    lemma("multiples", "input [7:0] a", f"  wire [15:0] ar = {enc('a', 8)};\n  wire [9:0] t = a * 2, u = a * 3;\n", bus("ar", n["ga"]),
          n["d2"] + n["d3"], f"o == {{{enc('u', 10)}, {enc('t', 10)}}}", "a == 8'd255")
    lemma("done", "input [15:0] c, input [7:0] a, input skip", f"  wire [9:0] t = a * 2, u = a * 3;\n  wire [31:0] cr = {enc('c', 16)};\n  wire [19:0] tr = {enc('t', 10)} & {{20{{!skip}}}}, ur = {enc('u', 10)} & {{20{{!skip}}}};\n",
          bus("cr", n["acc_next"]) | bus("tr", n["d2"]) | bus("ur", n["d3"]) | {n["skip"][0]: "skip"}, n["done"], "o == 1'b1", "skip")
    drv = {c[3][0]: c for c in cs}
    for i, b in enumerate(n["acc_next"]):
        need(drv[b][0] == "OR" and set(drv[b][2]) == {n["sum"][i], n["bypass"][i]}, "result merge")
    # With go low every product and row rail stays low, so only the bypass drives the result.
    low = {b: "1'b0" for k in ("ga", "gb", "gacc") for b in n[k]}
    body, outs = cone(nl, n["sum"] + n["d2"] + n["d3"], real(low))
    val = {"1'b0": 0}
    for name, x, op, y in re.findall(r"wire (k\d+) = (\S+) ([&|]) (\S+);", body):
        val[name] = val[x] & val[y] if op == "&" else val[x] | val[y]
    need(all(val[x] == 0 for x in outs), "bypass leaves the multiplier at the spacer")
    return {"muller_joins": joins, "sat_lemmas": len(jobs)}, jobs


def mutate(text):
    """One gate of the proven cone changed: the first AND becomes OR."""
    lines = text.split("\n")
    i = max(i for i, x in enumerate(lines) if re.fullmatch(r"  wire k\d+ = \S+ & \S+;", x))
    lines[i] = lines[i].replace(" & ", " | ")
    return "\n".join(lines)


def run():
    nls = {n: load(n) for n in TILES + ("verifier_w3", "verifier_w5", "verifier_di")}
    items, users = {}, {}
    for n in TILES:
        for (kind, text), lanes in tile_items(nls[n]).items():
            items[kind, text] = None
            users.setdefault((kind, text), []).append((n, len(lanes)))
    jobs, bad = [], []
    for kind, text in items:
        who = users[kind, text]
        gs = goals_of(kind, kind + " of " + ", ".join(f"{n} x{c}" if kind == "mul" else n for n, c in who))
        jobs += [(text, gs[i::4]) for i in range(4)] if kind == "mul" else [(text, gs)]
        bad.append((mutate(text), gs[-1:]))
    jobs.append((sync_step(nls["sync_tile_clockgated"]), [("clock-gated tile step", "step", "", "ok", "hit")]))
    for n, W in (("verifier_w3", 3), ("verifier_w5", 5), ("verifier_di", 31)):
        text, gs = verifier_mod(nls[n], W)
        jobs += [(text, [g]) for g in gs]
        bad.append((mutate(text), gs[1:]))
    size, dr = dual_rail()
    jobs += dr
    bad += [(mutate(t), g) for t, g in dr if " row " in g[0][0]]
    with ThreadPoolExecutor(JOBS) as pool:
        rows = [r for part in pool.map(lambda j: sat(*j), jobs) for r in part]
        neg = [r for part in pool.map(lambda j: sat(*j), bad) for r in part]
    for name, proved, seen in rows:
        need(proved, "refuted: " + name)
        need(seen is not False, "vacuous: " + name)
    for name, proved, _ in neg:
        need(not proved, "mutant not refuted: " + name)
    return {"proved": len(rows), "witnessed": sum(r[2] is True for r in rows), "mutants_refuted": len(neg),
            "distinct_cones": {k: sum(1 for q in items if q[0] == k) for k in ("mul", "sum", "zdet")},
            "storage_pins_checked": {n: two_phase_wiring(nls[n]) for n in TILES[1:]},
            "identical_slices": slices_identical(nls["proof_tile"], 31), "dual_rail_mac": size}


if __name__ == "__main__":
    print(json.dumps(run(), indent=1))
