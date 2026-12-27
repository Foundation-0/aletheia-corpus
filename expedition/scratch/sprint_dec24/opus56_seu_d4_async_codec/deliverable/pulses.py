"""Timed pulse harness: whole link, random gate delays 1..5, one consumer and one sender, identical for both designs."""
from collections import Counter
import importlib.util, os
_s = importlib.util.spec_from_file_location("seu_d4_model", os.path.join(os.path.dirname(os.path.abspath(__file__)), "seu_d4_model.py"))
M = importlib.util.module_from_spec(_s); _s.loader.exec_module(M)

class Link:
    """sender -> 2-phase wires -> receiver -> ack. The consumer waits for a steady valid_o, reads, and keeps the word when
    valid_o falls (and illegal_o, if present, is low). `net` cuts one receiver net so that hits invert it instead of a wire."""
    def __init__(s, nl, spec, toks, order, seed, skew=60, net=None, limit=30000, ackd=200):
        s.limit = limit; s.sim = sim = M.Sim(); sim.init = []; rng = M.lcg(seed); s.n = n = len(nl["encoder"]["ports"]["wire_o"]); dec = nl["decoder"]
        if net is not None:                                      # driver -> XOR -> all readers and ports
            dec = dict(dec, cells=[[c[0], {k: "drv" if k in ("Y", "Q", "y") and b == net else b for k, b in c[1].items()}] + c[2:] for c in dec["cells"]])
        E, D = M.inst(sim, nl["encoder"], "e", rng), M.inst(sim, dec, "d", rng); s.E, s.D = E, D
        s.ws = [sim.cell("WIRE", {"A": a, "Y": "w%d" % j}, 1) for j, a in enumerate(E["wire_o"])]
        xs = [sim.cell("$_XOR_", {"A": "w%d" % j, "B": "hit%d" % j, "Y": b}, 1) for j, b in enumerate(D["wire_i"])]
        if net is not None: xs.append(sim.cell("$_XOR_", {"A": "ddrv", "B": "hitnet", "Y": "d%s" % net}, 1))
        ack = sim.cell("WIRE", {"A": D["link_ack_o"][0], "Y": E["link_ack_i"][0]}, ackd)
        for c in sim.init + s.ws + xs + [ack]: sim.evalc(c, False)
        sim.run(limit)
        for m in (E, D): sim.put(m["rst_n"][0], 1)
        sim.run(limit); s.base = sim.t; s.got, s.mark, s.toks, s.order, s.skew, s.spec = [], [], toks, order, skew, spec
        s.st = [0, 0, 0, None]                                   # words sent, words launched, consumer timer id, held word
        s.ill = D["illegal_o"][0] if "illegal_o" in D else None
        sim.v["smp"] = sim.v["end"] = 0
        sim.hook.update({E["src_ack_o"][0]: s.launched, D["valid_o"][0]: s.edge, "smp": s.smp, "end": s.end})
        for k in ("cpl", "lock", "tok"):
            if k in dec["nets"]: sim.hook["d%s" % dec["nets"][k][0]] = lambda v, k=k: s.mark.append((k, v, sim.t - s.base))
        s.send()
    def send(s):
        i, sim, E = s.st[0], s.sim, s.E
        if i >= len(s.toks): return
        on = [j for j in range(s.n) if s.spec[s.toks[i]] >> j & 1]
        for r, x in enumerate(s.order): s.ws[on[x]][4] = 5 + s.skew * r
        for b in range(8): sim.put(E["data_i"][b], s.toks[i] >> b & 1, 40)
        sim.put(E["req_i"][0], 1, 120); s.st[0] += 1
    def launched(s, v):
        if v: s.st[1] += 1; s.mark.append(("launch", 1, s.sim.t - s.base)); s.sim.put(s.E["req_i"][0], 0, 60)
        else: s.send()
    def edge(s, v):
        s.st[2] += 1; s.mark.append(("valid", v, s.sim.t - s.base))
        if v and s.st[3] is None: s.sim.put("smp", s.st[2], 60)
        if not v and s.st[3] is not None: s.sim.put("end", s.st[2], 40)
    def smp(s, i):
        if i == s.st[2] and s.st[3] is None:
            s.st[3] = s.st[1], sum(s.sim.v[x] << b for b, x in enumerate(s.D["data_o"])); s.sim.put(s.D["ready_i"][0], 1, 5)
    def end(s, i):
        if i != s.st[2] or s.st[3] is None: return
        if s.ill is None or not s.sim.v[s.ill]: s.got.append(s.st[3])
        s.st[3] = None; s.sim.put(s.D["ready_i"][0], 0, 5)
    def finish(s):
        try: s.sim.run(s.limit)
        except RuntimeError: s.mark.append(("runt", 1, s.sim.t - s.base))
        return s.got, s.mark
    def save(s):
        m = s.sim; return (dict(m.v), list(m.q), m.t, m.n, m.ev, [c[7] for c in m.macros], [c[4] for c in s.ws], list(s.st), list(s.got), list(s.mark))
    def load(s, z):
        m = s.sim; m.v.update(z[0]); m.q[:] = z[1]; m.t, m.n, m.ev = z[2:5]
        for c, x in zip(m.macros, z[5]): c[7] = x
        for c, x in zip(s.ws, z[6]): c[4] = x
        s.st[:], s.got, s.mark = z[7], list(z[8]), list(z[9])
    def hit(s, hits):
        """hits: (wire or None, start, width); width 0 = the flip never ends"""
        for k, (w, t0, width) in enumerate(hits):
            h = "hitnet" if w is None else "hit%d" % w
            s.sim.poke(-2 * k - 1, h, 1, s.base + t0)
            if width: s.sim.poke(-2 * k, h, 0, s.base + t0 + width)

def pulse_run(nl, spec, toks, order, seed, hits, skew=60, net=None):
    k = Link(nl, spec, toks, order, seed, skew, net); k.hit(hits); return k.finish()

def sweep(nl, spec, toks, order, seed, times, shots, skew=60, net=None, limit=30000):
    """for each start time, fork the clean run just before it and apply each shot (a function t0 -> hits)"""
    k = Link(nl, spec, toks, order, seed, skew, net, limit)
    for t0 in times:
        k.sim.run(until=k.base + t0); z = k.save()
        for sh in shots:
            k.load(z); k.hit(sh(t0)); yield t0, sh, k.finish()
        k.load(z)

def classify(got, mark, toks):
    """same classes as silic0n#14: the attacked word is word 2 of 3"""
    runt = bool(mark) and mark[-1][0] == "runt"; rises = 0
    for k, v, _ in mark:
        if v and k in ("cpl", "lock"): rises = 0
        if v and k == "tok": rises += 1; runt = runt or rises > 1
    first = [x for i, x in got if i < 2]; hit = [x for i, x in got if i == 2]; nxt = [x for i, x in got if i > 2]
    if first != toks[:1]: return "WORD1", runt
    return ("WRONG" if hit not in ([], toks[1:2]) else "next-word" if nxt not in ([], toks[2:]) else
            "stopped" if not nxt else "delivered" if hit else "lost"), runt

WIDTHS = (1, 3, 10, 30, 100, 0)
CASES = ((0x91, (0, 1, 2, 3), 21), (0xCC, (3, 1, 0, 2), 22), (0x00, (2, 3, 1, 0), 23), (0xC6, (1, 0, 3, 2), 24),
         (0x91, (3, 2, 1, 0), 25), (0x5C, (0, 2, 1, 3), 26), (0xFF, (1, 3, 0, 2), 27), (0x27, (2, 0, 3, 1), 28))
def order_of(o, w):
    """extend a 4-wire arrival order to w wires"""
    return tuple(o) + tuple(range(4, w)) if o[0] % 2 == 0 else tuple(range(w - 1, 3, -1)) + tuple(o)

def window(mark, kind):
    """accept: detection of word 2 -> its acceptance (the silic0n#14 window). full: launch of word 2 -> its token has fallen"""
    up = [t for k, v, t in mark if k in ("cpl", "lock") and v]; acc = [t for k, v, t in mark if k == "tok" and v]
    if kind == "accept": return up[1] + 6, acc[1] + 1
    return [t for k, v, t in mark if k == "launch"][1], [t for k, v, t in mark if k == "tok" and not v][-2]

def job(a):
    """one case, one stimulus sweep. target: None = every link wire, else a list of receiver nets"""
    nl, spec, (mid, order, seed), kind, step, widths, target, limit = a; toks = [0x3C, mid, 0xA5]; n = Counter()
    k = Link(nl, spec, toks, order, seed, limit=limit); got, mark = k.finish()
    if got != list(enumerate(toks, 1)): raise RuntimeError("clean link failed")
    lo, hi = window(mark, kind)
    wires = [(None, [(lambda t0, w=w, d=d: [(w, t0, d)]) for w in range(k.n) for d in widths])] if target is None else [(x, [(lambda t0, d=d: [(None, t0, d)]) for d in widths]) for x in target]
    for net, shots in wires:
        for _, sh, (g, m) in sweep(nl, spec, toks, order, seed, range(lo, hi, step), shots, net=net, limit=limit):
            c, runt = classify(g, m, toks); perm = sh(0)[0][2] == 0
            n["runs"] += 1; n["runt"] += runt; n[("permanent " if perm else "pulse ") + c] += 1
            if net is not None and c in ("WRONG", "next-word", "WORD1"): n["net %s" % net] += 1
    return n
