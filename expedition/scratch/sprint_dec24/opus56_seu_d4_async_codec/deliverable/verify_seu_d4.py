"""Main verifier (standard library only, no Yosys): codes, bounds, upsets on the gates, timed pulses, mutants.

  python3 -I -B verify_seu_d4.py [--jobs N]        output does not depend on N
"""
import hashlib, importlib.util, json, os, sys
import multiprocessing as mp
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
_s = importlib.util.spec_from_file_location("pulses", os.path.join(HERE, "pulses.py"))
P = importlib.util.module_from_spec(_s); sys.modules["pulses"] = P; _s.loader.exec_module(P); M = P.M; pc = int.bit_count
MAIN = (15, 16, 14)
with open(os.path.join(HERE, "seu_d4_netlist.json")) as f: NL = json.load(f)
with open(os.path.join(HERE, "s2x8_baseline_netlist.json")) as f: S2NL = json.load(f)
SPEC = {c: M.spec_table(c) for c in M.N_OF}; S2SPEC = [M.s2x8(b) for b in range(256)]

def check(name, ok, detail=""):
    if not ok: raise RuntimeError("FAILED %s %s" % (name, detail))
    print("[OK] %s%s" % (name, (" :: " + str(detail)) if detail != "" else ""), flush=True)

# ---------------------------------------------------------------- bounds
@lru_cache(None)
def J(n, w):
    """Johnson upper bound on A(n,4,w): two words of a d=4 code share at most w-2 ones; delete/fix one wire and round down"""
    w = min(w, n - w)
    if w < 0: return 0
    if w <= 1: return 1
    if w == 2: return n // 2
    return min(n * J(n - 1, w - 1) // w, n * J(n - 1, w) // (n - w))

def sec_bounds():
    best = {n: max((J(n, w), w) for w in range(n + 1)) for n in range(4, 14)}
    check("B1 no constant-weight d>=4 code with n<=13 wires carries a byte, for any w", all(v[0] < 256 for v in best.values()), "largest bound at n=13: %d (w=%d)" % best[13])
    row = {n: [(w, J(n, w)) for w in range(3, n // 2 + 1)] for n in (14, 15)}
    check("B2 n=14 needs w>=6; n=15 needs w>=5", all(b < 256 for w, b in row[14] if w <= 5) and J(14, 6) >= 256 and J(15, 4) < 256 <= J(15, 5), "upper bounds (w, max words): n=14 %s; n=15 %s" % (row[14], row[15]))
    n4 = min(n for n in range(8, 60) if J(n, 4) >= 256)
    check("B3 w<=4 with d>=4 needs many wires", max(J(n4 - 1, w) for w in range(5)) < 256, "n >= %d at w=4" % n4)
    check("B4 any d>=4 code of 256 words (any weights) needs n>=13", 2 ** 11 // 12 < 256, "puncture to d=3, sphere packing: A(12,4) <= floor(2^11/12) = %d" % (2 ** 11 // 12))
    gs = {}
    for n, w in ((14, 6), (15, 5), (15, 6)):
        c = Counter(sum(S) % n for S in combinations(range(n), w)); gs[n, w] = max(c.values())
    check("B5 Graham-Sloane residue classes alone are too small at (14,6) and (15,5)", gs[14, 6] < 256 and gs[15, 5] < 256 <= gs[15, 6], gs)

# ---------------------------------------------------------------- codes
def spectrum(T): return dict(sorted(Counter(pc(a ^ b) for a, b in combinations(T, 2)).items()))

def upsets(T, n):
    """complete words plus every 1-, 2-, 3-wire upset, exact-match receiver: {weight: (patterns, silent wrong, detected)}"""
    inv = {x: b for b, x in enumerate(T)}; out = {}
    for t in (1, 2, 3):
        es = [sum(1 << i for i in S) for S in combinations(range(n), t)]
        bad = sum((x ^ e) in inv for x in T for e in es); out[t] = (256 * len(es), bad, 256 * len(es) - bad)
    return out

def sec_codes():
    for c in (15, 16, 14, 18, 20, 8, 12):
        T, n, w, name = (S2SPEC, 16, 4, "S2x8 x2 (silic0n#14)") if c == 12 else (SPEC[c], M.N_OF[c], M.W_OF[c], M.NAME[c])
        sp, u = spectrum(T), upsets(T, n)
        sperner = all(a & b != a for a in T for b in T if a != b)
        check("C1 %-19s n=%d w=%d d=%d: 256 distinct words, constant weight, unordered" % (name, n, w, min(sp)), len(set(T)) == 256 and {pc(x) for x in T} == {w} and sperner and max(T) < 1 << n and (min(sp) >= 4) == (c not in (8, 12)), "pairs by distance %s" % sp)
        tot = [sum(u[t][i] for t in u) for i in range(3)]
        check("C2 %-19s 1/2/3-wire upsets on complete words" % name, (tot[1] == 0) == (min(sp) >= 4), "silent wrong %d / %d, detected %d, corrected 0 (per weight, (patterns, silent, detected): %s)" % (tot[1], tot[0], tot[2], u))
        if c in MAIN:
            near = {x ^ 1 << i: b for b, x in enumerate(T) for i in range(n)}
            es = [sum(1 << i for i in S) for S in combinations(range(n), 3)]
            mis = sum(near.get(x ^ e, b) != b for b, x in enumerate(T) for e in es)
            check("C3 %-19s correcting 1 upset instead of detecting is possible but gives up the 3-upset guarantee" % name, len(near) == 256 * n and mis > 0, "single upsets correctable %d/%d; triple upsets then miscorrected %d/%d" % (256 * n, 256 * n, mis, 256 * len(es)))
            al = 0; inv = {x: b for b, x in enumerate(T)}
            for x in T:
                on = [i for i in range(n) if x >> i & 1]
                for i, j in combinations(on, 2):
                    y = x ^ 1 << i ^ 1 << j; al += sum((y ^ 1 << a ^ 1 << b) in inv and (y ^ 1 << a ^ 1 << b) != x for a, b in combinations(range(n), 2))
            check("C4 %-19s LIMIT: 2 upsets that overlap a word still missing 2 transitions can form another word" % name, al == 2 * sp[4], "%d of %d patterns = 2 x (pairs at distance 4)" % (al, 256 * comb(w, 2) * comb(n, 2)))
    L = sorted((x for x in range(1 << 12) if not x & x >> 1), key=lambda x: (pc(x), x))[:256]; u = upsets(L, 12)
    check("C1 sparse LWC-12 (12 wires + a strobe, never built as gates): NOT constant weight, NOT unordered, d=1", 2 * sum(map(pc, L)) == 377 * 4 and min(spectrum(L)) == 1, "weights %s, average 377/128; silent wrong %d / %d on 1/2/3-wire upsets" % (dict(sorted(Counter(map(pc, L)).items())), sum(u[t][1] for t in u), sum(u[t][0] for t in u)))
    order, orbits = M.psl_orbits(); T = set(SPEC[14]); o91 = [o for _, o in orbits if len(o) == 91]
    three = [o for o in o91 if o & T]; U = set().union(*three)
    check("C5 PSL14 words lie in three 91-word orbits of PSL(2,13)", order == 1092 and len(three) == 3 and T <= U and len(U) == 273 and M.dmin(sorted(U)) == 4, "group order %d, union 273 words, d=4" % order)

# ---------------------------------------------------------------- bit-parallel gate evaluation
STATE = ("$_DLATCH_N_", "$_DLATCH_PN0_", "$_DFF_PN0_", "$_DFF_NN0_", "seu_rise_delay")
OUT = ("Y", "Q", "y")
def outnet(c): return next(b for k, b in c[1].items() if k in OUT)
def plan(cells, given):
    """topological order of the gates once `given` nets are cut"""
    known = set(given) | {"0", "1", "x"}; todo = [i for i, c in enumerate(cells) if c[0] not in STATE and outnet(c) not in known]; out = []
    while todo:
        rest = []
        for i in todo:
            if all(b in known for k, b in cells[i][1].items() if k not in OUT): out.append(i); known.add(outnet(cells[i]))
            else: rest.append(i)
        if len(rest) == len(todo): break
        todo = rest
    return out
def evaluate(cells, order, v, full):
    v = dict(v); v["0"] = v["x"] = 0; v["1"] = full
    for i in order:
        t, p = cells[i][0], cells[i][1]; a = v[p["A"]]; b = v[p["B"]] if "B" in p else 0
        v[p["Y"]] = a & b if t == "$_AND_" else a | b if t == "$_OR_" else a ^ b if t == "$_XOR_" else full ^ a if t == "$_NOT_" else full ^ a ^ b if t == "$_XNOR_" else a
    return v
def col(i, n):
    """bit x of the result = bit i of x, for x < 2^n"""
    h = 1 << i; x = ((1 << h) - 1) << h; k = 2 * h
    while k < 1 << n: x |= x << k; k *= 2
    return x
@lru_cache(None)
def setup(code):
    """all 2^n toggle patterns x, each with its own pseudo-random prev; cap = x ^ prev"""
    n = M.N_OF[code]; d = NL[str(code)]["decoder"]; e = NL[str(code)]["encoder"]; full = (1 << (1 << n)) - 1; v = {}
    X = [col(i, n) for i in range(n)]
    for i in range(n):
        r = int.from_bytes(hashlib.shake_256(b"prev%d" % i).digest(max(1, (1 << n) // 8)), "little")
        v[d["nets"]["prev"][i]] = r; v[d["nets"]["cap"][i]] = r ^ X[i]
    H = sum(1 << x for x in SPEC[code]); D = [sum(1 << x for b, x in enumerate(SPEC[code]) if b >> j & 1) for j in range(8)]
    ev = {b: col(j, 8) for j, b in enumerate(e["ports"]["data_i"])}
    MSK = [sum((SPEC[code][b] >> i & 1) << b for b in range(256)) for i in range(n)]
    return {"decoder": (v, plan(d["cells"], v), full), "encoder": (ev, plan(e["cells"], ev), (1 << 256) - 1)}, H, D, MSK
def comb_ok(code, side, cells):
    S, H, D, MSK = setup(code); v, order, full = S[side]; r = evaluate(cells, order, v, full); m = NL[str(code)][side]
    if side == "encoder": return [r[b] for b in m["nets"]["mask"]] == MSK
    return r[m["nets"]["hit"][0]] == H and all((r[b] ^ D[j]) & H == 0 for j, b in enumerate(m["ports"]["data_o"]))
def depth(m, nets, out):
    given = [b for k in nets for b in (m["nets"].get(k) or m["ports"][k])]; L = {b: 0 for b in given}
    for i in plan(m["cells"], given):
        c = m["cells"][i]; L[outnet(c)] = 1 + max(L.get(b, 0) for k, b in c[1].items() if k not in OUT)
    return max(L[b] for b in out)

def sec_gates():
    for c in MAIN:
        n = M.N_OF[c]; nl = NL[str(c)]
        check("G1 %-6s gates, all 2^%d received patterns: exactly the 256 words are accepted, each decoded right; all 256 encoder masks right" % (M.NAME[c], n), comb_ok(c, "decoder", nl["decoder"]["cells"]) and comb_ok(c, "encoder", nl["encoder"]["cells"]), "%d patterns rejected" % (2 ** n - 256))
        S, _, _, _ = setup(c); v, order, full = S["decoder"]; h = evaluate(nl["decoder"]["cells"], order, v, full)[nl["decoder"]["nets"]["hit"][0]]
        bad = tot = 0
        for t in (1, 2, 3):
            for e in (sum(1 << i for i in Q) for Q in combinations(range(n), t)):
                for x in SPEC[c]: tot += 1; bad += h >> (x ^ e) & 1
        check("G2 %-6s gates, every 1/2/3-wire upset of every word is refused" % M.NAME[c], bad == 0, "%d silent / %d" % (bad, tot))
        L = depth(nl["decoder"], ("cap", "prev"), nl["decoder"]["nets"]["hit"]); T = [q[2] for q in nl["decoder"]["cells"] if q[0] == "seu_rise_delay"]
        need = P_MAXD * (L + 3)
        check("G3 %-6s T2 exceeds the worst close-and-recheck time" % M.NAME[c], len(T) == 2 and T[0] == T[1] > need, "checker depth %d gates; hold gate + latch + checker + lock&hit gate <= %d x %d = %d < T2 = %d" % (L, P_MAXD, L + 3, need, T[1]))
P_MAXD = 5

# ---------------------------------------------------------------- timed pulses
def cases(w, k=8): return [(b, P.order_of(o, w) if w != 4 else o, s) for b, o, s in P.CASES[:k]]
def retime(nl, t1, t2):
    """same receiver with other filter delays: quiet macro = T1, sure macro = T2"""
    d = nl["decoder"]; q = d["nets"]["quiet"][0]
    return dict(nl, decoder=dict(d, cells=[c[:2] + [t1 if outnet(c) == q else t2] if c[0] == "seu_rise_delay" else c for c in d["cells"]]))
def show(n):
    bad = n["pulse WRONG"] + n["pulse next-word"] + n["pulse WORD1"] + n["permanent WRONG"] + n["permanent next-word"] + n["permanent WORD1"]
    return "%d runs: corrupted %d, dropped %d, runt handshakes %d; %s" % (n["runs"], bad, n["pulse lost"] + n["permanent lost"], n["runt"], {k: v for k, v in sorted(n.items()) if k not in ("runs", "runt") and k[:4] != "net "})
def where(nl, n):
    bad = {k[4:]: v for k, v in n.items() if k[:4] == "net "}; out = Counter(); name = {}
    for k in ("cap", "prev", "tok", "sure", "quiet", "hit", "en", "hold", "lock"): name.update({str(b): k for b in nl["decoder"]["nets"].get(k, [])})
    name.update({str(b): "data_o" for b in nl["decoder"]["ports"]["data_o"]})
    for b, v in bad.items(): out[name.get(b, "other gates")] += v
    return "corrupting nets %d of %d, corruptions by net group %s" % (len(bad), len({outnet(c) for c in nl["decoder"]["cells"]}), dict(sorted(out.items())))
def clean(n): return n["runt"] == 0 and set(k for k, v in n.items() if v) <= {"runs", "pulse delivered", "permanent delivered", "permanent stopped"}

def sec_pulses(pool):
    W, S = P.WIDTHS, (3, 30, 100); R = []
    n15 = NL["15"]; nets = lambda nl: sorted({outnet(c) for c in nl["decoder"]["cells"]}, key=int)
    def add(tag, nl, sp, cs, kind, step, widths, target=None, limit=30000): R.append((tag, [(nl, sp, c, kind, step, widths, target, limit) for c in cs]))
    add("lwc", S2NL, S2SPEC, cases(4), "accept", 3, W)
    add("15a", n15, SPEC[15], cases(6), "accept", 3, W); add("16a", NL["16"], SPEC[16], cases(6), "accept", 3, W)
    add("14a", NL["14"], SPEC[14], cases(6, 4), "accept", 40, (3, 30, 0), None, 400000)
    add("lwcf", S2NL, S2SPEC, cases(4), "full", 17, W); add("15f", n15, SPEC[15], cases(6), "full", 17, W)
    for t in ((1, 1), (1, 100), (100, 1)): add("T%d,%d" % t, retime(n15, *t), SPEC[15], cases(6), "full", 17, (1, 3, 10, 30))
    for tag, nl, sp, w in (("lwcn", S2NL, S2SPEC, 4), ("15n", n15, SPEC[15], 6)):
        N = nets(nl)
        R.append((tag, [(nl, sp, c, "full", 41, S, N[i::8], 30000) for c in cases(w, 2) for i in range(8)]))
    flat = [(t, j) for t, js in R for j in js]; res = {}
    for (t, _), n in zip(flat, pool.imap(P.job, [j for _, j in flat], chunksize=1)): res.setdefault(t, Counter()).update(n)
    r = res["lwc"]
    check("P1 S2x8 x2 unhardened accept latch, silic0n#14 window: known failures reproduced", r["runs"] == 19872 and r["pulse lost"] + r["permanent lost"] == 248 and r["pulse next-word"] + r["permanent next-word"] == 3, show(r))
    for t, name in (("15a", "IQ15"), ("16a", "IQ16"), ("14a", "PSL14 (coarse grid)")): check("P2 %s hardened, same window" % name, clean(res[t]), show(res[t]))
    check("P3 S2x8 x2, whole word cycle", res["lwcf"]["runs"] > 0, show(res["lwcf"]))
    check("P4 IQ15 hardened, whole word cycle", clean(res["15f"]), show(res["15f"]))
    for t in ("T1,1", "T1,100", "T100,1"): check("P5 ablation, IQ15 with T1,T2 = %s" % t[1:], res[t]["runs"] > 0, show(res[t]))
    check("P6 pulses INSIDE the S2x8 x2 receiver, every net", res["lwcn"]["runs"] > 0, show(res["lwcn"]) + "; " + where(S2NL, res["lwcn"]))
    check("P7 LIMIT: pulses INSIDE the IQ15 receiver, every net (outside the wire guarantee)", res["15n"]["runs"] > 0, show(res["15n"]) + "; " + where(NL["15"], res["15n"]))

def double(a):
    """two equal pulses while word 2 lacks 2 transitions: smallest width that is accepted as another word"""
    width, off = a; T = SPEC[15]; b, c = next((b, c) for b in range(256) for c in range(256) if pc(T[b] ^ T[c]) == 4)
    on = [i for i in range(15) if T[b] >> i & 1]; late = [i for i in on if not T[c] >> i & 1]; add = [i for i in range(15) if (T[c] & ~T[b]) >> i & 1]
    o = tuple(on.index(i) for i in on if i not in late) + tuple(on.index(i) for i in late)
    k = P.Link(NL["15"], T, [0x3C, b, 0xA5], o, 21, skew=200); t = [t for q, v, t in P.pulse_run(NL["15"], T, [0x3C, b, 0xA5], o, 21, [], skew=200)[1] if q == "launch"][1]
    k.hit([(w, t + off, width) for w in add]); g, m = k.finish()
    return P.classify(g, m, [0x3C, b, 0xA5])[0]
def sec_double(pool):
    ws = list(range(20, 401, 5)); offs = (620, 640, 660); r = pool.map(double, [(w, o) for w in ws for o in offs]); by = {}
    for (w, _), x in zip([(w, o) for w in ws for o in offs], r): by.setdefault(w, set()).add(x)
    bad = [w for w in ws if by[w] - {"delivered"}]
    check("P8 LIMIT: two simultaneous pulses during partial arrival", bad and min(bad) > 100, "safe at every tested width below %d; first failing width %d > T1 = 100; outcomes there %s" % (min(bad), min(bad), sorted(by[min(bad)])))

# ---------------------------------------------------------------- mutants
SWAP = {"$_AND_": "$_OR_", "$_OR_": "$_AND_", "$_XOR_": "$_XNOR_", "$_NOT_": "WIRE", "$_DLATCH_N_": "$_DLATCH_P_", "$_DLATCH_PN0_": "$_DLATCH_NN0_",
        "$_DFF_PN0_": "$_DFF_NN0_", "$_DFF_NN0_": "$_DFF_PN0_", "seu_rise_delay": "fall_delay"}
class Fast(P.Link):
    """quickest sender the contract allows: next byte right after src_ack rises, req again one gate delay after src_ack falls (contract T3); ack monitored"""
    def __init__(s, *a, **k):
        s.viol = []; super().__init__(*a, **k); s.sim.hook[s.D["link_ack_o"][0]] = s.ack
    def ack(s, v):
        if s.sim.v["d%s" % s.tok]: s.viol.append("ack before the token fell")
    def drive(s, i, dt):
        on = [j for j in range(s.n) if s.spec[s.toks[i]] >> j & 1]
        for r, x in enumerate(s.order): s.ws[on[x]][4] = 5 + s.skew * r
        for b in range(8): s.sim.put(s.E["data_i"][b], s.toks[i] >> b & 1, dt)
    def send(s): s.drive(0, 40); s.sim.put(s.E["req_i"][0], 1, 400); s.st[0] = 1
    def launched(s, v):
        if v:
            s.st[1] += 1; s.mark.append(("launch", 1, s.sim.t - s.base)); s.sim.put(s.E["req_i"][0], 0, 460); s.sim.put("nxt", 1 - s.sim.v["nxt"], 30)
        elif s.st[0] < len(s.toks): s.st[0] += 1; s.sim.put(s.E["req_i"][0], 1, P_MAXD + 1)
    def nxt(s, v):
        if s.st[1] < len(s.toks): s.drive(s.st[1], 0)
@lru_cache(None)
def ctl_setup(code):
    n = M.N_OF[code]; d = NL[str(code)]["decoder"]; N = d["nets"]; S = setup(code)[0]["decoder"]; full = S[2]; v = dict(S[0]); k = dict(d["ports"])
    ctl = [N["tok"][0], N["quiet"][0], N["sure"][0], k["ready_i"][0], k["rst_n"][0]]
    order = plan(d["cells"], list(v) + ctl); tk = next(i for i, c in enumerate(d["cells"]) if outnet(c) == N["tok"][0])
    macro = next(c[1]["a"] for c in d["cells"] if c[0] == "seu_rise_delay" and outnet(c) == N["sure"][0])
    need = {macro, N["hold"][0], N["en"][0], k["valid_o"][0]} | {b for q, b in d["cells"][tk][1].items() if q not in OUT}; keep = []
    for i in reversed(order):                                    # only the cone of the control nets, checker outputs taken as given
        c = d["cells"][i]
        if outnet(c) in need and outnet(c) != N["hit"][0]: keep.append(i); need |= {b for q, b in c[1].items() if q not in OUT}
    v[N["hit"][0]] = setup(code)[1]
    return v, keep[::-1], full, ctl, tk, macro, full ^ 1
def ctl_ok(code, cells):
    """hold, en, valid_o, next token and the T2 input equal their defining equations for all 2^n toggle patterns x 2^5 control states"""
    v, order, full, ctl, tk, macro, busy = ctl_setup(code); d = NL[str(code)]["decoder"]; N = d["nets"]; H = v[N["hit"][0]]
    for s in range(32):
        tok, quiet, sure, ready, rst = b = [full * (s >> i & 1) for i in range(5)]; v2 = dict(v); v2.update(zip(ctl, b)); r = evaluate(cells, order, v2, full)
        t, p = cells[tk][0], cells[tk][1]; tn = r[p["A"]] & r[p["B"]] if t == "$_AND_" else r[p["A"]] | r[p["B"]]
        lock = rst & quiet
        if (r[N["hold"][0]], r[N["en"][0]], r[d["ports"]["valid_o"][0]], r[macro], tn) != (lock | tok, tok & busy, sure & (full ^ tok), lock & H, rst & (sure & ready | tok & (busy | ready | lock | sure))): return False
    return True
def enc_ok(code, nl):
    """sender alone: all wires of the word toggle while src_ack is high, before req falls; nothing moves when req falls"""
    e = nl["encoder"]; s = M.Sim(); s.init = []; E = M.inst(s, e, "e", M.lcg(5)); last = 0
    for c in s.init: s.evalc(c, False)
    s.run(400000); s.put(E["rst_n"][0], 1); s.run(400000); get = lambda: sum(s.v[x] << i for i, x in enumerate(E["wire_o"]))
    for k, b in enumerate(tokens(code)):
        for i, x in enumerate(E["data_i"]): s.put(x, b >> i & 1)
        s.put(E["req_i"][0], 1, 300); s.run(400000); last ^= SPEC[code][b]
        if get() != last or not s.v[E["src_ack_o"][0]]: return False
        s.put(E["req_i"][0], 0); s.run(400000)
        if get() != last or s.v[E["src_ack_o"][0]]: return False
        s.put(E["link_ack_i"][0], ~k & 1); s.run(400000)
    return True
@lru_cache(None)
def tokens(code):
    """six fixed bytes, then bytes until every wire has toggled at least twice"""
    T = SPEC[code]; t = [0x3C, 0x91, 0xFF, 0x00, 0xA5, 0x5C]; n = M.N_OF[code]; cnt = lambda: [sum(T[b] >> i & 1 for b in t) for i in range(n)]
    while min(cnt()) < 2: w = [max(0, 2 - x) for x in cnt()]; t.append(max(range(256), key=lambda b: (sum(w[i] for i in range(n) if T[b] >> i & 1), -b)))
    return tuple(t)
def link_ok(code, nl):
    sp, w = SPEC[code], M.W_OF[code]; toks = list(tokens(code)); exp = list(enumerate(toks, 1)); tok = NL[str(code)]["decoder"]["nets"]["tok"][0]
    T = [c[2] for c in NL[str(code)]["decoder"]["cells"] if c[0] == "seu_rise_delay"][0]
    try:
        if not enc_ok(code, nl): return False
        for seed, ackd, skew in ((31, 200, 60), (32, 1, 0), (33, 900, 7), (34, 40, 0)):
            o = P.order_of(P.CASES[seed % 8][1], w)
            k = P.Link(nl, sp, toks, o, seed, skew, None, 400000, ackd); h = []
            k.sim.hook["d%s" % NL[str(code)]["decoder"]["nets"]["hit"][0]] = lambda v, k=k, h=h: h.append((v, k.sim.t - k.base)); g, m = k.finish()
            for q, u, t in m:                                    # delay contract: hit is high for T1 before lock, lock for T2 before valid_o
                if u and q == "lock" and t - max([x for y, x in h if y and x < t] or [t]) < T: return False
                if u and q == "valid" and t - max([x for p, y, x in m if p == "lock" and y and x < t] or [t]) < T: return False
            if g != exp or P.classify(g[:3], m, toks[:3])[1] or m[-1][0] == "runt": return False
            Fast.tok = tok; k = Fast.__new__(Fast); k.init_fast(nl, sp, toks, o, seed, skew, None, 400000, ackd); g, m = k.finish()
            if g != exp or k.viol or m[-1][0] == "runt": return False
            for q in (k,):                                       # reset in the middle of nothing: all link state returns to 0
                for r in (q.E, q.D): q.sim.put(r["rst_n"][0], 0)
                q.viol = []; q.sim.hook.clear(); q.sim.ev = 0; q.sim.run(400000)
                if any(q.sim.v[x] for x in q.E["wire_o"] + q.D["link_ack_o"] + q.D["valid_o"] + q.E["src_ack_o"]): return False
    except RuntimeError: return False
    return True
def _init_fast(s, *a): Fast.__init__(s, *a); s.sim.v["nxt"] = 0; s.sim.hook["nxt"] = s.nxt
Fast.init_fast = _init_fast

def pulse_ok(code, nl):
    try: return clean(sum((P.job((nl, SPEC[code], c, "full", 23, (3, 30, 100), None, 400000)) for c in cases(6, 1)), Counter()))
    except (RuntimeError, IndexError): return False
def mutant(a):
    code, side, i = a; nl = NL[str(code)]; cells = list(nl[side]["cells"]); cells[i] = [SWAP[cells[i][0]]] + cells[i][1:]
    if cells[i][0] in ("$_AND_", "$_OR_", "$_XNOR_", "WIRE") and not comb_ok(code, side, cells): return "exhaustive"
    if side == "decoder" and cells[i][0] in ("$_AND_", "$_OR_", "$_XNOR_", "WIRE") and not ctl_ok(code, cells): return "exhaustive"
    m = dict(nl, **{side: dict(nl[side], cells=cells)})
    if not link_ok(code, m): return "link"
    return "pulse" if not pulse_ok(code, m) else "ALIVE"
def sec_mutants(pool):
    for c in MAIN: check("M0 %s unmutated design passes every kill test" % M.NAME[c], link_ok(c, NL[str(c)]) and ctl_ok(c, NL[str(c)]["decoder"]["cells"]) and (c == 14 or pulse_ok(c, NL[str(c)])))
    jobs = [(c, s, i) for c in MAIN for s in ("encoder", "decoder") for i in range(len(NL[str(c)][s]["cells"]))]
    res = pool.map(mutant, jobs, chunksize=4)
    for c in MAIN:
        r = Counter(x for j, x in zip(jobs, res) if j[0] == c); live = [(j[1], j[2], NL[str(c)][j[1]]["cells"][j[2]]) for j, x in zip(jobs, res) if j[0] == c and x == "ALIVE"]
        n = sum(r.values()); check("M1 %-6s one gate swap per cell" % M.NAME[c], n == sum(len(NL[str(c)][s]["cells"]) for s in ("encoder", "decoder")), "%d/%d killed %s; survivors %s" % (n - len(live), n, dict(sorted(r.items())), live))

def main():
    a = sys.argv[1:]; jobs = os.cpu_count() or 1
    if a[:1] == ["--jobs"] and len(a) == 2: jobs = int(a[1]); a = []
    if a: raise SystemExit(__doc__)
    with mp.get_context("fork").Pool(jobs) as pool:
        sec_bounds(); sec_codes(); sec_gates(); sec_pulses(pool); sec_double(pool); sec_mutants(pool)
    for f in ("seu_d4_netlist.json", "s2x8_baseline_netlist.json"):
        with open(os.path.join(HERE, f), "rb") as g: print("%s  %s" % (hashlib.sha256(g.read()).hexdigest(), f))
    print("\nALL CHECKS PASSED")

if __name__ == "__main__":
    main()
