import os
p=os.environ['S']+'/verify_async_vlsi_interconnect.py';s=open(p).read()
def R(a,b,n=1):
    global s
    if s.count(a)!=n: raise SystemExit("count %d for: %s"%(s.count(a),a[:90]))
    s=s.replace(a,b)
R('''        elif t == "$_DLATCH_P_":
''','''        elif t == "$_DLATCH_N_":
            if not v[p["E"]]: s.put(p["Q"], v[p["D"]], d)
        elif t == "$_DLATCH_P_":
''')
# ---- D1
R('''    check("EXACT", "S3 strobe amortisation: 1-of-4 wins energy iff K<4, ties at 8 bits, loses beyond",
          all((K < F(3, 4) * K + 1) == (K < 4) and (K == F(3, 4) * K + 1) == (K == 4) for K in range(1, 200)))
''','''    check("EXACT", "S3 strobe amortisation of ONE code pair: replicated 1-of-4 beats 3-wire LWC + one strobe iff K<4, ties at 8 bits, loses beyond",
          all((K < F(3, 4) * K + 1) == (K < 4) and (K == F(3, 4) * K + 1) == (K == 4) for K in range(1, 200)))

def sparse_words(n, m): return comb(n - m + 1, m)              # m-subsets of n wires, no two adjacent

def lightest_mean(n, M):
    """mean weight of the M lightest independent masks on n wires, from counts"""
    left = M; w = 0
    for m in range((n + 1) // 2 + 1):
        k = min(left, sparse_words(n, m)); left -= k; w += k * m
        if not left: return F(w, M)
    return None

def sec_shared():
    head("5b. One strobe shared by a 16-bit word: DI vs the best strobed mask code on the same tracks, D<=1+2L")
    check("EXACT", "S4 count formula = enumeration", all(lightest_mean(n, M) == mean(map(pc, lightest(indep(n), M))) for n, M in ((6, 16), (12, 256), (13, 200))))
    M = 1 << 16
    # tracks: n DI wires + boundary shield = (n-2) data wires + shield + strobe + boundary shield
    for nm, al, cap, n in (("2ph 1-of-16 x4 shielded", 4, 16**4, 4 * 16 + 3), ("2ph 6-of-27 sparse", 6, sparse_words(27, 6), 27)):
        sy = 1 + lightest_mean(n - 2, M)
        check("EXACT", "S5 16 bits, W=%d: %s beats every state-independent strobed code even though the strobe is shared by two byte lanes" % (n + 1, nm), cap >= M and al < sy, "alpha %d < %s (about %d/100)" % (al, sy, round(100 * sy)))
    rows = {}
    for b in (8, 16, 24, 32, 64):
        M = 1 << b; win = []; lose = []
        for n in range(b, 8 * b + 1):
            m = next((m for m in range(1, (n + 1) // 2 + 1) if sparse_words(n, m) >= M), None)
            if m is None: continue
            sy = lightest_mean(n - 2, M); (win if sy is None or m < sy + 1 else lose).append(n)
        rows[b] = (len(win), lose)
        print("      b=%d: constant-weight sparse DI wins at %d of %d wire counts up to n=%d; loses at n=%s" % (b, len(win), len(win) + len(lose), 8 * b, lose))
    check("EXACT", "S6 so sharing a strobe does not by itself decide the winner: DI words as wide as the strobe domain still win at most wire counts", all(w > 10 * len(l) for w, l in rows.values()))
''')
R('''    check("EXACT", "X10 the X9 win dies when one strobe serves >= %d such 8-bit lanes" % L, L == 2,''','''    check("EXACT", "X10 the X9 win of an 8-bit code REPLICATED per lane dies when one strobe serves >= %d such lanes (a wider DI word can win it back, S5)" % L, L == 2,''')
# ---- B5
R('''    n = 4; mis = sum(any(q != o for q in permutations(range(n))) for o in permutations(range(n)))
    check("NEGCTL", "B5 phase-order is not DI: every symbol becomes another symbol under some wire skew", mis == 24)
''','''    n = 4
    def arrive(o, late, by):                                     # wire o[r] is launched in slot r; wire `late` is delayed by `by` slots
        return tuple(w for _, w in sorted((r + (by if w == late else 0), w) for r, w in enumerate(o)))
    def misread(by): return sum(arrive(o, w, by) != o for o in permutations(range(n)) for w in range(n))
    r = {str(by): misread(by) for by in (F(0), F(1, 2), F(3, 2))}
    check("NEGCTL", "B5 phase-order is not DI: delaying one wire is harmless below one slot, and at 3/2 slots misreads all but the last-launched wire", r == {"0": 0, "1/2": 0, "3/2": 72}, "misread of 96: %s" % r)
''')
# ---- E4 / E5
a=s.index('    T = [0b001011, 0b010101');b=s.index('# ================================================================ 11.')
s=s[:a]+'''    T = [0b001011, 0b010101, 0b100110, 0b111000]
    def constant_weight(S): return len(set(map(pc, S))) == 1
    def distance(S): return min(pc(a ^ b) for a, b in combinations(S, 2))
    check("EXACT", "E4 constant-weight distance-4 code (3-of-6, 4 words, 2 bits) has ZERO false-token exposure", constant_weight(T) and distance(T) == 4 and set_exposure(T, 6) == 0)
    mixed = [0b0111, 0b1000]
    check("NEGCTL", "E4a distance 4 alone is NOT enough: the antichain {0111, 1000} has mixed weight", antichain(mixed) and distance(mixed) == 4 and not constant_weight(mixed) and set_exposure(mixed, 4) == F(1, 5), "exposure %s" % set_exposure(mixed, 4))
    n = bad = 0
    for s, t in combinations(range(1, 64), 2):
        if s & t in (s, t): continue
        n += 1; bad += (set_exposure([s, t], 6) == 0) != (min(pc(s & ~t), pc(t & ~s)) >= 2)
    check("EXACT", "E4b exact condition: exposure is 0 iff every ordered pair of words has |t minus s| >= 2 (all antichain pairs on 6 wires; exposure is decided pair by pair)", bad == 0, "%d pairs" % n)
    n = bad = 0
    for s, t in combinations(range(1 << 10), 2):
        if pc(s) == pc(t): n += 1; bad += (pc(s ^ t) >= 4) != (min(pc(s & ~t), pc(t & ~s)) >= 2)
    check("EXACT", "E4c with constant weight that condition IS distance >= 4 (all equal-weight pairs on 10 wires)", bad == 0, "%d pairs" % n)
    two = [spec16(d) for d in range(256)]
    check("EXACT", "E4d S2x8 x2 is constant-weight: all 256 words toggle exactly 2 wires in each lane, so all 65536 word-to-word transitions do", all(pc(w & 255) == pc(w >> 8) == 2 for w in two) and len(set(two)) == 256)
    check("EXACT", "E4e S2x8 has distance 2, so it is outside E4; sparse-14 mixes weights, so distance says nothing by itself", distance(list(S2X8.values())) == 2 and sorted(set(map(pc, SPARSE8["S"]))) == [3, 4],
          "exposures: S2x8 %s, sparse-14 %s" % (e, set_exposure(SPARSE8["S"], 14)))
    def idle(S, n): return F(sum((1 << j) in set(S) for j in range(n)), n)
    check("NEGCTL", "E5 NRZ detects no flip; an upset on an IDLE link is a legal token for every one-hot word and for no S2x8 word", det(range(16), range(4)) == 0 and (idle([1, 2, 4, 8], 4), idle(S2X8.values(), 8)) == (1, 0))

'''+s[b:]
# ---- K4
R('''    check("EXACT", "K4 wire-only win over NRZ-8 needs data activity > 5/8 per bit", all((8 * F(p, 64) > 5) == (F(p, 64) > F(5, 8)) for p in range(65)))
''','''    tot = [[0, 0] for _ in range(9)]                             # NRZ-8 energy summed over all states, by mask weight
    for m in range(256):
        for v in range(256):
            a, b = ab(m & ~v, m & v, 8); tot[pc(m)][0] += a; tot[pc(m)][1] += b
    def nrz(p): return tuple(sum(p**w * (1 - p)**(8 - w) * tot[w][i] for w in range(9)) / 256 for i in (0, 1))
    w = {pc(spec16(d)) + 1 for d in range(256)}                   # S2x8 x2 + ack: the same for every byte, because the weight is constant
    al = w.pop(); th = F(al, 8); di = (al, 2 * al)
    check("EXACT", "K4 wire-only: S2x8 x2 + ack ties NRZ-8 at data activity 5/8 per bit, wins above and loses below (NRZ-8 energy summed over all masks and states)",
          not w and th == F(5, 8) and nrz(th) == di and all((nrz(F(p, 64))[i] > di[i]) == (p > 40) for p in range(65) for i in (0, 1)))
''')
# ---- R3, N3
R('''        else: bad += ill != 1
    check("EXACT", "R3 decoder netlist on all 256 received lane patterns: 16 words decode, 9 partials wait, 231 illegal flagged", bad == 0)''','''        else: bad += (val, ill) != (0, 1)
    check("EXACT", "R3 decoder netlist on all 256 received lane patterns: 16 words decode, 9 partials wait, 231 illegal are flagged AND refused (valid_o=0)", bad == 0)''')
a=s.index('    # OR-based (eager) completion');b=s.index('    # two unacknowledged tokens')
s=s[:a]+'''    # OR-based (eager) completion, first in the decode equations, then in the gates
    def raw(m):                                                  # data equations of s2x8_lane_rx on any received set
        b = [m >> i & 1 for i in range(8)]
        return (b[2] | b[3]) << 3 | (b[1] | b[3] | b[0] & b[2]) << 2 | (b[6] | b[7]) << 1 | (b[5] | b[7])
    def first(d, o, fires):
        got = 0
        for j in o:
            got |= 1 << j
            if fires(got): return got
    both = lambda m: bool(m & 15 and m >> 4 or m & 5 == 5); any1 = lambda m: m != 0
    n = {}
    for nm, rule in (("C", both), ("OR", any1)):
        g = [(d, first(d, o, rule)) for d in range(16) for o in permutations([j for j in range(8) if S2X8[d] >> j & 1])]
        n[nm] = (sum(m != S2X8[d] for d, m in g), sum(raw(m) != d for d, m in g))
    check("NEGCTL", "N3 (early, wrong nibble) of 32 arrival orders: C-element completion vs OR completion with unchecked data", n == {"C": (0, 0), "OR": (32, 25)}, n)
    eager = json.loads(json.dumps(nl)); nets = eager["decoder"]["nets"]
    for k in (0, 1):
        for y, a, b in (("c_ab", nets["g_lane[%d].u_rx.any_a" % k][0], nets["g_lane[%d].u_rx.any_b" % k][0]), ("c_x", "0", "0")):
            y = nets["g_lane[%d].u_rx.%s" % (k, y)][0]
            for c in eager["decoder"]["cells"]:
                if c[1].get("Y") == y: c[0], c[1] = "$_OR_", {"A": a, "B": b, "Y": y}
    got, ill, _ = link(eager, toks[:64], od[:64], 11)
    check("NEGCTL", "N3a the same swap in the decoder gates: the legality check refuses the partial word, so the link stops at word 0 instead of lying", got == [] and link(nl, toks[:64], od[:64], 11)[0] == toks[:64])
'''+s[b:]
R("sec_physics(); sec_trace(); sec_impossible(); sec_di(); sec_strobe(); sec_xtalk()","sec_physics(); sec_trace(); sec_impossible(); sec_di(); sec_strobe(); sec_shared(); sec_xtalk()")
open(p,'w').write(s)
