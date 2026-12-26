#!/usr/bin/env python3
"""Round 2 verifier: EIM-1 visual artifacts read as hardware timing. CPU only; numpy + stdlib; no bare asserts.
Reads ../artifacts only. Writes schedules_159.csv beside itself. Run with -I -B, -I -O -B, -I -B -W error."""
import collections, csv, glob, itertools, json, math, os, re, struct, sys, zlib
from fractions import Fraction as Fr
os.environ["CUDA_VISIBLE_DEVICES"] = ""
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__)); ART = os.path.join(os.path.dirname(HERE), "artifacts")
COUNT = [0]
def ck(tag, ok, note=""):
    if not bool(ok):
        print("FAIL", tag, note); sys.exit(1)
    COUNT[0] += 1; print("ok ", tag, ("| " + str(note)) if note != "" else "")
def say(*a): print("   ", *a)
def sec(t): print("\n## " + t)
def text(p):
    with open(os.path.join(ART, p), encoding="utf8") as f: return f.read()
def ceil(a, b): return -(-a // b)

DOC = json.loads(text("bronze_dial_full.json")); PG, ND = DOC["pages"], DOC["plots"]
PROGS = [("A", 1, 0), ("AB", 2, 0), ("ABCD", 4, 0), ("story.AB", 2, 1), ("story.ABCD", 4, 1)]

# ---------------------------------------------------------------- machine
def program(N, B, grouped):
    """list of (tile, dir, buffer), dir 0=in 1=out"""
    if not grouped: return [(i, d, i % B) for i in range(N) for d in (0, 1)]
    return [(i, d, i % B) for g in range(0, N, B) for d in (0, 1) for i in range(g, min(N, g + B))]
def schedules(w):
    stack = [((), 0)]; out = []
    while stack:
        c, k = stack.pop()
        if k == len(w): out.append(c); continue
        used = set()
        for j in range(k, len(w)):
            if w[j][2] in used: break
            used.add(w[j][2]); stack.append((c + (j + 1 - k,), j + 1))
    return out
def times(w, c):
    t = {}; k = 0
    for b, d in enumerate(c):
        for i, dr, _ in w[k:k + d]: t[i, dr] = b
        k += d
    return t
def greedy(w, Pr=99, Pw=99, P=99):
    """maximal in-order packing under port caps -> rhythm"""
    k = 0; out = []
    while k < len(w):
        used = set(); n = [0, 0]; k0 = k
        while k < len(w) and w[k][2] not in used and n[w[k][1]] < (Pr, Pw)[w[k][1]] and sum(n) < P:
            used.add(w[k][2]); n[w[k][1]] += 1; k += 1
        out.append(k - k0)
    return tuple(out)
def area(c):
    n = sum(c); r = [Fr(6)]
    for d in c: r.append(r[-1] - Fr(5 * d, n))
    return sum(x * x + x * y + y * y for x, y in zip(r, r[1:])) / 24
def backlog(c):
    rho = [sum(c)]
    for d in c: rho.append(rho[-1] - d)
    z = list(zip(rho, rho[1:])); return sum(Fr(x + y, 2) for x, y in z), sum(Fr(x * x + x * y + y * y, 3) for x, y in z)

sec("A. The machine, in the artifact's own words, and all 159 schedules")
first, imagine, cnt = (" ".join(x if isinstance(x, str) else x["text"] for p in PG[k]["prose"] for x in p).replace("\n", " ") for k in ("first", "imagine", "count"))
ck("A1 text specifies: copy kernel, one-tile buffers, unit transfers, in-order issue, head-of-line blocking",
   all(s in first for s in ("To copy four pieces of memory", "Each buffer can hold just one tile", "into another part of memory")) and
   all(s in imagine for s in ("takes exactly one beat", "in the order they’re written", "you can’t ask for any of the ones after that either")) and
   "nothing to stop them but the order on the page" in cnt)
rows = []; ok_keys = True; path_ok = True; greedy_paths = collections.Counter()
for name, B, gr in PROGS:
    w = program(4, B, gr); S = schedules(w)
    have = {k for k in PG if re.fullmatch(re.escape(name) + "[aw]*r", k)}
    ok_keys &= have == {name + "".join("a" * d + "w" for d in c) + "r" for c in S}
    for c in sorted(S, key=lambda c: (len(c), c)):
        t = times(w, c); T = len(c); H = sum(t[i, 1] - t[i, 0] - 1 for i in range(4))
        live = [sum(t[i, 0] <= b <= t[i, 1] for i in range(4)) for b in range(T)]
        rw = " ".join("R" * sum(t[i, 0] == b for i in range(4)) + "W" * sum(t[i, 1] == b for i in range(4)) for b in range(T))
        W1, W2 = backlog(c); key = name; ab = wb = 0
        for ch in "".join("a" * d + "w" for d in c):          # walk the real pages; the last page is the exit, not a choice
            to = {x["label"]: x["to"] for x in PG[key]["choices"]}; ab += to["Ask"] is None; wb += to["Wait"] is None; key += ch
        k = 0; vol = 0
        for d in c[:-1]: k += d; vol += w[k][2] not in {x[2] for x in w[k - d:k]}
        path_ok &= wb == T and wb - ab == vol; greedy_paths[name] += vol == 0
        rows.append(dict(program=name, rhythm="".join(map(str, c)), T=T, B=B, H=H, peak_live=max(live), peak_ports=max(c), rw_trace=rw,
                         buffer_beats=B * T, S_in=sum(t[i, 0] for i in range(4)), S_out=sum(t[i, 1] for i in range(4)), W1=W1, W2=W2, A_over_pi=area(c),
                         ask_blocked=ab, wait_blocked=wb, voluntary_waits=vol, live_sum=sum(live), c=c, t=t))
ck("A2 159 rhythm pages = generated schedules, page for page", ok_keys and len(rows) == 159)
cols = ["program", "rhythm", "T", "B", "H", "peak_live", "peak_ports", "rw_trace", "buffer_beats", "S_in", "S_out", "W1", "W2", "A_over_pi", "ask_blocked", "wait_blocked", "voluntary_waits"]
with open(os.path.join(HERE, "schedules_159.csv"), "w", encoding="utf8", newline="") as f:
    cw = csv.writer(f, lineterminator="\n"); cw.writerow(cols); cw.writerows([[r[k] for k in cols] for r in rows])
say("program      n   T range  H range  peak live  A/pi range           best (T,H,A/pi)")
for name, B, gr in PROGS:
    R = [r for r in rows if r["program"] == name]; g = "".join(map(str, greedy(program(4, B, gr)))); b = next(r for r in R if r["rhythm"] == g); rg = lambda k: f"{min(r[k] for r in R)}..{max(r[k] for r in R)}"
    say(f"{name:<11}{len(R):>4}   {rg('T'):<8} {rg('H'):<8} {rg('peak_live'):<9}  {rg('A_over_pi'):<20} {g}: ({b['T']}, {b['H']}, {b['A_over_pi']})")
ck("A3 PARETO: in each program one schedule, the greedy one, minimises T, H, W1, W2 and A/pi at once",
   all(all(b[k] == min(r[k] for r in rows if r["program"] == nm) for k in ("T", "H", "W1", "W2", "A_over_pi")) for nm, B, gr in PROGS for b in [next(r for r in rows if r["program"] == nm and r["c"] == greedy(program(4, B, gr)))]))
ck("A4 B*T >= 2N always; equality only for the greedy play of A, story.AB, story.ABCD",
   all(r["buffer_beats"] >= 8 for r in rows) and [(r["program"], r["rhythm"]) for r in rows if r["buffer_beats"] == 8] == [("A", "1" * 8), ("story.AB", "2222"), ("story.ABCD", "44")])

sec("B. H (buffer residency) and A/pi (backlog) are orthogonal readouts")
ck("B1 S_in+S_out = W1-N, S_out-S_in = H+N  (A/pi sees the sum, buffers pay the difference)", all(r["S_in"] + r["S_out"] == r["W1"] - 4 and r["S_out"] - r["S_in"] == r["H"] + 4 for r in rows))
ck("B2 A/pi = T/8 + (5/32) W1 + (25/512) W2, W1 = int(rho dt), W2 = int(rho^2 dt), rho = transfers left", all(r["A_over_pi"] == Fr(r["T"], 8) + Fr(5, 32) * r["W1"] + Fr(25, 512) * r["W2"] for r in rows))
ck("B3 Little: sum of live tiles over beats = H + 2N = buffer-beats actually used", all(r["live_sum"] == r["H"] + 8 for r in rows))
ck("B4 PARITY: H = sum(j*d_j) - N (mod 2), so a rhythm fixes H mod 2", all((r["H"] - sum(j * d for j, d in enumerate(r["c"])) + 4) % 2 == 0 for r in rows))
two = {r["rhythm"]: r for r in rows if r["program"] == "story.AB"}; four = {r["rhythm"]: r for r in rows if r["program"] == "story.ABCD"}; dH = {}
def cuts(c): return set(itertools.accumulate(c[:-1]))
for k in two: dH[k] = four[k]["H"] - two[k]["H"]
ck("B5 same rhythm, 4 buffers minus 2 buffers: dH = 2[3 in C]+4[4 in C]+2[5 in C], always >= 4 on all 34", all(dH[k] == 2 * (3 in cuts(two[k]["c"])) + 4 * (4 in cuts(two[k]["c"])) + 2 * (5 in cuts(two[k]["c"])) for k in two) and min(dH.values()) == 4, dict(sorted(collections.Counter(dH.values()).items())))
say("2222 on 2 buffers:", two["2222"]["rw_trace"], " H =", two["2222"]["H"], "| on 4 buffers:", four["2222"]["rw_trace"], " H =", four["2222"]["H"])
byrw = collections.defaultdict(set); bycount = collections.defaultdict(set)
for r in rows: byrw[r["rw_trace"]].add(r["H"]); bycount[r["rhythm"]].add(r["H"])
ck("B6 H is hidden only from a direction-blind probe: the R/W trace fixes H, the count rhythm does not", all(len(v) == 1 for v in byrw.values()) and sum(len(v) > 1 for v in bycount.values()) == 34)
def comps(n, m):
    if n == 0: yield (); return
    for d in range(1, min(n, m) + 1):
        for r in comps(n - d, m): yield (d,) + r
inj = {}
for n in range(4, 13):
    g = collections.defaultdict(list)
    for c in comps(n, 4): g[area(c)].append(c)
    inj[n] = (sum(map(len, g.values())), len(g), sum(1 for v in g.values() if len(v) > 1 and not (len(v) == 2 and v[0] == v[1][::-1])))
ck("B7 A/pi separates 106 of 108 at n=8; the 2 collisions are reversals with W1 = 4T", inj[8] == (108, 106, 0) and all(area(c) == area(c[::-1]) == a and backlog(c)[0] == 4 * len(c) for c, a in (((2, 1, 4, 1), Fr(11383, 1536)), ((1, 3, 1, 1, 2), Fr(6905, 768)))))
ck("B8 A/pi(v) - A/pi(rev v) = (35/32)(W1-4T) for all 108", all(area(c) - area(c[::-1]) == Fr(35, 32) * (backlog(c)[0] - 4 * len(c)) for c in comps(8, 4)))
ck("B9 FALSIFIED as a law: A/pi is not injective up to reversal beyond n=8", inj[9][2] == 4 and all(inj[n][2] == 0 for n in range(4, 9)) and area((1, 1, 3, 1, 1, 2)) == area((1, 2, 1, 1, 3, 1)), "n:(schedules, values, non-reversal clashes) " + str(inj))
def corr(x, y): x, y = np.array(x, float), np.array(y, float); return float(np.corrcoef(x, y)[0, 1])
R4 = [r for r in rows if r["program"] == "story.ABCD"]; fx = [corr([r["A_over_pi"] for r in q], [r["H"] for r in q]) for T in range(3, 8) for q in [[r for r in R4 if r["T"] == T]]]
ck("B10 FALSIFIED: A/pi is not register-lifetime energy (at fixed T it is nearly uncorrelated with H)", max(map(abs, fx)) < .16, f"story.ABCD corr(A,H) at T=3..7: {[round(x, 3) for x in fx]}; corr(A,W1) = {corr([r['A_over_pi'] for r in R4], [r['W1'] for r in R4]):.3f}")

sec("C. Ask/Wait duality is a bubble-counting law on the choice tree")
wt = [k for k in PG if PG[k]["title"] == "Waiting"]; nul = collections.Counter(c["label"] for k in wt for c in PG[k]["choices"] if c["to"] is None)
ck("C1 artifact: blocked Ask = blocked Wait = 224 over 602 waiting pages", dict(nul) == {"Ask": 224, "Wait": 224} and len(wt) == 602)
ck("C2 on one run they are NOT equal: blocked Wait = T, and blocked Wait - blocked Ask = voluntary early waits", path_ok)
ck("C3 that slack is 0 for exactly one play per program, the greedy one", all(greedy_paths[n] == 1 for n, _, _ in PROGS))
def tree(w, L, Pr=99, Pw=99, cap=10 ** 9):
    """all Ask/Wait histories with transfer latency L; an empty Wait is legal only if Ask is blocked. returns blocked counts, bubbles"""
    st = [(0, 0, (), 0, 0, 0)]; blA = blW = bub = n = 0
    while st:
        k, t, busy, nr, nw, nb = st.pop()
        if k == len(w) and nb == 0: continue                     # finished history
        n += 1; ask = False
        if k < len(w):
            i, d, b = w[k]; ask = all(not (x == b and u > t) for x, u in busy) and (nr < Pr if d == 0 else nw < Pw)
        wait = nb > 0 or not ask; blA += not ask; blW += not wait; bub += nb == 0 and wait
        if ask: st.append((k + 1, t, tuple(z for z in busy if z[1] > t) + ((w[k][2], t + L),), nr + (w[k][1] == 0), nw + (w[k][1] == 1), nb + 1))
        if wait: st.append((k, t + 1, busy, 0, 0, 0))
    return n, blA, blW, bub
res = [(N, B, g, L, pr, tree(program(N, B, g), L, pr, pr)) for N in (1, 2, 3, 4) for B in (1, 2, 3, 4) for g in (0, 1) for L in (1, 2, 3) for pr in (1, 2, 99)]
ck("C4 LAW: #blocked Ask - #blocked Wait = #bubbles (legal empty waits), for every (N,B,L,ports) tried", all(r[5][1] - r[5][2] == r[5][3] for r in res), f"{len(res)} machines; e.g. story N=4 B=4 L=2: (states, blkAsk, blkWait, bubbles) = {tree(program(4, 4, 1), 2)}")
nob = [r[:5] for r in res if r[5][3] == 0 and r[3] > 1]
ck("C5 L=1 never has bubbles; with free ports L>=2 always has some; with capped ports latency can be hidden completely", all(r[5][3] == 0 for r in res if r[3] == 1) and all(r[4] < 99 and r[2] == 1 for r in nob) and len(nob) > 0, f"bubble-free with L>=2 (N,B,grouped,L,ports each way): {nob}")

sec("D. Order against buffers: closed forms with read latency a, write latency b")
def ev_first(N, B, a, b):
    I, O = [], []
    for i in range(N):
        s = O[-1] if O else 0
        if i >= B: s = max(s, O[i - B] + b)
        I.append(s); O.append(s + a)
    return O[-1] + b
def ev_story(N, B, a, b):
    head = 0; free = [0] * B; end = 0; arr = {}
    for i, d, u in program(N, B, 1):
        head = max(head, free[u] if d == 0 else arr[u])
        if d == 0: arr[u] = head + a
        else: free[u] = head + b; end = max(end, head + b)
    return end
grid = [(N, B, a, b) for N in range(1, 17) for B in range(1, 9) for a in range(1, 7) for b in range(1, 9)]
def Tf(N, B, a, b): return max(N * a + b, ceil(N, B) * (a + b) + ((N - 1) % B) * a)
def Ts(N, B, a, b): return ceil(N, B) * (a + b)
ck("D1 T_first = max(N a + b, ceil(N/B)(a+b) + ((N-1) mod B) a)", all(ev_first(*g) == Tf(*g) for g in grid), f"{len(grid)} cases")
ck("D2 T_story = ceil(N/B)(a+b), which meets the pigeonhole lower bound for any order", all(ev_story(*g) == Ts(*g) for g in grid))
ck("D3 more buffers never help the first order iff ceil(N/B)=1 or B >= B_c = 1 + b/a", all((Tf(N, B, a, b) == N * a + b) == (N <= B or (B - 1) * a >= b) for N, B, a, b in grid))
ck("D4 reordering at B strictly wins iff (N-1) mod B != 0 or (N > B and B > 1 + b/a)", all((Ts(N, B, a, b) < Tf(N, B, a, b)) == ((N - 1) % B != 0 or (N > B and (B - 1) * a > b)) for N, B, a, b in grid))
ck("D5 reorder at B strictly beats ANY buffer count in the first order iff ceil(N/B)(a+b) < N a + b; for a=b, N>=2, B>=2: always except B=2 with N odd", all((Ts(N, B, a, b) < min(Tf(N, k, a, b) for k in range(1, 40))) == (Ts(N, B, a, b) < N * a + b) for N, B, a, b in grid if a < 4 and b < 5) and all((2 * ceil(N, B) < N + 1) == (not (B == 2 and N % 2)) for N in range(2, 200) for B in range(2, 20)))
tal = collections.Counter()
for N, B, a, b in grid:
    if N > 1 and B > 1 and B <= 4: x, y = Ts(N, B, a, b), Tf(N, 2 * B, a, b); tal["reorder better" if x < y else "tie" if x == y else "doubling better"] += 1
say("reorder at B vs first order at 2B, B=2..4, N=2..16, a=1..6, b=1..8:", dict(sorted(tal.items())))
ck("D6 doubling SRAM does beat reordering in a real region (slow writes)", tal["doubling better"] > 0 and Tf(16, 4, 1, 8) < Ts(16, 2, 1, 8), f"N=16,B=2,a=1,b=8: reorder {Ts(16, 2, 1, 8)} vs doubled first {Tf(16, 4, 1, 8)}; both {Ts(16, 4, 1, 8)}")
def ev_width1(w, L):
    t = -1; busy = {}
    for _, _, u in w: t = max(t + 1, busy.get(u, 0)); busy[u] = t + L
    return t + L
ck("D7 one issue per cycle, latency L: first = (N-1)(L+1)+2L (B>=2); story = (2N/B-1)max(B,L)+B-1+L (B|N); B=L meets the bound 2N-1+L", all(ev_width1(program(N, B, 0), L) == (N - 1) * (L + 1) + 2 * L for N in range(1, 25) for B in range(2, 9) for L in range(1, 9)) and all(ev_width1(program(m * B, B, 1), L) == (2 * m - 1) * max(B, L) + B - 1 + L for m in range(1, 6) for B in range(1, 17) for L in range(1, 17)))
say("cycles for N=64, L=8, one issue/cycle: first", ev_width1(program(64, 2, 0), 8), "| story B=2,4,8,16:", [ev_width1(program(64, B, 1), 8) for B in (2, 4, 8, 16)], "| bound", 2 * 64 - 1 + 8)

sec("E. Ports decide whether order matters")
def best(N, B, Pr, Pw, P):
    front = {(0, 0)}; seen = {(0, 0)}; t = 0
    while (N, N) not in front:
        nx = set()
        for i, o in front:
            for x in range(min(Pr, B - i + o, N - i) + 1):
                for y in range(min(Pw, i - o) + 1):
                    s = (i + x, o + y)
                    if 0 < x + y <= P and s not in seen: seen.add(s); nx.add(s)
        front = nx; t += 1
    return t
ck("E1 P shared ports: optimum = max(2 ceil(N/B), ceil(2N/P)) (exact search, N<=20, B,P<=8)", all(best(N, B, 99, 99, P) == max(2 * ceil(N, B), ceil(2 * N, P)) for N in range(1, 21) for B in range(1, 9) for P in range(1, 9)))
ck("E2 one read + one write port: every order needs N+1, and the FIRST program attains it for B>=2", all(best(N, B, 1, 1, 9) == N + 1 == len(greedy(program(N, B, 0), 1, 1)) for N in range(1, 21) for B in range(2, 9)))
ck("E3 REVERSAL: on that port the reordered program costs 2N-2ceil(N/B)+1+[N mod B=1], worse than N+1 for B>=3, N>=3", all(len(greedy(program(N, B, 1), 1, 1)) == 2 * N - 2 * ceil(N, B) + 1 + (N % B == 1) for N in range(1, 41) for B in range(2, 9)) and all(len(greedy(program(N, B, 1), 1, 1)) > N + 1 for N in range(3, 41) for B in range(3, 9)))
say("beats, N=16:   ports        first(B) first(2B) story(B) optimum(B)")
for B in (2, 4, 8):
    for lab, pr, p in (("1R+1W", 1, 9), ("2 shared", 99, 2), ("4 shared", 99, 4), ("free", 99, 99)):
        say(f"  B={B}         {lab:<10} {len(greedy(program(16, B, 0), pr, pr, p)):>8} {len(greedy(program(16, 2 * B, 0), pr, pr, p)):>8} {len(greedy(program(16, B, 1), pr, pr, p)):>8} {best(16, B, pr, pr, p):>8}")
def resid(w, c, N): t = times(w, c); return sum(t[i, 1] - t[i, 0] - 1 for i in range(N))
ck("E4 over-unrolling: P shared ports, P|B|N, story greedy has T=2N/P and H=N(B/P-1); B=P gives the same T with H=0", all(len(c) == 2 * N // P and resid(program(N, B, 1), c, N) == N * (B // P - 1) for P in range(1, 5) for u in range(1, 5) for m in range(1, 4) for B in [P * u] for N in [B * m] for c in [greedy(program(N, B, 1), P=P)]), "2222 on 4 buffers is P=2, B=4: H=4")
duplex = {n: sum(all(x in ("R", "W", "RW") for x in r["rw_trace"].split()) for r in rows if r["program"] == n) for n, _, _ in PROGS}
ck("E5 schedules that fit a 1R+1W port", duplex["A"] == 1 and duplex["AB"] == duplex["ABCD"] == 8, duplex)

sec("F. Dial and Marionettes: one event graph, different switches")
def shop(a, b, B=None, inorder=False):
    I, O = [], []
    for i in range(len(a)):
        c = [0]
        if i: c.append(I[-1] + a[i - 1])
        if i and inorder: c.append(O[-1])
        if B and i >= B: c.append(O[i - B] + b[i - B])
        I.append(max(c)); O.append(max([I[-1] + a[i]] + ([O[-1] + b[i - 1]] if i else [])))
    return I, O, O[-1] + b[-1]
def marion(cost):       # F = w + max(previous tile, previous station)
    F = {}
    for i, r in enumerate(cost):
        for s, w in enumerate(r): F[i, s] = w + max(F.get((i - 1, s), 0), F.get((i, s - 1), 0))
    return F
def blocking(a, b):     # textbook zero-storage flow shop: departure recurrence
    d1 = d2 = 0
    for x, y in zip(a, b): d1 = max(d1 + x, d2); d2 = d1 + y
    return d2
allc = [(x[:4], x[4:]) for x in itertools.product((1, 2, 3), repeat=8)]
mk = {k: [] for k in ("inf", "B2", "B3", "inorder")}; same = two_ = True
for a, b in allc:
    z = shop(a, b); same &= z[2] == marion(list(zip(a, b)))[3, 1]
    q = [shop(a, b, B, True) for B in (2, 3, 4)]; same &= q[0] == q[1] == q[2] and q[0][2] == blocking(a, b); two_ = two_ and q[0] == shop(a, b, 2)
    for k, v in (("inf", z[2]), ("B2", shop(a, b, 2)[2]), ("B3", shop(a, b, 3)[2]), ("inorder", q[0][2])): mk[k].append(v)
ck("F1 two-station Marionettes = event graph without buffer and order edges; first program + write port = blocking flow shop, any B>=2", same, f"{len(allc)} cost matrices in {{1,2,3}}")
ck("F2 IDENTITY: with a serial write port, in-order issue on ANY B>=2 buffers = decoupled issue on exactly 2, start time by start time", two_)
ck("F3 makespans nest: Marionettes <= 3 buffers <= 2 buffers = in-order", all(p <= q <= r == s for p, q, r, s in zip(*(mk[k] for k in ("inf", "B3", "B2", "inorder")))), "means " + str({k: round(sum(v) / len(v), 4) for k, v in mk.items()}) + f"; in-order strictly worse in {sum(x < y for x, y in zip(mk['inf'], mk['inorder']))}")
u = shop([1] * 4, [1] * 4, 2, True); ab = next(r for r in rows if r["program"] == "AB" and r["rhythm"] == "12221")["t"]
ck("F4 with unit costs all four give the 'count' schedule 12221, start time by start time", u[0] == [ab[i, 0] for i in range(4)] and u[1] == [ab[i, 1] for i in range(4)] and shop([1] * 4, [1] * 4)[:2] == u[:2] and u[2] == 5)
ck("F5 OBSTRUCTION: no serial-station shop reaches the reordered optima (T >= N+1 = 5 > 4 > 2)", min(len(r["c"]) for r in rows if all(x in ("R", "W", "RW") for x in r["rw_trace"].split())) == 5)
def dance(A, B, C, b0, c0):
    st = (0, b0, c0); w = (A, B, C); S, F = {}, {}
    for i in range(3):
        for s in range(3): S[i, s] = max(F[i - 1, s] if i else st[s], F[i, s - 1] if s else 0); F[i, s] = S[i, s] + w[s][i]
    return st, S, F
def promise(A, B, C, b0, c0, d):          # strings tight at rest become rigid; least non-negative shifts with B0 lifted by d
    st, S, F = dance(A, B, C, b0, c0); fin = dict(F); fin.update({(-1, s): st[s] for s in range(3)})
    E = [((i - 1, s), (i, s)) for i in range(3) for s in range(3)] + [((i, s - 1), (i, s)) for i in range(3) for s in (1, 2)]
    x = {k: 0 for k in fin}; x[-1, 1] = d; go = True
    while go:
        go = False
        for p, q in E:
            sl = S[q] - fin[p]
            if x[q] < x[p] - sl: x[q] = x[p] - sl; go = True
            if sl == 0 and x[p] < x[q]: x[p] = x[q]; go = True
    return x
sgn = lambda v: (v > 0) - (v < 0); WANT = {-2: (0, -1), -1: (0, 0), 0: (0, 1), 1: (1, 0), 2: (1, 1), 3: (2, -1), 4: (2, 0), 5: (2, 1)}
def bells(a2, a3, b2, b0):          # who holds B1,B2,B3 as B0 moves: sign(station - tile)
    for e, (i, z) in WANT.items():
        st, S, F = dance((1, a2, a3), (1, b2, 1), (1, 1, 1), b0 + e, 0)
        if sgn((st[1], F[0, 1], F[1, 1])[i] - (F[0, 0], F[1, 0], F[2, 0])[i]) != z: return False
    return True
AB_ = [q for q in itertools.product(range(1, 7), range(1, 7), range(1, 7), range(6)) if bells(*q)]; fam = []
for (a2, a3, b2, b0), b3, c1, c2, c0 in itertools.product(AB_, range(1, 7), range(1, 7), range(1, 7), range(12)):
    f = ((1, a2, a3), (1, b2, b3), (c1, c2, 1), b0, c0); D3 = {e: dance(*f[:3], b0 + e, c0)[2] for e in range(6)}; m = [D3[e][2, 2] for e in range(6)]
    if all(sgn(D3[e][1, 1] - D3[e][0, 2]) == e - 2 for e in (1, 2, 3)) and len(set(m[:5])) == 1 and m[5] > m[4]: fam.append(f)
lock = {tuple(tuple(promise(*f, d)[-1, s] for s in range(3)) + (promise(*f, d)[2, 2],) for d in range(7)) for f in fam}
free = {tuple(dance(*f[:3], f[3] + d, f[4])[2][2, 2] - dance(*f)[2][2, 2] for d in range(7)) for f in fam}
pos = lambda v: max(0, v)
ck("F6 63 cost sets fit the first movement; in all 63 the locked stations shift (A,B,C) = ((d-1)+, d, (d-2)+)", len(fam) == 63 and AB_ == [(3, 3 + z, z, 2) for z in (1, 2, 3)] and lock == {tuple((pos(d - 1), d, pos(d - 2), pos(d - 1)) for d in range(7))}, "predicts the script: +1 'on your thumb', +2 'A2 has to follow you', +3 'it would take all three'")
ck("F7 end-time penalty for lateness d: elastic (d-4)+, rigid (d-1)+; rigidity costs exactly 3 beats once d>=4", free == {tuple(pos(d - 4) for d in range(7))})

sec("G. The 499 lights carry the residency that the dial drops")
AN = {i for i, x in enumerate(ND) if isinstance(x["at"], dict)}
def descend(r):
    s = [r]
    while s:
        i = s.pop()
        if i in AN: yield i
        s.extend(ND[i].get("parts", []))
def spec(i): z = ND[i]["at"]["steps"]; return round(z[0][0]), round(z[25][0] - z[24][0])
allok = True; lit = collections.Counter(); litok = True; dyn = 0; used = set()
plays = [k for k in PG if re.fullmatch(r"(story\.)?(ABCD|AB|A)[aw]*", k)]
for k in plays:
    m = re.fullmatch(r"(story\.)?(ABCD|AB|A)([aw]*)", k); w = program(4, len(m[2]), bool(m[1])); t = {}; b = n = fresh = 0
    for ch in m[3]:
        if ch == "a": t[w[n][:2]] = b; n += 1; fresh = 1
        else: b += 1; fresh = 0
    asked = dict(t)
    for z, x in enumerate(w[n:]): t[x[:2]] = b + fresh + z                # unasked work is drawn serially
    tr = list(descend(PG[k]["plot"]["drawing"])); used |= set(tr); allok &= sorted(map(spec, tr)) == sorted((t[i, 0], t[i, 1] - t[i, 0] - 1) for i in range(4)); allok &= all(ND[i]["at"]["time"] == b for i in tr)
    if PG[k]["title"] != "Waiting": continue
    on = sum(any("stroke" in ND[q] or ND[q].get("parts") for q in ND[i].get("parts", [])) for i in tr)
    live = sum((i, 0) in asked and ((i, 1) not in asked or asked[i, 1] == b) for i in range(4)); litok &= on == live; lit[on] += 1
ck("G1 on all 602 waiting + 159 finished pages the 4 light tracks are the 4 tiles: start = in-beat, flat dwell = h_i, time = clock", allok and len(plays) == 761, f"dwell census of 499 tracks {dict(sorted(collections.Counter(spec(i)[1] for i in AN).items()))}; {len(used)} tracks occur on these pages")
ck("G2 lit lights = tiles now in or entering/leaving a buffer (a live-buffer occupancy meter)", litok and sum(a * b for a, b in lit.items()) == 1083, dict(sorted(lit.items())))

sec("H. Image 08: one read port, one write port, two buffers")
def png(path):
    with open(path, "rb") as f: raw = f.read()
    p = 8; idat = []
    while p < len(raw):
        n, ty = struct.unpack(">I4s", raw[p:p + 8]); body = raw[p + 8:p + 8 + n]; p += 12 + n
        if ty == b"IHDR": W, Hh, bd, ct, _, _, il = struct.unpack(">IIBBBBB", body)
        elif ty == b"IDAT": idat.append(body)
    if bd != 8 or il or ct not in (2, 6): print("FAIL png format", path); sys.exit(1)
    q = {2: 3, 6: 4}[ct]; s = W * q; z = zlib.decompress(b"".join(idat)); prev = np.zeros(s, np.uint8); out = np.empty((Hh, s), np.uint8)
    for y in range(Hh):
        ft = z[y * (s + 1)]; ln = np.frombuffer(z, np.uint8, s, y * (s + 1) + 1)
        if ft == 0: r = ln
        elif ft == 1: r = np.cumsum(ln.reshape(W, q), axis=0, dtype=np.uint8).reshape(s)
        elif ft == 2: r = ln + prev
        else:
            cur = [0] * (s + q); up = [0] * q + prev.tolist(); v = ln.tolist()
            for i in range(s):
                a, b, c = cur[i], up[i + q], up[i]
                if ft == 3: e = (a + b) >> 1
                else:
                    pa, pb, pc = abs(b - c), abs(a - c), abs(a + b - 2 * c); e = a if pa <= pb and pa <= pc else b if pb <= pc else c
                cur[i + q] = (v[i] + e) & 255
            r = np.array(cur[q:], np.uint8)
        out[y] = r; prev = out[y]
    return out.reshape(Hh, W, q)[:, :, :3].astype(float)
im = png(os.path.join(ART, "images", "08_source-static-83.png"))
def warm(x, b):
    q = np.median(im[240 + 136 * b:336 + 136 * b, x - 12:x + 13, 0], 0); return float(q[9:16].max() - np.median(np.r_[q[:4], q[-4:]]))
F0 = (453, 408, 473, 381); W0 = (297, 252, 317, 225)
fetch = [[warm(x, b) for b in range(5)] for x in F0]; write = [[warm(x, b) for b in range(5)] for x in W0]
ck("H1 fetch k peaks in band k, write k in band k+1: trace R RW RW RW W", [int(np.argmax(r)) for r in fetch] == [0, 1, 2, 3] and [int(np.argmax(r)) for r in write] == [1, 2, 3, 4])
ck("H2 each fetch lane stays lit in exactly bands k and k+1 (the write's 2nd harmonic lands on it): tile residency drawn, H=0", all(min(r[k], r[k + 1]) > 85 and max(v for b, v in enumerate(r) if b not in (k, k + 1)) < 60 for k, r in enumerate(fetch)), [[round(v) for v in r] for r in fetch])
hz = [160 * 2 ** ((x - 225) / 156) for x in F0]
ck("H3 FALSIFIED half-rate/double-pumped port: writes last one full band, 4 out for 4 in", all(r[k + 1] > 100 and r[k] < 30 and (k == 3 or r[k + 2] < 30) for k, r in enumerate(write)))
ck("H4 lanes alternate above/below 400 Hz by tile parity (440,360,480,320), as an A/B double buffer would; chance 1/3, so OPEN", [h > 400 for h in hz] == [True, False, True, False])

sec("I. Image 10: golden / Sturmian scheduling, tested")
im = png(os.path.join(ART, "images", "10_source-static-122.png")); TAU = (5 ** .5 - 1) / 2; word = ""
for k in range(13):
    th = math.radians(179.018 + k * 360 * (1 - TAU)); x, y = round(549.5 + 488 * math.sin(th)), round(549.5 - 488 * math.cos(th)); c = im[y - 3:y + 4, x - 3:x + 4].mean((0, 1)); word += "T" if c[1] > c[0] else "W"
def spread(bits, p, m):
    s = 0; q = []
    for z in bits: s += m * z - p; q.append(s)
    return max(q) - min(q)
frames = {(p, m): collections.Counter(spread([int(i in c) for i in range(m)], p, m) for c in itertools.combinations(range(m), p)) for p, m in ((8, 13), (3, 8), (3, 7), (7, 16))}
ck("I1 disk colours read from pixels give an 8:5 frame with service error range 12/13, the minimum possible", word.count("T") == 8 and spread([int(c == "T") for c in word], 8, 13) == 12, word)
ck("I2 THEOREM check: for coprime p:m the minimum is (m-1)/m and only the m rotations of the balanced word reach it", all(min(v) == m - 1 and v[m - 1] == m for (p, m), v in frames.items()), f"8:5 -> 13 of {sum(frames[8, 13].values())} frames; blocky 8T5W has range {spread([1] * 8 + [0] * 5, 8, 13)}/13")
def flo(m): return (math.isqrt(5 * m * m) - m) // 2                        # floor(m*tau), exact integers
def gbank(k, B): return flo(k * B) - B * flo(k)                              # floor(B*{k tau})
def reuse(s):
    last = {}; m = 10 ** 9
    for i, x in enumerate(s):
        if x in last: m = min(m, i - last[x])
        last[x] = i
    return m
rd = {B: reuse([gbank(k, B) for k in range(6000)]) for B in (4, 8, 13, 16, 32)}
ck("I3 FALSIFIED on banks, unit stride: golden reuses a bank sooner than round-robin (which reaches the bound B)", rd == {4: 2, 8: 5, 13: 8, 16: 8, 32: 21}, rd)
def stall(seq, L):
    free = {}; t = 0
    for b in seq: t = max(t, free.get(b, 0)); free[b] = t + L; t += 1
    return t - len(seq)
FAM = (("unit stride", (1,)), ("powers of 2, 1..256", tuple(2 ** i for i in range(9))), ("Fibonacci, 1..233", (1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233)), ("all 1..256", tuple(range(1, 257))))
say("stall cycles per access (1024 accesses, bank busy B cycles)   low-bits  golden  xor-fold")
tab = {}
for B in (8, 16, 32):
    g = B.bit_length() - 1
    for lab, ss in FAM:
        v = [Fr(sum(stall([f(s * k) for k in range(1024)], B) for s in ss), 1024 * len(ss)) for f in (lambda a: a % B, lambda a: gbank(a, B), lambda a: (a ^ a >> g ^ a >> 2 * g) % B)]; tab[B, lab] = v
        say(f"  B={B:<3} {lab:<22}" + " " * 30 + "  ".join(f"{float(z):7.3f}" for z in v))
ck("I4 golden hashing beats low-order bits on power-of-2 strides, loses on Fibonacci strides and unit stride, ties (within 5%) over all strides", all(tab[B, FAM[1][0]][1] < tab[B, FAM[1][0]][0] / 4 and tab[B, FAM[2][0]][1] > 3 * tab[B, FAM[2][0]][0] and tab[B, FAM[0][0]][0] == 0 < tab[B, FAM[0][0]][1] and abs(tab[B, FAM[3][0]][1] / tab[B, FAM[3][0]][0] - 1) < .05 for B in (8, 16, 32)))
ck("I5 a plain XOR fold beats golden on power-of-2 strides at every size", all(tab[B, FAM[1][0]][2] < tab[B, FAM[1][0]][1] for B in (8, 16, 32)))
ONE = 1 << 64; gp = [flo(k * ONE) - ONE * flo(k) for k in range(64)]; vp = [int(format(k, "064b")[::-1], 2) for k in range(64)]
def peak(ps, p, q):
    n = len(ps); s = sorted(ps); e = s + [x + ONE for x in s]; j = best_ = 0
    for i in range(n):
        while j < 2 * n and (e[j] - s[i]) * q < p * ONE: j += 1
        best_ = max(best_, j - i)
    return best_
duty = sorted({Fr(p, q) for q in range(2, 17) for p in range(1, q)}); G = []; V = []
for d in duty:
    for n in range(1, 65): lo = ceil(n * d.numerator, d.denominator); G.append(peak(gp[:n], d.numerator, d.denominator) - lo); V.append(peak(vp[:n], d.numerator, d.denominator) - lo)
ck("I6 peak concurrency when jobs arrive one at a time: golden stays within +2 of ceil(n d), but so does bit-reversal, with lower mean", max(G) == 2 == max(V) and sum(V) < sum(G), f"{len(G)} (n,duty) cases: mean excess golden {sum(G) / len(G):.3f}, bit-reversal {sum(V) / len(V):.3f}; golden better {sum(a < b for a, b in zip(G, V))}, worse {sum(a > b for a, b in zip(G, V))}")
ck("I7 with n known, equal spacing has zero excess for every n and duty: golden is never better", all(sum(k * d.denominator < n * d.numerator for k in range(n)) == ceil(n * d.numerator, d.denominator) for d in duty for n in range(1, 65)))
harm = {M: round(float(np.abs(np.exp(2j * np.pi * np.outer(np.arange(1, M), np.array(gp[:M]) / ONE)).sum(1)).max() / M), 3) for M in (4, 8, 13, 16, 32)}
ck("I8 FALSIFIED for supply ripple: equal phases cancel harmonics 1..M-1; golden leaves up to 34-57% of full coherence there", all(.3 < v < .6 for v in harm.values()), harm)

sec("J. Register as a 20-channel trace; the other pictures")
g = [[ord(c) - 0x2800 for c in m] for m in re.findall("^([\u2800-\u28ff]{20})", text("braille_register_168_T2b6d.txt"), re.M)]
D = np.array([[[z >> o & 1 for o in (0, 3, 1, 4, 2, 5, 6, 7)] for z in r] for r in g]); S = D.transpose(0, 2, 1).reshape(-1, 20); load = S.sum(1); occ = np.flatnonzero(load)
gap = int(np.diff(occ).max())
ck("J1 the two silence figures agree: 26 blank lines = 3328 s (55m28s) sit inside 215 empty slots = 3440 s; dot to dot 3456 s", S.shape == (1032, 20) and S.sum() == 1038 and (D.sum((1, 2)) == 0)[29:55].all() and 26 * 128 == 3328 and (gap - 1) * 16 == 3440 and gap * 16 == 3456)
ck("J2 trace is sparse and bursty (875 coincident pairs)", int((load * (load - 1) // 2).sum()) == 875 and load.max() == 9, f"duty {S.sum() / S.size:.4f}, peak load {load.max()} of 20, var/mean {load.var() / load.mean():.2f}")
rng = np.random.default_rng(56); NS = 400
def shuffled(): return np.take_along_axis(D, rng.random(D.shape).argsort(2), 2).transpose(0, 2, 1).reshape(-1, 20)
def stats(X):
    X = X.astype(float); Z = [np.array([(X[:-l] * X[l:]).sum(0) for l in range(1, 65)]).ravel()]
    for l in (0, 1, 2): M = X[:len(X) - l].T @ X[l:]; np.fill_diagonal(M, 0); Z.append(M.ravel())
    e = np.diff(np.vstack([np.zeros((1, 20)), X, np.zeros((1, 20))]), axis=0); runs = sum(int(((np.flatnonzero(e[:, c] == -1) - np.flatnonzero(e[:, c] == 1)) > 1).sum()) for c in range(20))
    return Z, runs
o, ro = stats(S); nl = [stats(shuffled()) for _ in range(NS)]; pv = []
for i in range(4):
    q = np.array([z[0][i] for z in nl]); mu, sd = q.mean(0), q.std(0) + .5; pv.append((1 + int((((q - mu) / sd).max(1) >= ((o[i] - mu) / sd).max()).sum())) / (NS + 1))
pr = (1 + sum(z[1] >= ro for z in nl)) / (NS + 1)
ck("J3 no channel pair and no polling period stands out at .05/5 (max-statistic nulls)", min(pv) > .01, f"p: period(1..64 slots) {pv[0]:.3f}, pairs lag0 {pv[1]:.3f}, lag1 {pv[2]:.3f}, lag2 {pv[3]:.3f}; same-voice runs {ro}, p {pr:.3f}")
share = {}
for f in sorted(glob.glob(os.path.join(ART, "images", "*.png"))):
    a = png(f).mean(2); gy, gx = a[2:, 1:-1] - a[:-2, 1:-1], a[1:-1, 2:] - a[1:-1, :-2]; k = np.hypot(gx, gy) > 20; an = np.degrees(np.arctan2(gy[k], gx[k])) % 90; share[os.path.basename(f)[:2]] = round(float(((an < 2) | (an > 88)).mean()), 3)
ck("J4 an axis-aligned-edge test does not separate the known chart 08 from the painted cover 04: no automatic floorplan claim is possible", abs(share["08"] - share["04"]) < .01, share)
print(f"\nALL {COUNT[0]} CHECKS PASSED")
