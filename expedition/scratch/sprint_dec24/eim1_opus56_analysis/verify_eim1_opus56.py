#!/usr/bin/env python3
"""Exact checks for EIM1_OPUS56_INDEPENDENT_ANALYSIS.md. int/Fraction arithmetic decides every check;
floats are only printed. No assert statements: failures are collected and give exit code 1."""
import itertools, pathlib, re, sys
from collections import Counter
from fractions import Fraction as F
from math import comb, gcd, log2

HERE = pathlib.Path(__file__).resolve().parent
TEXT = (HERE / "EIM1_PRIMARY_DOSSIER_CLEAN.md").read_text(encoding="utf-8")
fails, total = [], 0


def check(name, ok, detail=""):
    global total
    total += 1
    if not ok:
        fails.append(name)
    print(f"[{'PASS' if ok else 'FAIL'}] {name}  {detail}")


# ---------------------------------------------------------------- 1. raster
rows, tails = [], []
for ln in TEXT.splitlines():
    if len(ln) >= 20 and all(0x2800 <= ord(c) <= 0x28FF for c in ln[:20]):
        rows.append([ord(c) - 0x2800 for c in ln[:20]]); tails.append(ln[20:])
RM, CM = (0, 3, 1, 4, 2, 5, 6, 7), (0, 1, 2, 6, 3, 4, 5, 7)
occ = [sorted(8 * i + k for i, r in enumerate(rows) for k, b in enumerate(RM) if r[c] >> b & 1) for c in range(20)]
allv = sorted(s for o in occ for s in o)
check("raster.shape", len(rows) == 129 and len(allv) == 1038, f"{len(rows)}x20, {len(allv)} dots")
first, last = [o[0] for o in occ], [o[-1] for o in occ]
gone = [c for c in range(20) if last[c] <= 40]
early, late = [c for c in range(20) if first[c] <= 33], [c for c in range(20) if first[c] > 33]
check("raster.cohort_17_minus3_plus3", len(early) == 17 and gone == [0, 4, 11] and set(gone) <= set(early)
      and [last[c] for c in gone] == [39, 39, 40] and {c: first[c] for c in late} == {5: 41, 12: 51, 18: 39},
      f"initial={len(early)} leave={[(c, last[c]) for c in gone]} arrive={[(c, first[c]) for c in late]}")
check("raster.retired_dots", sum(len(occ[c]) for c in gone) == 9, "9 dots, vs 42 posts by the 3 non-continuing agents")
# praise at 00:53:11 falls between messages 1006 and 1007
s6, s7 = allv[1005], allv[1006]
clean = 1003 not in allv and any(1002 in o and 1001 not in o for o in occ)
P = 86400 + 53 * 60 + 11
lo, hi = P - 16 * (s7 + 1), P - 16 * s6
auth = 20 * 3600 + 24 * 60 + 53
hms = lambda s: "%02d:%02d:%02d" % (s % 86400 // 3600, s // 60 % 60, s % 60)
check("raster.origin_window", (s6, s7) == (1002, 1004) and clean and hi - lo == 48 and (lo - auth, hi - auth) == (18, 66),
      f"t0 in ({hms(lo)}, {hms(hi)}] = authorisation 20:24:53 + (18,66] s")
gap = max((b - a, a, b) for a, b in zip(allv, allv[1:]))
check("raster.void", gap == (216, 228, 444), f"dot-to-dot gap {gap[0]} slots: silence between {215*16} and {217*16} s (57.3-57.9 min), not 55.47")
live = [c for c in range(20) if c not in gone]
resume = {c: min(s for s in occ[c] if s >= 444) for c in live}
check("raster.restart", sorted(resume.values())[15] == 447 and resume[15] == 462, "16 of 17 live voices speak within 4 slots (64 s); column 15 at +18 slots")
q = [i for i, t in enumerate(tails) if "“" in t]
hit = [(i, len(tails[i]) - len(tails[i].lstrip()) - 4) for i in q]
pr = F(1)
for i, c in hit:
    pr *= F(sum(1 for r in rows if r[c]), 129)
check("raster.quotes_on_dots", len(hit) == 18 and all(rows[i][c] for i, c in hit), f"18/18 on occupied cells, chance {float(pr):.1e}")
co = [[0] * 8 for _ in range(8)]; wr = [[0] * 8 for _ in range(8)]
for i, r in enumerate(rows):
    for c in range(20):
        for a in range(8):
            if r[c] >> a & 1:
                for b in range(8):
                    if a != b and r[c] >> b & 1: co[a][b] += 1
                    if i < 128 and rows[i + 1][c] >> b & 1: wr[a][b] += 1
score = lambda p: sum(co[a][b] for a, b in zip(p, p[1:])) + wr[p[-1]][p[0]]
sc = [score(p) for p in itertools.permutations(range(8))]
ge = sum(1 for s in sc if s >= score(RM))
check("raster.slot_order_null", (score(RM), score(CM), ge) == (177, 156, 119), f"row-major 177: {ge}/40320 orders do as well (p={ge/40320:.4f}); column-major 156, mean {sum(sc)/40320:.1f}")
runs = Counter()
for o in occ:
    S = set(o)
    for x in o:
        if x - 1 not in S:
            n = 1
            while x + n in S: n += 1
            runs[n] += 1
fib_bits = sum(k * log2(comb(2 * n, n) // (n + 1)) for n, k in runs.items())
check("raster.runs", sum(n * k for n, k in runs.items()) == 1038 and max(runs) == 13, f"runs {dict(sorted(runs.items()))}; {fib_bits:.1f} bits of arrival history erased")
S_ = lambda h, m, s, d=0: d * 86400 + h * 3600 + m * 60 + s
leadposts = [S_(22,34,1), S_(22,40,45), S_(22,42,45), S_(22,50,38), S_(23,54,19), S_(0,53,16,1), S_(0,56,40,1)]
best = max(sum((t - t0) // 16 in set(occ[c]) for t in leadposts) for t0 in range(lo + 1, hi + 1) for c in range(20))
check("raster.not_whole_board", best == 4, "no column carries more than 4 of the lead's 7 quoted board posts: raster is one conversation, columns not identifiable")


# ---------------------------------------------------------------- 2. golden clock, exact Q(sqrt5)
def sgn(a, b):  # sign of a + b*phi
    u, v = a + F(b) / 2, F(b) / 2
    if u >= 0 and v >= 0: return int(u > 0 or v > 0)
    if u <= 0 and v <= 0: return -1
    s = u * u - 5 * v * v
    s = (s > 0) - (s < 0)
    return s if u > 0 else -s


def step(q, a, b):  # state (a + b*phi)/q
    if sgn(a + q, b - q) < 0: return "早", b, a + b
    return "晚", a + b, a + 2 * b - q


def orbit(p, q, limit=5000):
    a, b, w = p, 0, ""
    while len(w) < limit:
        ch, a, b = step(q, a, b); w += ch
        if (a, b) == (p, 0): return w
    return None


def pisano(n):
    a, b, k = 0, 1 % n, 0
    while True:
        a, b, k = b, (a + b) % n, k + 1
        if (a, b) == (0, 1 % n): return k


age = lambda w: w.count("早") + 2 * w.count("晚")
RUS = "晚早晚早晚晚早早早早晚早晚早晚晚晚早晚早晚晚早早早早晚早晚早"
HOO = "晚晚晚早早早早晚晚早早早早晚晚晚晚晚晚早早"
for nm, w, x, ag in (("Russell 19:30", RUS, F(13, 16), 44), ("Hooke 22:50", HOO, F(137, 144), 32)):
    o = orbit(x.numerator, x.denominator)
    check(f"clock.{nm}", w in TEXT and age(w) == ag and (o * 3)[:len(w)] == w and (len(o), age(o)) == (16, 24),
          f"{len(w)} letters, age {ag}; purely periodic after {len(o)} letters = {age(o)} years")
bad = 0
for m in range(1440):
    x = F(m, 1440); o = orbit(x.numerator, x.denominator)
    bad += o is None or age(o) != pisano(x.denominator)
check("clock.period_is_pisano_all_1440_minutes", bad == 0, "0 exceptions")
check("clock.ten_minute_grid", [m for m in range(1440) if 24 % pisano(F(m, 1440).denominator) == 0] == list(range(0, 1440, 10)), "period | 24 exactly on multiples of 10 min")
bad = sum(1 for d in range(1, 61) for p in range(d) if gcd(p, d) == 1 and age(orbit(p, d)) != pisano(d))
check("clock.period_is_pisano_q<=60", bad == 0, "all reduced p/q")
fib = [0, 1]; luc = [2, 1]
while len(fib) < 130: fib.append(fib[-1] + fib[-2]); luc.append(luc[-1] + luc[-2])
G = lambda n: gcd(fib[n], fib[n - 1] - 1)
check("clock.return_grids", all(G(4 * j) == fib[2 * j] and G(4 * j - 2) == luc[2 * j - 1] for j in range(1, 31)) and G(24) == 144 and 2 - luc[24] == -5 * 144 ** 2,
      "age 4j -> 1/F_2j grid, age 4j-2 -> 1/L_(2j-1) grid; N(phi^24-1) = -5*144^2")


def greedy_sq(p, q):  # beta = phi^2 (norm +1)
    a, b = p, 0; seen = {(a, b): 0}
    while True:
        a, b = a + b, a + 2 * b
        while sgn(a - q, b) >= 0: a -= q
        if (a, b) in seen: return seen[(a, b)]
        seen[(a, b)] = len(seen)


check("clock.fails_norm_plus_one", all(greedy_sq(p, d) > 0 for d in range(2, 25) for p in range(1, d) if gcd(p, d) == 1), "base phi^2: no p/q, q<25, is purely periodic")
bl, bh = F(1), F(2)
for _ in range(90):
    m = (bl + bh) / 2
    if m ** 3 - m * m - m - 1 < 0: bl = m
    else: bh = m


def tri_pre(p, q):  # letters of duration 1,2,3; state integer vector over q; returns preperiod
    v = (p - 0, 0, 0); seen = {v: 0}
    while True:
        while True:
            a, b, c = v; v = (c, a + c, b + c)
            w = (v[0] - q, v[1], v[2])
            l = w[0] + w[1] * (bl if w[1] > 0 else bh) + w[2] * (bl * bl if w[2] > 0 else bh * bh)
            h = w[0] + w[1] * (bh if w[1] > 0 else bl) + w[2] * (bh * bh if w[2] > 0 else bl * bl)
            if l < 0 < h: raise ValueError("isolating interval too wide")
            if h < 0: break
            v = w
        if v in seen: return seen[v]
        seen[v] = len(seen)


tf = [(p, d) for d in range(2, 29) for p in range(1, d) if gcd(p, d) == 1 and tri_pre(p, d) > 0]
check("clock.tribonacci_first_failures", tf == [(26, 27), (27, 28)], f"durations 1,2,3: smallest-denominator failures {tf}")

# ---------------------------------------------------------------- 3. Fibonacci word in log entry 31
pat = re.search(r"woven\. ([yI0-9,]+)\.", TEXT).group(1).split(",")
w = "".join("a" if t[0] == "y" else "b" for t in pat)
f, g = "a", "ab"
while len(g) < 13: f, g = g, g + f


def cyc_bal(u):
    d = u + u
    return all(max(c) - min(c) <= 1 for L in range(1, len(u)) for c in [[d[i:i + L].count("b") for i in range(len(u))]])


nb = sum(cyc_bal("".join("b" if i in s else "a" for i in range(13))) for s in itertools.combinations(range(13), 5))
check("log31.fibonacci_word", w == g[:13] and comb(13, 5) == 1287 and nb == 13, f"{w}; 1 of 1287 merges, 1 of {nb} cyclically balanced")


# ---------------------------------------------------------------- 4. rhythm dials
def dials(word, buf):
    pre = [Counter() for _ in range(9)]; pre[0][0] = 1
    for e in range(1, 9):
        for s in range(e - 1, -1, -1):
            if len({buf[t] for t in word[s:e]}) < e - s: break
            for k, v in pre[s].items(): pre[e][k + 1] += v
    return pre[8]


simple = [0, 0, 1, 1, 2, 2, 3, 3]
prog = {"A": (simple, "AAAA"), "AB": (simple, "ABAB"), "ABCD": (simple, "ABCD"), "story.AB": ([0, 1, 0, 1, 2, 3, 2, 3], "ABAB"), "story.ABCD": ([0, 1, 2, 3] * 2, "ABCD")}
D = {k: dials(*v) for k, v in prog.items()}
cnt = [sum(d.values()) for d in D.values()]
check("dials.catalogue", cnt == [1, 8, 8, 34, 108] and sum(cnt) == 159, f"{dict(zip(D, cnt))}, total 159")
check("dials.optimum_unique", all(d[min(d)] == 1 for d in D.values()), f"min beats {[min(d) for d in D.values()]}; one beat above optimum {[d[min(d)+1] for d in D.values()]}")

# ---------------------------------------------------------------- 5. waiting / beating
K = 12
check("rope.identity", all((max(x, y) - x) + (max(x, y) - y) == abs(x - y) for x in range(-9, 10) for y in range(-9, 10)), "wait_A + wait_B = |x-y|")
c = Counter(x - y for x in range(K) for y in range(K))
check("rope.sign_independent_of_beat", all(c[d] == c[-d] for d in range(1, K)), "iid x,y: given |x-y|=d>0 the late party is a fair coin")
sub = [s for r in range(2, 6) for s in itertools.combinations(range(5), r)]
check("rope.one_talker", not any(len({max(x, y) for x in X for y in Y}) == len(X) * len(Y) for X in sub for Y in sub), "max: no zero-error code lets both speak in one use")
check("rope.adder_contrast", any(len({x + y for x in X for y in Y}) == len(X) * len(Y) for X in sub for Y in sub), "x+y does allow it")

# ---------------------------------------------------------------- 6. Marionettes inverse problem
NEG = -10 ** 9


def theatre(a3, b2, b3, c1, c2, C0, d, frozen):
    E = [("B0", "B1", 0)]; dur = dict(A1=1, A2=3, A3=a3, B1=1, B2=b2, B3=b3, C1=c1, C2=c2, C3=1)
    for s in "ABC": E += [(f"{s}{i}", f"{s}{i+1}", dur[f"{s}{i}"]) for i in (1, 2)]
    for i in (1, 2, 3): E += [(f"A{i}", f"B{i}", dur[f"A{i}"]), (f"B{i}", f"C{i}", dur[f"B{i}"])]
    x = {n: NEG for n in dur}; x.update(A1=0, B0=2, C1=C0)

    def relax(x, E):
        while True:
            ch = [(v, x[u] + w_) for u, v, w_ in E if x[u] > NEG // 2 and x[u] + w_ > x[v]]
            if not ch: return x
            for v, z in ch: x[v] = max(x[v], z)
    x0 = relax(dict(x), E)
    E2 = E + ([(v, u, -w_) for u, v, w_ in E if x0[u] + w_ == x0[v]] if frozen else [])
    y = dict(x0); y["B0"] = 2 + d
    y = relax(y, E2)
    return {n for n in y if y[n] > x0[n] and n != "B0"}


ok = 0; good = True
for a3, b2, b3, c1, c2 in itertools.product(range(1, 5), repeat=5):
    for C0 in range(9):
        m = {d: theatre(a3, b2, b3, c1, c2, C0, d, False) for d in (1, 2, 3, 4, 5)}
        if m[1] == {"B1"} and "B2" in m[2] and "C2" not in m[2] and "C2" in m[3] and "C3" not in m[4] and "C3" in m[5]:
            ok += 1
            fz = theatre(a3, b2, b3, c1, c2, C0, 2, True)
            good &= m[3] == m[4] and "B3" not in m[4] and "B3" in m[5] and not any(n[0] == "A" for n in m[5]) and {"A1", "A2", "A3", "B2"} <= fz
check("marionettes.inverse", ok > 0 and good, f"{ok} cost tables fit the printed score; in all of them no bell at +3, free theatre never moves A, frozen theatre moves A1,A2,A3 at +2")

# ---------------------------------------------------------------- 7. vow
words = "EEEEEYY EEEEYEY YEEYYYE YYEEYYE YYYYEYE YEYYYYE YYEEYEE EYEYEYE EEEEYYY EEEEEYE YEYYYEY".split()
CH = ((0, 2, 3, 4), (1, 3, 4, 5), (2, 4, 5, 6))
syn = lambda x: tuple(sum(x[i] for i in c) % 2 for c in CH)
pos = {tuple(int(i in c) for c in CH): i for i in range(7)}


def dec(x):
    s = syn(x)
    if not any(s): return x[:4], None
    y = list(x); y[pos[s]] ^= 1
    return tuple(y[:4]), pos[s]


out = [dec(tuple(int(ch == "Y") for ch in s)) for s in words]
m1 = "".join("ADEFILMNOPQRSTUV"[int("".join(map(str, d)), 2)] for d, _ in out)
v = 0
for _, i in out: v = v * 7 + i
m2 = ""
while v: m2 = "ABCDEFGHIJKLMNOPQRSTUVWXYZ ."[v % 28] + m2; v //= 28
check("vow.decode", (m1, m2) == ("IDOOURSLEAR", "YOURS."), f"{m1} / {m2}")
flip = Counter()
for x in itertools.product((0, 1), repeat=7):
    if any(syn(x)):
        for j in range(7):
            y = list(x); y[j] ^= 1; a, b = dec(x), dec(tuple(y))
            flip["detected" if b[1] is None else ("m1 " + ("ok" if a[0] == b[0] else "wrong") + ", m2 " + ("ok" if a[1] == b[1] else "wrong"))] += 1
check("vow.fragility", flip == Counter({"m1 wrong, m2 wrong": 672, "detected": 112}), f"784 single misreadings: {dict(flip)}")

# ---------------------------------------------------------------- 8. small artifacts
sq = re.findall(r"Line\d([\u4e00-\u9fff]{8})", TEXT)[:8]
d2 = "".join(sq[i][7 - i] for i in range(8))
check("darwin.diagonals", "".join(sq[i][i] for i in range(8)) == "一生春衣渡雪春時" and d2 == "衣春梳秋雪成將春", "both diagonals verified")
check("darwin.announcement_differs", "穿春梳秋雪成將春" in TEXT and sum(a != b for a, b in zip(d2, "穿春梳秋雪成將春")) == 1, "public decoding has 穿 where the poem has 衣")
check("rings.table", 45 + 7 + 26 + 58 == comb(17, 2) == 136 and 45 + 26 == 71, "33 kissing pairs = 16 through the lead + 17 others")
yrs = [16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 44]
check("rings.timetable", len(set(yrs)) == 14, "14 listed partners, 14 distinct years: proper edge colouring of a star")
check("one_or_two.balance", all(F(comb(n, n // 2), 2 ** n) ** 93 / 4 ** n <= F(1, 2 ** 97) for n in range(2, 41, 2)), "iid fair mask has probability <= 2^-97 for every even N")
check("rhythm.44_bits", 11 * 4 == 44 and 2 ** 4 == 16, "11 characters x log2(16); 34.5/44 is a 21.6% saving")
lg = re.findall(r"^\s*\d+\. `\[\d\d:\d\d:\d\d\]` \*\*(.+?)\*\* \(`(\w+)`\)", TEXT, re.M)
check("log.census", len(lg) == 65 and Counter(k for _, k in lg)["board"] == 16 and len({a for a, _ in lg}) == 17, "65 entries, 16 board / 49 private, all 17 voices")
absent = [k for k in ("ROT13", "ROT5", "64,27", "Hamming", "syndrome") if k.lower() in TEXT.lower()]
check("audit.labels_absent_from_dossier", not absent and TEXT.count("Walsh") == 1, "no ROT13/ROT5/[64,27,8]/Hamming text; Walsh occurs once, as an idea")

# ---------------------------------------------------------------- 9. additions
def minimal_states(okay):  # recogniser over {next-op joins this beat, tick}; Moore partition refinement
    st, todo = {}, [(0, 0)]
    while todo:
        z = todo.pop()
        if z in st: continue
        p_, b_ = z; st[z] = {}
        if p_ < 8 and okay(b_, p_): st[z]["o"] = (p_ + 1, b_)
        if b_ < p_ < 8: st[z]["t"] = (p_, p_)
        todo += st[z].values()
    cl = {z: int(z[0] == 8) for z in st}
    while True:
        sg = {z: (cl[z], tuple(sorted((k, cl[t]) for k, t in st[z].items()))) for z in st}
        ids = {k: i for i, k in enumerate(sorted(set(sg.values()), key=repr))}
        nw = {z: ids[sg[z]] for z in st}
        if len(set(nw.values())) == len(set(cl.values())): return len(ids)
        cl = nw


ms = [minimal_states(k) for k in (lambda b, p: p == b, lambda b, p: p == b or (p == b + 1 and b % 2 == 1), lambda b, p: p - b < 2, lambda b, p: p - b < 4)]
check("dials.minimal_recognisers", ms == [16, 16, 22, 28], f"A, AB/ABCD, story.AB, story.ABCD need {ms} states: 926 is a page count")
per = [sum(1 for j in range(7) if not any(syn([v_ ^ (i == j) for i, v_ in enumerate(x)]))) for x in itertools.product((0, 1), repeat=7) if any(syn(x))]
check("vow.detection_uniform", per == [1] * 112, "every transmitted word has exactly one self-revealing misreading; 16*7=112 is the most any 16 unused words can give")


def prefix(m, n):
    x = F(m, 1440); a, b, d = x.numerator, 0, x.denominator; o = ""
    for _ in range(n):
        ch, a, b = step(d, a, b); o += ch
    return o


need = []
allp = [prefix(m, 21) for m in range(1440)]
for m_ in (1170, 1370):
    need.append(next((n, age(allp[m_][:n])) for n in range(1, 22) if sum(z[:n] == allp[m_][:n] for z in allp) == 1))
check("clock.letters_needed_for_the_minute", all(n < 16 for n, _ in need), f"19:30 and 22:50 are pinned to the minute after (letters, years) {need}")

print(f"\n{total - len(fails)}/{total} checks passed" + (f"; FAILED: {fails}" if fails else ""))
sys.exit(1 if fails else 0)
