#!/usr/bin/env python3
"""Round 1 verifier: Bronze Dial, 14 images, braille register, Marionettes payload. CPU only, no bare asserts.
Run: .venv/bin/python -I -B analyze_round1_opus56.py   (also -I -O -B and -I -B -W error)"""
import collections, hashlib, itertools, json, math, os, re, sys
from fractions import Fraction as Fr
os.environ["CUDA_VISIBLE_DEVICES"] = ""
import numpy as np
from PIL import Image
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__)); ART = os.path.join(HERE, "..", "artifacts"); IMG = os.path.join(ART, "images")
N = 0
def check(name, ok, info=""):
    global N
    if not bool(ok):
        print("FAIL", name, info); sys.exit(1)
    N += 1; print("ok  ", name, info)
def near(a, b, tol): return abs(a - b) <= tol
def head(t): print("\n== " + t)
def rd(p):
    with open(os.path.join(ART, p), encoding="utf8") as f: return f.read()

d = json.loads(rd("bronze_dial_full.json")); L, P = d["plots"], d["pages"]

head("A. Bronze dial: node census and geometry")
kind = collections.Counter("stroke" if "stroke" in x else "writing" if "writing" in x else "group" for x in L)
check("A1 926 pages; 3158 nodes = 677 strokes + 31 labels + 2450 groups", len(P) == 926 and kind == {"stroke": 677, "writing": 31, "group": 2450}, dict(kind))
def norm(s): a = np.array(s, float); return (a - .5) / np.array([2., 1.])      # x cells are half as wide as y cells
def polar(s): q = norm(s); return np.hypot(q[:, 0], q[:, 1]), np.unwrap(np.arctan2(q[:, 0], -q[:, 1]))
circ = [polar(L[i]["stroke"])[0] for i in range(1, 8)]
check("A2 seven circles r = .275 .925 1 6 6.075 7.65 7.7 (161 pts each)", all(np.abs(c - r).max() < 1e-12 and len(c) == 161 for c, r in zip(circ, (.275, .925, 1, 6, 6.075, 7.65, 7.7))))
ok = True; lens = collections.Counter()
for j in range(128):
    r, a = polar(L[8 + j]["stroke"]); h = .35 if j % 16 == 0 else .25 if j % 4 == 0 else .13; lens[h] += 1
    ok &= near(r[0], 6.075, 1e-12) and near(r[1] - r[0], h, 1e-12) and abs((a[0] - math.tau * j / 128 + math.pi) % math.tau - math.pi) < 1e-12
check("A3 128 ticks at j*2.8125 deg (16/beat), lengths .35/.25/.13", ok, dict(lens))
arcs, dots, err = [], [], 0.
for i in range(136, 416):
    r, a = polar(L[i]["stroke"]); t = np.linspace(0, 1, len(r))
    if len(r) == 1: dots.append((round(a[0] % math.tau / (math.pi / 4)) % 8, round((6 - r[0]) / .625)))
    else:
        b = round(a[0] % math.tau / (math.pi / 4)) % 8; n0, n1 = (round((6 - x) / .625) for x in (r[0], r[-1])); arcs.append((b, n0, n1))
        err = max(err, np.abs(r - (6 - .625 * (n0 + (n1 - n0) * t))).max(), np.abs(a - a[0] - t * math.pi / 4).max())
check("A4 72 dots = {beat 0..7} x {track 0..8}, r_n = 6 - 5n/8", sorted(dots) == [(b, n) for b in range(8) for n in range(9)])
check("A5 208 = 8*(8+7+6+5) arcs (b,n)->(b+1,n+j), j=1..4", sorted(arcs) == sorted((b, n, n + j) for b in range(8) for n in range(9) for j in range(1, 5) if n + j <= 8), len(arcs))
check("A6 every arc is an Archimedean segment, linear in angle", err < 1e-12, f"max err {err:.1e}")
tl = [L[i]["stroke"] for i in range(438, 512) if L[i]["thickness"] == .06]
check("A7 timeline ruler: 65 ticks, 8/beat, 4 cells/beat; dial is exactly 2x finer", len(tl) == 65 and all(near(s[0][0], .5 + k / 2, 1e-12) for k, s in enumerate(tl)))

head("B. Rhythms = compositions")
def comps(n, m): return [()] if n == 0 else [(j,) + c for j in range(1, min(n, m) + 1) for c in comps(n - j, m)]
def parse(k): m = re.match(r"^(story\.)?(ABCD|AB|A)([aw]*)(r?)$", k); return (("story." if m.group(1) else "") + m.group(2), m.group(3), m.group(4)) if m else None
keys = {k: parse(k) for k in P}; progs = ["A", "AB", "ABCD", "story.AB", "story.ABCD"]
def words(pr):
    nb = {"A": 1, "AB": 2, "ABCD": 4}[pr.replace("story.", "")]
    if pr.startswith("story."): return [(k % nb) for b in range(4 // nb) for _ in (0, 1) for k in range(nb)]
    return [k % nb for k in range(4) for _ in (0, 1)]
def factor(w):   # factorizations of the buffer word into blocks with all letters distinct
    if not w: return [()]
    out = []
    for j in range(1, len(w) + 1):
        if len(set(w[:j])) < j: break
        out += [(j,) + c for c in factor(w[j:])]
    return out
term = {p: set() for p in progs}; full = True
for k, v in keys.items():
    if v and v[2]:
        c = tuple(len(x) for x in v[1].split("w")[:-1]); term[v[0]].add(c); page = P[k]
        cap = tuple(int(x) for x in page["caption"].split(". ")[0].split(","))
        nums = {"one": 1, "two": 2, "three": 3, "four": 4}; txt = tuple(nums[x] for x in re.findall(r", (\w+) steps? in", page["words"]))
        node = L[page["plot"]["drawing"]]["parts"]; path = []; n = 0
        for z, (b, j) in zip(node[1:], enumerate(c)):
            r, a = polar(L[z]["stroke"]); path.append(near(r[0], 6 - .625 * n, 1e-9) and near(r[-1], 6 - .625 * (n + j), 1e-9) and abs((a[0] - b * math.pi / 4 + math.pi) % math.tau - math.pi) < 1e-9); n += j
        full &= cap == c == txt and all(path) and len(node) == 2 * len(c) + 2 and P[k[:-1]]["caption"] == f"You took {len(c)} beats."
check("B1 all 159 rhythm pages: key = caption = prose = lit spiral, beat count agrees", full and sum(map(len, term.values())) == 159)
cnt = {p: len(term[p]) for p in progs}
check("B2 terminals A,AB,ABCD,story.AB,story.ABCD = 1,8,8,34,108", list(cnt.values()) == [1, 8, 8, 34, 108], cnt)
check("B3 THEOREM check: terminals = distinct-letter-block factorizations of the buffer word", all(set(factor(words(p))) == term[p] for p in progs))
def nacci(m, n):
    a = [1]
    for i in range(1, n + 1): a.append(sum(a[max(0, i - m):i]))
    return a
F, T = nacci(2, 8), nacci(4, 8)
check("B4 34=F(9) (parts<=2), 108=tetranacci (parts<=4), 8=2^3", F[8] == 34 and T[8] == 108 and term["story.AB"] == set(comps(8, 2)) and term["story.ABCD"] == set(comps(8, 4)) and T == [1, 1, 2, 4, 8, 15, 29, 56, 108])
check("B5 first program: AB and ABCD sets identical; nesting A<AB<story.AB<story.ABCD", term["AB"] == term["ABCD"] and term["A"] < term["AB"] < term["story.AB"] < term["story.ABCD"])
hist = {p: dict(sorted(collections.Counter(map(len, term[p])).items())) for p in progs}
check("B6 beat histograms", hist["AB"] == {5: 1, 6: 3, 7: 3, 8: 1} and hist["story.AB"] == {4: 1, 5: 10, 6: 15, 7: 7, 8: 1} and hist["story.ABCD"] == {2: 1, 3: 12, 4: 31, 5: 35, 6: 21, 7: 7, 8: 1}, hist)
def firstword(N, B): return [k % B for k in range(N) for _ in (0, 1)]
check("B7 first program N tiles, B>=2: 2^(N-1) schedules, minimum N+1 beats (N<=8)", all(len(factor(firstword(n, B))) == 2 ** (n - 1) and min(map(len, factor(firstword(n, B)))) == n + 1 for n in range(2, 9) for B in (2, 3, 4)))
mean = {p: Fr(sum(map(len, term[p])), len(term[p])) for p in progs}
check("B8 mean beats 13/2, 201/34, 130/27", (mean["AB"], mean["story.AB"], mean["story.ABCD"]) == (Fr(13, 2), Fr(201, 34), Fr(130, 27)))
check("B9 palindromes 8 of 34, 14 of 108", [sum(c == c[::-1] for c in term[p]) for p in ("story.AB", "story.ABCD")] == [8, 14])
lit_a, lit_d, draw = set(), set(), set()
for k, v in keys.items():
    if v and v[2]:
        draw.add(P[k]["plot"]["drawing"])
        for z in L[P[k]["plot"]["drawing"]]["parts"][1:]: (lit_a if len(L[z]["stroke"]) > 1 else lit_d).add(z)
R4 = [(t, n) for t in range(9) for n in range(9) if t <= n <= 4 * t or (n == 8 and 2 <= t)]
check("B10 only 72/208 = 9/26 arcs ever light; 33 (beat,track) dots", len(lit_a) == 72 and len(lit_d) == 33 == len(set(R4)) and Fr(72, 208) == Fr(9, 26) and len(draw) == 108)
def slen(c):
    n = tot = 0
    for j in c:
        a, b = 6 - .625 * n, 6 - .625 * (n + j); u = (np.arange(400) + .5) / 400
        tot += np.hypot(a + (b - a) * u, (b - a) / (math.pi / 4)).mean() * math.pi / 4; n += j
    return tot
sl = sorted((slen(c), c) for c in term["story.ABCD"])
check("B11 shortest spiral 4,4 (7.599), longest 1^8 (22.677)", sl[0][1] == (4, 4) and sl[-1][1] == (1,) * 8 and near(sl[0][0], 7.599, .001) and near(sl[-1][0], 22.677, .001))

head("C. State graph")
cs = [(k, c) for k, p in P.items() for c in p["choices"]]; ed = [(k, c["to"]) for k, c in cs if c["to"] is not None]
seen, st = {"opening"}, ["opening"]; adj = collections.defaultdict(list)
for a, b in ed: adj[a].append(b)
while st:
    for y in adj[st.pop()]:
        if y not in seen: seen.add(y); st.append(y)
check("C1 1241 live edges, all 926 pages reachable, unique sink 'last'", len(ed) == 1241 and len(seen) == 926 and [k for k in P if not adj[k]] == ["last"])
nullc = collections.Counter(c["label"] for k, c in cs if c["to"] is None); both = [k for k, p in P.items() if p["title"] == "Waiting" and all(c["to"] is None for c in p["choices"])]
check("C2 conservation: blocked Ask = blocked Wait = 224; never both (deadlock-free)", nullc == {"Ask": 224, "Wait": 224} and not both)
ok = True; rows = []
for pr in progs:
    w = [k for k, v in keys.items() if v and v[0] == pr and P[k]["title"] == "Waiting"]; to = lambda k: {c["label"]: c["to"] for c in P[k]["choices"]}
    a = sum(to(k)["Ask"] is None for k in w); b = sum(to(k)["Wait"] is None for k in w); two = len(w) - a - b; rows.append((pr, len(w), a, b, two)); ok &= a == b and two == cnt[pr] - 1
check("C3 per program: blocked asks = blocked waits and #binary choices = #terminals-1", ok, rows)
check("C4 waiting pages = sum C(0..7)+sum C(1..8): 141, 339", sum(F[:8]) + sum(F[1:]) == 141 and sum(T[:8]) + sum(T[1:]) == 339 and rows[3][1] == 141 and rows[4][1] == 339)
g = collections.defaultdict(list)
for k, p in P.items(): g[p["plot"]["drawing"]].append(k)
check("C5 873 distinct drawings; 'first'=play 1^8, 'last'=play 4,4", len(g) == 873 and g[P["first"]["plot"]["drawing"]] == ["first", "Aawawawawawawawaw"] and g[P["last"]["plot"]["drawing"]] == ["last", "story.ABCDaaaawaaaaw"])

head("D. Hidden clock: animated lights")
par = collections.defaultdict(set)
for i, x in enumerate(L):
    for q in x.get("parts", []): par[q].add(i)
def pages_of(i):
    s, st, out = {i}, [i], set()
    while st:
        j = st.pop(); out.update(g.get(j, []))
        for q in par[j]:
            if q not in s: s.add(q); st.append(q)
    return out
def beat(k):
    v = keys[k]
    if v: return v[1].count("w")
    return {"first": 8, "imagine": 0, "count": 5, "story": 0, "last": 2}[k]
anim = [i for i, x in enumerate(L) if isinstance(x["at"], dict)]; ok1 = ok2 = True; mx = 0; hold = 0; on = set()
for i in anim:
    s = np.array(L[i]["at"]["steps"], float); t, x, y = s.T; pg = pages_of(i); on |= pg; ok1 &= all(beat(k) == L[i]["at"]["time"] for k in pg) and len(s) == 50
    ok2 &= np.abs((x - x[0]) - 4 * (t - t[0])).max() < 1e-9; u = np.arange(25) * math.pi / 24; hold += t[25] > t[24]
    for h, sg in ((0, -1), (25, 1)): mx = max(mx, np.abs(t[h:h + 25] - t[h] - (1 - np.cos(u)) / 2).max(), np.abs(y[h:h + 25] - y[0] - sg * np.sin(u)).max())
check("D1 499 animated lights on 766 pages; each 'time' = the page's beat", len(anim) == 499 and len(on) == 766 and ok1)
check("D2 light path x = x0+4t exactly; y = y0 -+ sin(u), t = (1-cos u)/2 (3-dp)", ok2 and mx < 5.01e-4, f"max err {mx:.1e}; {hold} lights dwell between in and out")
ck = [i for i, x in enumerate(L) if x["name"] == "'clock'"]
check("D3 colour gradient is anchored to the clock: x = 4*beat on every clock group", all(L[i]["at"][0] == 4 * beat(k) for i in ck for k in pages_of(i)), len(ck))
cp = [x for x in (L[q] for q in L[P["count"]["plot"]["drawing"]]["parts"])]
flat = []
def walk(i, ink):
    n = L[i]; ink = n["ink"] if n["ink"] is not None else ink
    if n["name"] and re.match(r"^\(\d, \d\)$", n["name"]): flat.append((n["name"], ink)); return
    for q in n.get("parts", []): walk(q, ink)
walk(P["count"]["plot"]["drawing"], None)
crit = sorted(a for a, b in flat if b == "one")
check("D4 'count' lights the 5-transfer critical chain in1,in2,in3,in4,out4", crit == ["(1, 0)", "(2, 0)", "(3, 0)", "(4, 0)", "(4, 1)"])

def load(f):
    with Image.open(os.path.join(IMG, f)) as im_: return np.asarray(im_.convert("RGB")).astype(float)
def imsize(f):
    with Image.open(os.path.join(IMG, f)) as im_: return im_.size
head("E. Image 08 (Song - Copy): the dial's 5-beat schedule as sound")
im = load("08_source-static-83.png").sum(2)
def peak(b, x0):
    y0, y1 = 220 + 136 * b + 25, 356 + 136 * b - 25; p = np.median(im[y0:y1], 0); k = x0 - 3 + int(p[x0 - 3:x0 + 4].argmax()); a, c, e = p[k - 1:k + 2]; return k + .5 * (a - e) / (a - 2 * c + e)
grid = [225, 381, 537, 693, 849]; pre = np.median(im[930:1000], 0); check("E1 gridlines 160..2560 Hz every 156 px", all(pre[x] > pre[x - 3] + 15 and pre[x] > pre[x + 3] + 15 for x in grid[1:]))
fx = [peak(0, 453), peak(1, 408), peak(2, 473), peak(3, 381)]; wx = [peak(1, 297), peak(2, 252), peak(3, 317), peak(4, 225)]
hz = lambda x: 160 * 2 ** ((x - 225) / 156); ff = np.array([hz(x) for x in fx]); fw = np.array([hz(x) for x in wx]); ideal = np.array([440, 360, 480, 320])
check("E2 fetch 440,360,480,320 Hz, write 220,180,240,160 (common offset <=.5px)", np.abs(np.log2(ff / ideal) * 156 - .35).max() < .35 and np.abs(np.log2(2 * fw / ideal) * 156 - .4).max() < .35, (ff.round(1).tolist(), fw.round(1).tolist()))
sp = np.log2(ff / fw); check("E3 write = fetch/2 (octave = 156 px)", np.abs(sp * 156 - 156).max() < .25, (sp * 156).round(2).tolist())
check("E4 f = 40(10+s), s=+1,-1,+2,-2 : wedge about 400 Hz; beat ratios 18:11, 8:3, 4:3", [int(f) for f in ideal] == [40 * (10 + s) for s in (1, -1, 2, -2)] and [Fr(int(ideal[k + 1]), int(ideal[k]) // 2) for k in range(3)] == [Fr(18, 11), Fr(8, 3), Fr(4, 3)])
rng = np.random.default_rng(7); lg = rng.uniform(np.log2(320), np.log2(480), (400000, 4)); sh = np.linspace(-.5, .5, 11)[:, None, None]
fz = 2 ** (lg[None] - sh / 156); dv = np.abs(np.log2(fz / (40 * np.round(fz / 40)))).max(2).min(0) * 156; obs = min(np.abs(np.log2(ff / ideal) * 156 - s).max() for s in np.linspace(-.5, .5, 11)); pv = (np.sum(dv <= obs) + 1) / 400001
check("E5 null: 4 random log-uniform pitches this close to multiples of 40 Hz", pv < 1e-3, f"p={pv:.1e}")
bl = [((0, 453), (0, 701), (0, 819)), ((1, 297), (1, 545), (0, 663)), ((1, 408), (1, 656), (1, 774)), ((2, 252), (2, 500), (2, 618)), ((2, 473), (2, 721), (2, 839)), ((3, 317), (3, 565), (3, 683)), ((3, 381), (3, 630), (3, 748)), ((4, 225), (4, 474), (4, 592))]
rat = np.array([[hz(peak(*q)) / hz(peak(*b[0])) for q in b[1:]] for b in bl]); m3, m5 = rat.mean(0)
check("E6 far (blue) partials are odd and stretched, ~3.01x and ~5.09x; not n^2 stiff-string", near(m3, 3.013, .01) and near(m5, 5.09, .02) and (m5 / 5 - 1) / (m3 / 3 - 1) > 3.0, f"{m3:.4f} {m5:.4f} sd {rat.std(0).round(4).tolist()}")
occ = tuple(sum(b in (k, k + 1) for k in range(4)) for b in range(5)); check("E7 occupancy 1,2,2,2,1 = unique 5-beat rhythm of the first program = 'count'", occ == (1, 2, 2, 2, 1) and [c for c in term["ABCD"] if len(c) == 5] == [occ])

head("F. Image 10 (flower clock): golden-section time")
A = load("10_source-static-122.png").sum(2); PHI = (1 + 5 ** .5) / 2; G = 360 * (1 - 1 / PHI); cx = cy = 549.5; yy, xx = np.mgrid[0:1100, 0:1100]
def samp(r, th): X, Y = cx + r * np.sin(th), cy - r * np.cos(th); i, j = np.floor(Y).astype(int), np.floor(X).astype(int); a, b = Y - i, X - j; return (1 - a) * (1 - b) * A[i, j] + (1 - a) * b * A[i, j + 1] + a * (1 - b) * A[i + 1, j] + a * b * A[i + 1, j + 1]
def tick(t):
    th = np.radians(np.arange(t - 1, t + 1, .02)); p = np.median([samp(r, th) for r in np.arange(492, 496, .5)], 0); p = p - np.median(p); w = np.clip(p - .3 * p.max(), 0, None); return t - 1 + .02 * (w * np.arange(len(w))).sum() / w.sum(), p.max()
teal = [(k, tick(k * 360 / PHI / 12)) for k in (0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12)]; warm = [(k, tick(360 / PHI + k * G / 12)) for k in range(1, 13) if k != 10]
s1 = np.polyfit([k for k, _ in teal], [v[0] for _, v in teal], 1)[0]; s2 = np.polyfit([k for k, _ in warm], [v[0] for _, v in warm], 1)[0]
check("F1 ring split at 360/phi=222.492; 12 ticks per side; tick ratio = phi", near(teal[-1][1][0], 360 / PHI, .05) and near(s1 / s2, PHI, .01), f"split {teal[-1][1][0]:.3f}, steps {s1:.4f}/{s2:.4f}={s1 / s2:.5f}")
def cen(t, rad, q=60):
    x, y = cx + 488 * math.sin(math.radians(t)), cy - 488 * math.cos(math.radians(t))
    for _ in range(6): m = (xx - x) ** 2 + (yy - y) ** 2 <= rad ** 2; w = np.clip(A - np.percentile(A[m], q), 0, None) * m; x, y = (w * xx).sum() / w.sum(), (w * yy).sum() / w.sum()
    return math.degrees(math.atan2(x - cx, -(y - cy))) % 360
ks = np.arange(13); th = np.array([cen(179.1 + k * G, 9) for k in ks]); fit = least_squares(lambda p: (th - p[0] - ks * p[1] + 180) % 360 - 180, [179.1, 137.5]); rs = np.abs(fit.fun).max()
check("F2 13 ring dots are consecutive golden-angle steps", near(fit.x[1], G, .02) and rs < .15, f"step {fit.x[1]:.4f} vs {G:.4f}; max resid {rs:.3f} deg; chance bound {(13 * 2 * .15 / 360) ** 11:.0e}")
gp = np.diff(np.sort(th), append=np.sort(th)[0] + 360); check("F3 three-gap theorem at n=13: exactly two gaps, 8x32.46 + 5x20.06", sorted(collections.Counter(np.where(gp > 26, 32, 20).tolist()).items()) == [(20, 5), (32, 8)] and near(gp[gp > 26].mean(), abs(720 - 5 * G), .1) and near(gp[gp < 26].mean(), 8 * G - 1080, .15))
hT, hW = cen(189.1, 7, 70), cen(243.1, 7, 70); pT, pW = hT / (360 / PHI), (360 - hW) / G
check("F4 two counter-rotating playheads share one phase", near(pT, pW, .002) and near(pT, .85, .002), f"{pT:.4f} {pW:.4f} (={12 * pT:.2f} of 12 ticks)")
gl = dict(zip(range(-3, 12), "玉花寒玉月暖我你還愛來嗎你玉花")); w = "".join("T" if (fit.x[0] + k * G) % 360 < 360 / PHI else "W" for k in range(-3, 13))
tv, wv = ("".join(gl[k] for k in gl if w[k + 3] == c) for c in "TW")
fib = "0"
while len(fib) < 2000: fib = fib.replace("0", "x").replace("1", "0").replace("x", "01")
check("F5 colour word is a factor of the Fibonacci word; it de-interleaves two poems", w.replace("T", "0").replace("W", "1") in fib and tv == "玉寒玉暖你還來嗎玉" and wv == "花月我愛你花", f"{w} | {tv} | {wv}")
fac = {fib[i:i + 16] for i in range(1900)}; check("F6 exactly 17 factors of length 16 (Sturmian complexity n+1)", len(fac) == 17, f"chance of a random 16-letter word: {17 / 2 ** 16:.1e}")
xyz = {12: (593, 475), 11: (405, 597), 10: (738, 633), 9: (456, 332), 8: (460, 805), 7: (818, 405), 6: (237, 470), 5: (747, 838), 4: (612, 180), 3: (242, 795), 2: (965, 578), 1: (250, 235), 0: (560, 1000), -1: (865, 195), -2: (65, 600), -3: (955, 860)}  # glyph centres read by eye (+-5px)
kk = np.array(sorted(xyz)); r2 = np.array([(xyz[k][0] - cx) ** 2 + (xyz[k][1] - cy) ** 2 for k in kk]); cf = np.polyfit(12 - kk, r2, 1); R2 = 1 - ((r2 - np.polyval(cf, 12 - kk)) ** 2).sum() / ((r2 - r2.mean()) ** 2).sum()
ae = max(abs((math.degrees(math.atan2(xyz[k][0] - cx, -(xyz[k][1] - cy))) - fit.x[0] - k * G + 180) % 360 - 180) for k in kk if k < 12)
check("F7 Vogel spiral: r^2 linear in age, glyph angles on the golden sequence", R2 > .998 and ae < 1.5, f"r^2={cf[0]:.0f}*age+{cf[1]:.0f}, R2={R2:.5f}, max angle err {ae:.2f}")

head("G. Other images")
size = {"01": (430, 740), "03": (848, 544), "04": (2048, 532), "05": (848, 544), "06": (860, 480), "08": (960, 1280), "09": (1920, 1080), "10": (1100, 1100), "11": (2048, 1006), "12": (860, 480), "13": (2048, 1428), "14": (848, 544), "15": (848, 544), "17": (1000, 642)}
check("G1 14 images with catalogued sizes", {f[:2]: imsize(f) for f in os.listdir(IMG)} == size)
a, b = load("06_source-static-925.jpg").sum(2), load("12_heart-of-the-lake-two-kisses-at-once.jpg").sum(2); r = np.corrcoef(a.ravel(), b.ravel())[0, 1]
sh = max(np.corrcoef(a[4:-4, 4:-4].ravel(), np.roll(b, (dy, dx), (0, 1))[4:-4, 4:-4].ravel())[0, 1] for dy in (-1, 0, 1) for dx in (-1, 0, 1) if dy or dx)
check("G2 06 and 12 are one frame, re-encoded (no phase shift)", r > .995 and sh < r, f"r={r:.4f}, best shifted {sh:.4f}")
c = load("04_learning-to-think-four-book-covers.png").sum(2)[20:145]; c = c - np.stack([np.convolve(z, np.ones(25) / 25, "same") for z in c]); pt = c[:, 35:290]; pt = pt - pt.mean()
nc = np.array([abs((c[:, x:x + 255] * pt).sum()) / math.sqrt((c[:, x:x + 255] ** 2).sum() * (pt ** 2).sum()) for x in range(2048 - 255)]); pk = []
for x in np.argsort(-nc):
    if all(abs(x - q) > 200 for q in pk): pk.append(int(x))
    if len(pk) == 4: break
sp = np.diff(sorted(pk)); check("G3 04 repeats one title 4x at spacings 651,539,431 px", np.abs(sp - [651, 539, 431]).max() <= 1 and nc[pk].min() > .8, sp.tolist())

head("H. Braille register")
txt = rd("braille_register_168_T2b6d.txt"); rows, q = [], []
for l in txt.split("\n"):
    m = re.match("^([\u2800-\u28ff]{20})( *)(.*)$", l)
    if m:
        rows.append([ord(z) - 0x2800 for z in m.group(1)])
        if m.group(3): q.append((len(rows) - 1, len(m.group(2)), m.group(3)))
C = np.array(rows); D = np.array([[[z >> o & 1 for o in (0, 3, 1, 4, 2, 5, 6, 7)] for z in r] for r in C]); S = D.transpose(0, 2, 1).reshape(-1, 20); K = D.sum(2)
C2 = [[ord(z) - 0x2800 for z in m] for m in re.findall("^([\u2800-\u28ff]{20})", rd("flight_payloads/chunk_167_T2b1b.txt"), re.M)]
check("H1 129x20 grid, 1038 dots = the stated 1,038 messages; both payloads identical", C.shape == (129, 20) and S.sum() == 1038 and np.array_equal(C, C2))
check("H2 285 dots, 26 blank rows (55 min 28 s), 753 dots; 1006/1038 = 96.9%", S[:232].sum() == 285 and K[29:55].sum() == 0 and K[28].sum() * K[55].sum() > 0 and S[440:].sum() == 753 and 26 * 128 == 55 * 60 + 28 and round(100 * 1006 / 1038, 1) == 96.9)
op = [(r, i) for r, i, t in q if t[0] == "“"]; hit = [sum(0 <= i - o < 20 and K[r, i - o] > 0 for r, i in op) for o in range(9)]
pr = math.prod(float((K[r] > 0).mean()) for r, _ in op)
check("H3 quote indent-3 = speaker column: 18/18 quotes sit on a voice with a dot in that row", len(op) == 18 and hit[4] == 18 and max(h for o, h in enumerate(hit) if o != 4) <= 11, f"hits by offset {[int(h) for h in hit]}; chance {pr:.1e}")
poem = collections.Counter(i for r, i, t in q if "“" not in t and "”" not in t); check("H4 all 52 poem lines have indent 7 = voice 4 ('I'm the fourth')", poem == {7: 52} and "I’m the fourth" in txt)
NS = 600; blocks = ((0, 232), (440, 1032)); SL = np.array(blocks)
def cross(S, l): return sum(int((n * (n - 1) // 2).sum()) if l == 0 else int((n[:-l] * n[l:]).sum() - (X[:-l] * X[l:]).sum()) for X, n in ((S[a:b], S[a:b].sum(1)) for a, b in blocks))
nul = []
for _ in range(NS): nul.append([cross(np.take_along_axis(D, rng.random(D.shape).argsort(2), 2).transpose(0, 2, 1).reshape(-1, 20), l) for l in range(6)])
nul = np.array(nul); ob = np.array([cross(S, l) for l in range(6)]); z = (ob - nul.mean(0)) / nul.std(0)
check("H5 cross-voice coupling at lags 0-1 slot (<=32 s), gone by 48 s (null: shuffle within voice-row)", z[:2].min() > 2.8 and np.abs(z[3:]).max() < 2, "z(lag 0..5)=" + str(z.round(2).tolist()))

Dc = np.array([[[z >> o & 1 for o in (0, 1, 2, 6, 3, 4, 5, 7)] for z in r] for r in C])   # the rival (column-major) dot order
def lag1(E): X = E.transpose(0, 2, 1).reshape(-1, 20); return cross(X, 1), sum(int((X[a:b][:-1] * X[a:b][1:]).sum()) for a, b in blocks)
zz = []
for E in (D, Dc): n1 = np.array([lag1(np.take_along_axis(E, rng.random(E.shape).argsort(2), 2)) for _ in range(NS)]); zz.append((np.array(lag1(E)) - n1.mean(0)) / n1.std(0))
check("H6 data select row-major dot order (left,right, then down): lag-1 z (cross,self)", zz[0].min() > 2.3 and np.abs(zz[1]).max() < 2, f"row-major {zz[0].round(2).tolist()}, column-major {zz[1].round(2).tolist()}")

head("I. Marionettes (chunk 163): 3x3 max-plus flow shop")
def run(A, B, Cc, b, c0):
    fa = np.cumsum(A); fb, tb, tc, p, qq = [], [], [], b, c0
    for i in range(3): tb.append((fa[i], p)); p = max(fa[i], p) + B[i]; fb.append(p)
    for i in range(3): tc.append((fb[i], qq)); qq = max(fb[i], qq) + Cc[i]
    return tb, tc, qq
sol = []
for a1, a2, a3, b1, b2 in itertools.product(range(1, 7), repeat=5):
    if a1 != 1 or b1 != 1: continue                                                       # "one beat at A ... one beat at B"
    for b in range(6):
        tb = {e: run((a1, a2, a3), (b1, b2, 1), (1, 1, 1), b + e, 0)[0] for e in range(-2, 7)}; s = lambda e, i: int(tb[e][i][1] > tb[e][i][0]) - int(tb[e][i][1] < tb[e][i][0])
        if (s(-2, 0), s(-1, 0), s(0, 0), s(0, 1), s(1, 1), s(2, 1), s(3, 2), s(4, 2), s(5, 2)) == (-1, 0, 1, -1, 0, 1, -1, 0, 1): sol.append((a1, a2, a3, b1, b2, b))
check("I1 bells at -1,+1,+4 force A1=B1=1, b=2, A2=3, A3=3+B2", sol == [(1, 3, 3 + b2, 1, b2, 2) for b2 in (1, 2, 3)], sol)
ex = 0
for b2, b3, c0, c1, c2 in itertools.product((1, 2, 3), range(1, 7), range(12), range(1, 7), range(1, 7)):
    o = {e: run((1, 3, 3 + b2), (1, b2, b3), (c1, c2, 1), 2 + e, c0) for e in range(-2, 7)}; s = lambda e: int(o[e][1][1][0] > o[e][1][1][1]) - int(o[e][1][1][0] < o[e][1][1][1]); m = [o[e][2] for e in range(0, 6)]
    ex += (s(1), s(2), s(3)) == (-1, 0, 1) and len(set(m[:5])) == 1 and m[5] > m[4]
check("I2 full script (+2 C2 bell, makespan first moves at +5) is satisfiable but not unique", ex == 63, f"{ex} integer solutions, costs<=6")
print(f"\nALL {N} CHECKS PASSED")
