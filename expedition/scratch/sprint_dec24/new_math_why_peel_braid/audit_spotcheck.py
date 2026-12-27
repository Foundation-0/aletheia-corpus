"""Independent cross-check of headline claims. Written fresh from the report's
mathematical definitions; shares no code with the deliverable verifier."""
import json, itertools, sys
from math import gcd
from fractions import Fraction
from collections import Counter

DEL = '[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_math_why_peel_braid/deliverable'
results = []
def check(name, ok, detail=''):
    results.append((name, bool(ok), detail))
    print(('PASS' if ok else 'FAIL'), name, detail)

# ---------- helpers (own implementations) ----------
def prim(v):
    g = 0
    for x in v: g = gcd(g, abs(x))
    if g == 0: return tuple(v)
    w = tuple(x // g for x in v)
    for x in w:
        if x: return w if x > 0 else tuple(-y for y in w)
    return w

def path_peak(n):
    a, b = 0, 1
    for _ in range(n): a, b = b, a + b
    return 2 * a

def score(rows, n):
    """count = |intersection-closure|; peak = max h(a)*|a| over closed a, |a|>=2, h(a)>=2."""
    full = (1 << n) - 1
    rs = [r & full for r in rows[:n]]
    closed = {full}
    for r in set(rs):                      # one pass suffices (induction on rows)
        closed |= {a & r for a in closed}
    peak = 0
    for a in closed:
        if a.bit_count() >= 2:
            h = sum(1 for x in rs if x & a == a)
            if h >= 2: peak = max(peak, h * a.bit_count())
    return len(closed), peak

def bin_words(limit, legal):
    out = [x for x in range(1 << 20) if legal(x)][:limit]
    return out

def bin_graph(words, legal_pred):
    """Horizon-free edge: disjoint and union satisfies the language predicate."""
    return [sum(1 << j for j, y in enumerate(words)
                if not x & y and legal_pred(x | y)) for x in words]

def num_words(caps, limit, ost=True):
    words = [()]
    for cap in caps:
        words = [w + (i,) for i in range(cap + 1) for w in words
                 if not (ost and i == cap and w and w[-1])][:limit]
        if len(words) == limit: break
    return words

def num_graph(caps, limit, ost=True):
    words = num_words(caps, limit, ost)
    active = caps[:len(words[0])]
    def edge(x, y):
        last = 0
        for i, j, d in zip(x, y, active):
            if i + j > d or (ost and i + j == d and last): return False
            last = i + j
        return True
    return [sum(1 << j for j, y in enumerate(words) if edge(x, y)) for x in words]

# ---------- (d) gauge invariance / Reed-Muller coordinates ----------
ok = all(((v ^ a ^ u) ^ (w ^ b ^ u) ^ (w ^ c ^ v)) == (a ^ b ^ c)
         for a, b, c, u, v, w in itertools.product((0, 1), repeat=6))
check('d1 sign_triangle identity (64 Bool cases)', ok)
ok = all((a ^ (1 - b) ^ c) != (a ^ b ^ c) for a, b, c in itertools.product((0, 1), repeat=3))
check('d2 independent_flip obstruction (8 cases)', ok)
ok = all(sum((1 << i) - 1 for i in range(k)) + k + 1 == (1 << k) for k in range(20))
check('d3 quotient_rank: checkCount(k)+k+1 = 2^k (k=0..19)', ok)

# ---------- (c) line-all-even sets, independent coset-count checker ----------
def lae_violations(points):
    """Report definition: |X_u| even for every nonzero direction u, where X_u =
    occupied cosets mod R u. Directions not realized by any pair give |X_u|=|S|
    (even). For realized directions, count coset classes via union-find."""
    n = len(points)
    if n % 2: return [('ODD-SIZE', n)]
    pairdir = {}
    for i in range(n):
        for j in range(i):
            d = tuple(a - b for a, b in zip(points[i], points[j]))
            if any(d):
                u = prim(d)
                pairdir.setdefault(u, []).append((i, j))
    bad = []
    for u, pairs in pairdir.items():
        parent = list(range(n))
        def find(x):
            while parent[x] != x: parent[x] = parent[parent[x]]; x = parent[x]
            return x
        for i, j in pairs: parent[find(i)] = find(j)
        k = len({find(i) for i in range(n)})
        if k % 2: bad.append((u, k))
    return sorted(bad)

def span_rank(points):
    if not points: return 0
    p0 = points[0]
    rows = [[Fraction(c) for c in tuple(a - b for a, b in zip(p, p0))] for p in points[1:]]
    rank = 0; col = 0
    d = len(points[0])
    while col < d:
        piv = next((r for r in range(rank, len(rows)) if rows[r][col] != 0), None)
        if piv is None: col += 1; continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        pv = rows[rank][col]
        rows[rank] = [x / pv for x in rows[rank]]
        for r in range(len(rows)):
            if r != rank and rows[r][col] != 0:
                f = rows[r][col]
                rows[r] = [x - f * y for x, y in zip(rows[r], rows[rank])]
        rank += 1; col += 1
        if rank == len(rows): break
    return rank

s = [tuple(map(int, l.split())) for l in open(DEL + '/census/control34.txt').read().splitlines()]
check('c1 control34: 34 distinct points', len(s) == len(set(s)) == 34)
v = lae_violations(s)
check('c2 control34 LAE (independent coset count)', not v, str(v[:3]))
check('c3 control34 spans R^3', span_rank(s) == 3)

a = [(x - 3, y) for x, y, z in s if z == 0]
b = [(x - 3, y) for x, y, z in s if z == 1]
check('c4 layer structure: z=2 layer equals z=0 layer',
      sorted(a) == sorted((x - 3, y) for x, y, z in s if z == 2), f'|a|={len(a)} |b|={len(b)}')
check('c5 middle layer b alone is LAE', not lae_violations(b))

sizes = {}
for r in range(1, 7):
    d = [tuple(sg * int(i == j) for i in range(r)) for j in range(r) for sg in (-1, 1)]
    pts = [(*p, *([0] * r)) for p in b] + [(*p, *vv) for vv in d for p in a]
    sizes[r] = len(pts)
    ok = len(pts) == 18 + 16 * r and not lae_violations(pts) and span_rank(pts) == r + 2
    check(f'c6 lift r={r} (d={r+2}): size {len(pts)} = 16d-14 = {16*(r+2)-14}, LAE, spanning', ok)
check('c7 formula 16d-14 for d=3..8', [sizes[r] for r in range(1, 7)] == [16 * d - 14 for d in range(3, 9)],
      str([sizes[r] for r in range(1, 7)]))
rc = json.load(open(DEL + '/receipt.json'))
check('c8 receipt sphere_sizes match 16d-14 (d=3..8)',
      [rc['geometry']['sphere_sizes'][str(r)] for r in range(1, 7)] == [16 * d - 14 for d in range(3, 9)])

# noncentral involution realizability: sign patterns map centered control to itself
pts3 = [(x - 3, y, z - 1) for x, y, z in s]
S = set(pts3)
grp = rc['geometry']['group']
ok = len(grp) == 4 and all(tuple(sg * c for sg, c in zip(g, p)) in S for g in grp for p in pts3) \
     and all(g != (-1, -1, -1) for g in grp)
check('c9 noncentral involution group C2xC2 realizes on control (4 patterns, none central)', ok, str(grp))

# projective counterexample: non-affine image fails LAE with 380 odd directions
scale = 1
for x, _, _ in s: scale *= 10 + x
proj = [tuple(x * (scale // (10 + p[0])) for x in p) for p in s]
bad = lae_violations(proj)
check('c10 projective (non-affine) image breaks LAE: 380 odd dirs, first (1,-4,-1)',
      len(bad) == 380 and bad[0][0] == (1, -4, -1), f'got {len(bad)}, first {bad[0][0] if bad else None}')

# ---------- (b) Ostrowski effective digit cap ----------
buckets = Counter()
mismatch = []
for ds in itertools.product(range(1, 4), repeat=6):
    index = next((i for i, dd in enumerate(ds) if dd > 1), None)
    pred = None if index is None else max(4, 1 + path_peak(index + 2) // 2)
    g = num_graph(ds, pred or 21)
    observed = next((n for n in range(4, len(g) + 1) if len(set(score(g, n))) > 1), None)
    buckets[str(pred)] += 1
    if observed != pred: mismatch.append((ds, pred, observed))
check('b1 Ostrowski first-failure cutoff = predicted for all 729 digit lists',
      not mismatch, f'mismatches={mismatch[:3]}')
check('b2 bucket counts {4:702, 6:18, 9:6, 14:2, None:1}',
      dict(buckets) == {'4': 702, '6': 18, '9': 6, '14': 2, 'None': 1}, str(dict(buckets)))
radok = True
for m in range(1, 21):
    for name, digits, ost in [('metallic', [m] * 6, True),
                              ('constant_cf', ([m - 1] if m > 1 else []) + [m] * 6, True),
                              ('integer_radix', [m] * 6, False)]:
        cnt, pk = score(num_graph(digits, 4, ost), 4)
        if (cnt == pk) != (m == 1): radok = False
check('b3 effective digit cap = 1 iff peak=count at n=4 (m=1..20, 3 families)', radok)
lateok = True
for j in range(2, 14):
    n = path_peak(j + 2) // 2 + 1
    cnt, pk = score(num_graph([1] * j + [2], n), n)
    if not (cnt == path_peak(j) and pk >= 2 * n): lateok = False
check('b4 late-digit control j=2..13 (count=path_peak(j), peak>=2n)', lateok)

# ---------- (a) binary factorial zero-padded language classification ----------
k3 = lambda x: not x & (x >> 1) & (x >> 2)
lucas = lambda x: (not x & (x >> 1)) and (x & 7).bit_count() <= 1
sep5 = lambda x: all(not x & (x >> i) for i in range(1, 5))
goldp = lambda x: not x & (x >> 1)
charts = {
    'gold': bin_graph(bin_words(128, goldp), goldp),
    'lucas': bin_graph(bin_words(128, lucas), lucas),
    'binary': bin_graph(bin_words(128, lambda x: True), lambda x: True),
    'tribonacci': bin_graph(bin_words(128, k3), k3),
    'plastic': bin_graph(bin_words(128, sep5), sep5),
    'pell': num_graph([1] + [2] * 10, 128),
    'ternary': num_graph([2] * 8, 128, False),
    'decimal': num_graph([9] * 8, 128, False),
}
names = ['gold', 'lucas', 'binary', 'ternary', 'decimal', 'pell', 'tribonacci', 'plastic']
eq, at32, at4 = {}, {}, {}
for nm in names:
    g = charts[nm]
    hits = [n for n in range(4, 129) if (lambda cp: cp[0] == cp[1])(score(g, n))]
    eq[nm] = len(hits)
    at32[nm] = score(g, 32)
    at4[nm] = score(g, 4)
    if nm in ('tribonacci', 'plastic'): eq[nm + '_hits'] = hits
check('a1 equal-cutoff counts gold,lucas,binary,ternary,decimal,pell = 125,0,125,0,0,0',
      [eq[n] for n in names[:6]] == [125, 0, 125, 0, 0, 0], str([eq[n] for n in names[:6]]))
check('a2 tribonacci exceptions == [4], plastic exceptions == [7..11]',
      eq['tribonacci_hits'] == [4] and eq['plastic_hits'] == [7, 8, 9, 10, 11],
      f"trib={eq['tribonacci_hits']} plastic={eq['plastic_hits']}")
check('a3 ONLY free binary & Zeckendorf(gold) hit peak=count at ALL 125 cutoffs',
      eq['gold'] == 125 and eq['binary'] == 125 and all(eq[n] < 125 for n in names if n not in ('gold', 'binary')))
check('a4 at32 peaks == [26,36,32,144,340,77,40,20]',
      [at32[n][1] for n in names] == [26, 36, 32, 144, 340, 77, 40, 20],
      str([at32[n] for n in names]))
# all-cutoff control values for binary and gold
bok = all(score(charts['binary'], n) == ((1 << ((n - 1).bit_length())),) * 2 for n in range(4, 129))
gok = True
for n in range(4, 129):
    d = bin_words(n, goldp)[n - 1].bit_length()
    if score(charts['gold'], n) != (path_peak(d), path_peak(d)): gok = False
check('a5 binary: score(n) = (2^d, 2^d) with d=bitlength(n-1), all n=4..128', bok)
check('a6 gold: score(n) = (path_peak(d), path_peak(d)), all n=4..128', gok)

print()
fails = [r for r in results if not r[1]]
print(f'TOTAL {len(results)} checks, {len(fails)} failures')
sys.exit(1 if fails else 0)
