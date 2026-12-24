"""Exploration (not part of the certificate): class maximum of the reset threshold at n = 7.

Class: a minimal connected family of transposition / 3-cycle letters plus one singular letter.
Families are enumerated through a hereditary condition: every letter must meet at least two
components of the family with that letter removed. Orbits under S_n are marked whole.
Tier 1: every family orbit x every idempotent rank-(n-1) letter, modulo Aut(family).
Tier 2: every family orbit x every rank-(n-1) letter, modulo Aut(family).
Tier 3 (optional, argv[2] == 'all'): every singular letter.
"""
import sys, time
from itertools import combinations, permutations, product

n = int(sys.argv[1]); tier = sys.argv[2] if len(sys.argv) > 2 else "2"
LET = [(i, j) for i, j in combinations(range(n), 2)]
for i, j, k in combinations(range(n), 3):
    LET += [(i, j, k), (i, k, j)]
IDX = {c: t for t, c in enumerate(LET)}
SUP = [frozenset(c) for c in LET]

def norm(c):
    if len(c) == 2:
        return tuple(sorted(c))
    m = c.index(min(c))
    return c[m:] + c[:m]

PERMS = list(permutations(range(n)))
IMG = [[IDX[norm(tuple(s[x] for x in c))] for c in LET] for s in PERMS]

def comps_meet(fam, skip, sup):
    parent = list(range(n))
    def f(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for t in fam:
        if t == skip:
            continue
        s = list(SUP[t])
        for y in s[1:]:
            a, b = f(s[0]), f(y)
            if a != b:
                parent[a] = b
    return len({f(x) for x in sup}) >= 2

def connected(fam):
    parent = list(range(n))
    def f(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for t in fam:
        s = list(SUP[t])
        for y in s[1:]:
            a, b = f(s[0]), f(y)
            if a != b:
                parent[a] = b
    return len({f(x) for x in range(n)}) == 1

t0 = time.time(); seen = set(); reps = []; labelled = 0
def dfs(fam, start):
    global labelled
    for e in range(start, len(LET)):
        new = fam + [e]
        if all(comps_meet(new, t, SUP[t]) for t in new):
            if connected(new):
                key = sum(1 << t for t in new)
                labelled += 1
                if key not in seen:
                    orbit = set()
                    for img in IMG:
                        orbit.add(sum(1 << img[t] for t in new))
                    seen.update(orbit)
                    reps.append((tuple(new), len(PERMS) // len(orbit)))
            else:
                dfs(new, e + 1)
dfs([], 0)
print("n", n, "labelled", labelled, "orbits", len(reps), f"{time.time()-t0:.0f}s", flush=True)

def perm_of(c):
    p = list(range(n))
    for x, y in zip(c, c[1:] + c[:1]):
        p[x] = y
    return p

def table(f):
    N = 1 << n; t = [0] * N
    for S in range(1, N):
        low = S & -S; b = low.bit_length() - 1
        t[S] = t[S ^ low] | (1 << f[b])
    return t

def rt(tabs):
    full = (1 << n) - 1; seen_ = bytearray(1 << n); seen_[full] = 1; fr = [full]; d = 0
    while fr:
        d += 1; nx = []
        for S in fr:
            for t in tabs:
                T = t[S]
                if not seen_[T]:
                    if T & (T - 1) == 0:
                        return d
                    seen_[T] = 1; nx.append(T)
        fr = nx
    return None

if tier == "1":
    letters = [tuple(b if x == a else x for x in range(n)) for a in range(n) for b in range(n) if a != b]
elif tier == "2":
    letters = [c for c in product(range(n), repeat=n) if len(set(c)) == n - 1]
else:
    letters = [c for c in product(range(n), repeat=n) if len(set(c)) < n]
ctab = {}
best = -1; wit = []; hist = {}; nonsync = 0; done = 0
for fam, aut_size in reps:
    auts = [s for s, img in zip(PERMS, IMG) if sorted(img[t] for t in fam) == sorted(fam)]
    pt = [table(perm_of(LET[t])) for t in fam]
    canon_seen = set()
    for c in letters:
        if aut_size > 1:
            key = min(tuple(s[c[sinv]] for sinv in inv) for s, inv in
                      ((s, [s.index(y) for y in range(n)]) for s in auts))
            if key in canon_seen:
                continue
            canon_seen.add(key)
        tc = ctab.get(c)
        if tc is None:
            tc = table(c)
            if len(ctab) < 300000:
                ctab[c] = tc
        r = rt(pt + [tc])
        if r is None:
            nonsync += 1; continue
        hist[r] = hist.get(r, 0) + 1
        if r > best:
            best, wit = r, [(fam, c)]
        elif r == best and len(wit) < 6:
            wit.append((fam, c))
    done += 1
    if done % 20 == 0:
        print("  progress", done, "/", len(reps), "best", best, f"{time.time()-t0:.0f}s", flush=True)
print("n", n, "tier", tier, "max reset", best, "n(n+1)/2-2", n * (n + 1) // 2 - 2, "(n-1)^2", (n - 1) ** 2,
      "nonsync", nonsync, "top hist", sorted(hist.items())[-5:],
      "witnesses", [([LET[t] for t in f], c) for f, c in wit], f"{time.time()-t0:.0f}s", flush=True)
