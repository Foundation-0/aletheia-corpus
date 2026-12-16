"""Exploration for Strike A (not the certified verifier)."""
from fractions import Fraction as F
from itertools import combinations, product
import sys

def triff(code):
    return all(any(len(set(t)) == 3 for t in zip(*tr)) for tr in combinations(code, 3))

def all_triff(n):
    words = list(product(range(3), repeat=n))
    out = []
    def ext(cur, start):
        out.append(tuple(cur))
        for i in range(start, len(words)):
            w = words[i]
            if all(any(len({a, b, c}) == 3 for a, b, c in zip(x, y, w)) for x, y in combinations(cur, 2)):
                cur.append(w); ext(cur, i + 1); cur.pop()
    ext([], 0)
    return [c for c in out if c]

def dist(x, y): return sum(a != b for a, b in zip(x, y))

for n in (1, 2, 3):
    cs = all_triff(n)
    mx = max(len(c) for c in cs)
    print("n", n, "codes", len(cs), "max size", mx)
    # sharpened row bound
    for rho in (F(1, 2), F(1, 3), F(1, 5)):
        worst = max(sum(rho ** dist(x, y) for y in c if y != x) for c in cs for x in c)
        print("   rho", rho, "max row", worst, "<= 2rho", worst <= 2 * rho)

# ---------------- moments ----------------
L2 = {0: 1, 1: 2, 2: 3}  # letters -> nonzero F_2^2 as ints
def moment(code, w, t):
    n = len(code[0]); tot = F(0)
    for v in product(range(4), repeat=n):
        s = 0
        for x in code:
            sg = sum(1 for a, b in zip(x, v) if b and L2[a] != b) & 1
            s += -w[x] if sg else w[x]
        m2 = (s * s.conjugate()).real
        tot += t ** sum(1 for b in v if b) * F(int(round(m2))) ** 2
    return tot
def ns(z): return int(round((z * z.conjugate()).real))
def check_sharp(code, w, t):
    n = len(code[0]); A = sum(ns(w[x]) for x in code); B2 = ns(sum(w[x] ** 2 for x in code))
    rho = (1 - t) / (1 + t)
    lhs = moment(code, w, t)
    orig = 9 * (2 + 2 * t) ** n * A * A
    al = 2 * (1 + 2 * rho) * (2 + 2 * t) ** n * A * A; be = (1 + 3 * t) ** n * B2
    D = lhs - al - be
    ok = D <= 0 or D * D <= 4 * al * be
    return lhs <= orig, ok, lhs / ((2 + 2 * t) ** n * A * A)
tetra = [(a, b, (a + b) % 3, (a - b) % 3) for a, b in product(range(3), repeat=2)]
fam = [c for n in (1, 2) for c in all_triff(n)] + [c for c in all_triff(3) if len(c) >= 5] + [tetra, [x + (0,) for x in tetra]]
for t in (F(1, 3), F(1, 2), F(1)):
    worst = F(0); allok = True; origok = True
    for c in fam:
        for w in (dict.fromkeys(c, 1), {x: (i + 1) * 1j ** i for i, x in enumerate(c)}):
            w = {k: complex(v) for k, v in w.items()}
            o, s, r = check_sharp(c, w, t)
            allok &= s; origok &= o; worst = max(worst, r)
    print("t", t, "orig ok", origok, "sharp ok", allok, "max ratio LHS/((2+2t)^n A^2)", worst, float(worst))
