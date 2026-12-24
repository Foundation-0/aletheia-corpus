"""Exact verifier for REPORT_ERDOS23.md. Standard library only, integers and Fractions only.

Colours of a pair (x, y), possibly x = y, in a weighted graph without isolated vertices:
  1 edge, 2 nonadjacent with a common neighbour (includes x = y), 0 otherwise.
A certificate is a list of rooted cuts with positive multipliers and symmetric integer
matrices. The checks are (i) exact positive semidefiniteness of each matrix and
(ii) the sign of the combined row on every admissible colouring of five sampled points.
"""
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import comb


def need(ok, message):
    if not ok:
        raise RuntimeError("FAILED: " + message)


P5 = list(permutations(range(5)))
PAIRS = [(i, j) for j in range(5) for i in range(j)]

#@DATA49
#@DATA25
#@R1DATA


# ---------------------------------------------------------------- flag certificates
def bad(c5, a, b, c):
    t = tuple(sorted((a, b, c)))
    return t in ((1, 1, 1), (0, 1, 1)) or (c5 and t == (1, 2, 2))


def square(g, n):
    a = [[0] * n for _ in range(n)]
    k = 0
    for j in range(n):
        for i in range(j):
            a[i][j] = a[j][i] = g[k]
            k += 1
    return a


def canon(g, n):
    a = square(g, n)
    return max(tuple(a[p[i]][p[j]] for j in range(n) for i in range(j)) for p in permutations(range(n)))


def structures(c5):
    reps = [()]
    for n in range(1, 5):
        out = set()
        for g in reps:
            a = square(g, n)
            for row in product(range(3), repeat=n):
                if not any(bad(c5, a[i][j], row[i], row[j]) for j in range(n) for i in range(j)):
                    out.add(canon(g + row, n + 1))
        reps = sorted(out)
    return reps


def patterns(t, c5):
    r = []
    for c in range(27):
        q3 = (c % 3, c // 3 % 3, c // 9)
        if not (bad(c5, t[0], q3[0], q3[1]) or bad(c5, t[1], q3[0], q3[2]) or bad(c5, t[2], q3[1], q3[2])):
            r.append(q3)
    return {p: i for i, p in enumerate(r)}


def psd_rank(tri, name):
    """Exact symmetric elimination. A zero pivot must have a zero row."""
    n = len(tri)
    a = [[Q(tri[max(i, j)][min(i, j)]) for j in range(n)] for i in range(n)]
    rank = 0
    while a:
        p = a[0][0]
        need(p >= 0, name + " negative pivot")
        if p == 0:
            need(all(v == 0 for v in a[0]), name + " zero pivot with nonzero row")
            a = [r[1:] for r in a[1:]]
        else:
            rank += 1
            a = [[r[j] - r[0] * a[0][j] / p for j in range(1, len(a))] for r in a[1:]]
    return rank


def certificate(c5, f_inv, cuts, blocks, one, tau, thresh):
    """Return the exact combined row, one value for every admissible colouring."""
    pid = {}
    for t in {b[0] for b in blocks if b[0] != 'one'} | {c[0] for c in cuts}:
        need(not bad(c5, *t), "inadmissible root type")
        pid[t] = patterns(t, c5)
    mats = {}
    for t, tri in blocks:
        n = len(one) if t == 'one' else len(pid[t])
        need(len(tri) == n and all(len(r) == i + 1 for i, r in enumerate(tri)), "block shape")
        need(t not in mats, "duplicate block")
        print('  block', t, 'order', n, 'rank', psd_rank(tri, str(t)))
        mats[t] = tri
    need(tau >= 0 and all(c[2] > 0 for c in cuts), "cut multipliers")
    bycut = defaultdict(list)
    for t, s, lam in cuts:
        need(len(s) == len(pid[t]) and set(s) <= set('012'), "cut shape")
        bycut[t].append(([int(x) for x in s], lam))
    oid = {k: i for i, k in enumerate(one)}
    need(len(oid) == len(one), "one-root flags")
    values = {}
    for g in structures(c5):
        a = square(g, 5)
        total = Q(0)
        fives = 0
        acc = 0
        for p in P5:
            r0, r1, r2, x, y = p
            t = (a[r0][r1], a[r0][r2], a[r1][r2])
            if t in pid:
                i = pid[t][a[x][r0], a[x][r1], a[x][r2]]
                j = pid[t][a[y][r0], a[y][r1], a[y][r2]]
                for s, lam in bycut[t]:
                    acc -= 8 * lam
                    if a[x][y] == 1:
                        acc += f_inv * lam * (s[i] * s[j] + (2 - s[i]) * (2 - s[j]))
                if t in mats:
                    acc += mats[t][max(i, j)][min(i, j)]
            b, c, d, e = a[r0][r1], a[r0][r2], a[r0][x], a[r0][y]
            i = oid[min(b, c), max(b, c), t[2]]
            j = oid[min(d, e), max(d, e), a[x][y]]
            acc += mats['one'][max(i, j)][min(i, j)]
            if all(a[p[k]][p[(k + 1) % 5]] == 1 for k in range(5)):
                fives += 1
        if tau:
            total = 200 * tau * (120 * thresh - fives)
        values[g] = total + acc
    return values


def c7_colour(d):
    d %= 7
    return {0: 2, 1: 1, 2: 2, 3: 0}[min(d, 7 - d)]


def theorem_a():
    print('Theorem A: odd girth at least 7 implies F <= 1/49')
    v = certificate(True, 49, CUTS49, BLOCKS49, ONE49, 0, 0)
    need(len(v) == 127, "structure count 127")
    need(all(x <= 0 for x in v.values()), "combined row nonpositive")
    need(any(c[0] == (2, 2, 2) for c in CUTS49), "a cut at the always present root type")
    tight = {canon(tuple(c7_colour(w[i] - w[j]) for i, j in PAIRS), 5) for w in product(range(7), repeat=5)}
    need(all(v[g] == 0 for g in tight), "equality on the balanced seven-cycle")
    neg = [x for g, x in v.items() if g not in tight]
    need(len(tight) == 32 and max(neg) < 0, "strictness off the seven-cycle colourings")
    # sharpness: every two-colouring of the seven-cycle keeps a monochromatic edge
    need(min(sum(s[i] == s[(i + 1) % 7] for i in range(7)) for s in product((0, 1), repeat=7)) == 1, "C7 cut")
    print('  127 colourings, 32 tight, largest other value', max(neg), 'PASS')


def theorem_b():
    print('Theorem B: triangle-free and T <=', THRESH25, 'imply F <= 1/25')
    v = certificate(False, 25, CUTS25, BLOCKS25, ONE25, TAU25, THRESH25)
    need(len(v) == 279, "structure count 279")
    need(all(x < 0 for x in v.values()), "combined row strictly negative")
    need(THRESH25 > 60 * Q(7, 500) ** 3, "comparison with the Round 1 threshold")
    print('  279 colourings, largest value', max(v.values()), 'PASS')


# ---------------------------------------------------------------- Round 1 results
#@R1DEFS


#@R1MAIN


if __name__ == '__main__':
    theorem_a()
    theorem_b()
    print('Round 1: order-six obstruction, Theorems 1, 2, 3')
    round_one()
    print('ALL EXACT CHECKS PASSED')
