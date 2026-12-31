"""SOP-25/27 follow-up, exact and independent of both panel scripts."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, permutations

count = 0


def check(value, name):
    global count
    if not value:
        raise ArithmeticError(name)
    count += 1


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def metric(x, y, w):
    return dot(sub(x, y), tuple(a*b for a, b in zip(sub(x, y), w, strict=True)))


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def frames():
    counts = Counter()
    for signs in product((-1, 1), repeat=4):
        keys = tuple((s, 0) if i < 2 else (0, s) for i, s in enumerate(signs))
        g = [[dot(x, y) for y in keys] for x in keys]
        check(sum(v*v for row in g for v in row) == 8, "tight")
        unique = sum(row.count(1) == 1 for row in g)
        counts[unique] += 1
        check(unique == sum(keys.count(x) == 1 for x in keys), "duplicate fibers")
        check(all(sum(abs(v) == 1 for v in row) == 2 for row in g), "projective quotient")
        for a, b in ((1, 0), (F(3, 5), F(4, 5))):
            extended = [(a*x-b*y, b*x+a*y, 0, 0) for x, y in keys]
            check([[dot(x, y) for y in extended] for x in extended] == g, "basis and padding")
            for w in ((1,)*4, (7, 2, 3, 4)):
                check(sum(sum(metric(x, y, w) == 0 for y in extended) == 1
                          for x in extended) == unique, "positive metric")
    check(counts == {0: 4, 2: 8, 4: 4}, "frame split")
    print("signed singleton counts 0/2/4 across 16 sign assignments:", *(counts[i] for i in (0, 2, 4)))


def paths():
    a, b = (1, 0, 2), (0, 2, 1)

    def compose(p, q):
        return tuple(q[i] for i in p)

    def inverse(p):
        return tuple(p.index(i) for i in range(3))

    def rename(p, r):
        return compose(compose(inverse(r), p), r)

    ab, ba = compose(a, b), compose(b, a)
    check(ab == (2, 0, 1) and ba == (1, 2, 0), "order")
    check(inverse(ab) == ba and compose(ab, ba) == (0, 1, 2), "inverse")
    for r in permutations(range(3)):
        x, y = rename(a, r), rename(b, r)
        check(compose(x, y) == rename(ab, r) and compose(y, x) == rename(ba, r), "renaming")
        check(all(i != j for i, j in zip(compose(x, y), compose(y, x))), "noncommutation")
        for n in (2, 5):
            u = tuple(range(n))
            v = tuple(range(n, 2*n))
            check(tuple(i+j for i, j in zip(u, v)) == tuple(i+j for i, j in zip(v, u)),
                  "additive quotient")
    words = ("", "A", "B", "AB", "BA", "ABAB", "ABABABAB")
    pairs = []
    for word in words:
        p = (0, 1, 2)
        for t in word:
            p = compose(p, a if t == "A" else b)
        pairs.append(p[:2])
    # Same observed binding and query in two equally likely worlds. Choice 3 abstains.
    gains = tuple(tuple(sum(0 if z == 3 else (1 if z == i else -1) for i in pair)
                        for z in range(4)) for pair in pairs)
    hist = Counter(sum(row[z] for row, z in zip(gains, policy))
                   for policy in product(range(4), repeat=len(words)))
    check(max(hist) == 0 and hist[0] == 3**7 and sum(hist.values()) == 4**7, "dual bound")
    check(all(i != j for i, j in pairs), "manifest separates worlds")
    print("six renamings pass, inverse AB=BA, 16384 paired policies, best utility", max(hist),
          "maximizers", hist[0], "trusted-world upper bound", 2*len(pairs))


def rank(rows):
    m = [list(map(F, row)) for row in rows]
    r = 0
    for j in range(len(m[0])):
        pivot = next((i for i in range(r, len(m)) if m[i][j]), None)
        if pivot is None:
            continue
        m[r], m[pivot] = m[pivot], m[r]
        c = m[r][j]
        m[r] = [v/c for v in m[r]]
        for i in range(r+1, len(m)):
            m[i] = [u-m[i][j]*v for u, v in zip(m[i], m[r])]
        r += 1
    return r


def contrast():
    examples = 0
    for n in (3, 4):
        for keys in (eye(n), tuple(tuple(2*x+1 for x in row) for row in eye(n))):
            for w in ((1,)*n, tuple(range(1, n+1))):
                linear = [tuple(2*x*t for x, t in zip(k, w)) for k in keys]
                biases = [dot(k, row)*F(-1, 2) for k, row in zip(keys, linear)]
                for p in range(n):
                    quotient = [sub(row, linear[p]) for row in linear]
                    check(rank(quotient) == n-1, "contrast rank")
                    for q in product((-1, 0, F(1, 2), 1), repeat=n):
                        dist = [metric(q, k, w) for k in keys]
                        scores = [dot(q, row)+v-biases[p] for row, v in zip(quotient, biases)]
                        check(scores == [dist[p]-v for v in dist], "exact gaps")
                        examples += 1
    print(examples, "affine gap checks, all references, ranks 2 and 3")


if __name__ == "__main__":
    frames()
    paths()
    contrast()
    print("PASS", count, "exact why-peel checks")
