"""Rational lower and upper certificates for MA_PROFILE.md.

Shift numerators adapted from Zehao Ma, https://doi.org/10.5281/zenodo.25010443
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), reordered by speed.
"""

from fractions import Fraction as F
from math import lcm

NUMS = {
    64: [0, 4, 7, 2, 5079, 2, 9808, 6, 4, 7, 5079, 9, 14, 6, 14, 18,
         8, 11, 17, 17, 13, 5091, 10, 14, 14, 9, 9999, 3, 9991, 9848,
         0, 4, 9989, 9995, 9998, 2, 6, 14, 15, 19, 24, 30, 32, 36, 22,
         39, 48, 9989, 35, 39, 23, 64, 52, 6, 61, 12, 42, 17, 60, 80,
         122, 32, 7502, 7506],
    66: [1, 8, 8, 21, 5092, 24, 9844, 29, 34, 38, 5107, 42, 48, 47,
         58, 64, 64, 70, 63, 64, 70, 5156, 72, 78, 73, 79, 72, 91, 70,
         9956, 82, 83, 90, 101, 80, 111, 93, 106, 106, 113, 120, 132,
         133, 139, 145, 159, 166, 171, 192, 158, 192, 171, 190, 207, 179,
         177, 201, 198, 246, 240, 274, 135, 271, 145, 7526, 7551],
}

# (outgoing speed, incoming speed, outgoing integer, incoming integer)
A = (70, 128, 13, 22)
B = (128, 10, 51, 4)
C = (10, 122, 4, 49)
D = (62, 70, 24, 27)
WALKS = {
    64: [[(104, 30, 45, 13)], [(66, 70, 16, 18), A, B, C],
         [(68, 70, 33, 35), A, B, C], [(86, 128, 4, 6), B, C], [B, C],
         [(80, 62, 9, 8), D, A, B, C], [(128, 62, 33, 17), D, A]],
    66: [[(54, 82, 25, 38)], [(128, 74, 19, 11), (74, 128, 15, 26)]],
}


def require(test, message):
    if not test:
        raise ValueError(message)


def lower(s, walk):
    """Return intercept and nonnegative slope magnitude of the walk bound."""
    total = weight = F(0)
    start = end = walk[0][0]
    for v, w, k, h in walk:
        require(v == end and w != v, "broken walk")
        end = w
        total += (h-s[w])/w - (k-s[v])/v
        weight += F(1, v) + F(1, w)
    return total / weight, (F(1, start)+F(1, end))/weight if start != end else F(0)


def guard(s, walk, x, y):
    for v, w, k, h in walk:
        t = (k+h-s[v]-s[w]) / (v+w)
        f = v*t+s[v]-k
        require(0 <= f-x and f+x <= F(1, 2), "wrong two signs")
        for u in s.keys() - {v, w}:
            z = u*t+s[u]
            require(abs(z-round(z)) >= y + x*(1+F(2*u, v+w)), "third runner")


def chain(s, gamma):
    arcs = sorted(((k-a-gamma)/v, (k-a+gamma)/v, v, k)
                  for v, a in s.items() for k in range(-2, v+4))
    kept = []
    for arc in arcs:
        if not kept or arc[1] > kept[-1][1]:
            kept.append(arc)
    first = next(i for i, arc in enumerate(kept) if arc[1] >= 0)
    a, b, v, k = kept[first]
    last = kept.index((a+1, b+1, v, k+v))
    # Retain the strongest inequality per ordered speed pair.
    bounds = {}
    for left, right in zip(kept[first:last], kept[first+1:last+1], strict=True):
        require(left[1] >= right[0], "gap in seed cover")
        _, _, v, k = left
        _, _, w, h = right
        c = (k-s[v])/v - (h-s[w])/w
        bounds[v, w] = min(c, bounds.get((v, w), c))
    return bounds


def witness(s, bounds, x, y):
    # Integer difference constraints in a common time unit.
    unit = lcm(*s) * lcm(10000, x.denominator, y.denominator)

    def scaled(q):
        z = q * unit
        require(z.denominator == 1, "nonintegral weight")
        return z.numerator

    edges = [(v, w, scaled(c+y*(F(1, v)+F(1, w))))
             for (v, w), c in bounds.items()]
    top = {v: scaled(x/v) for v in s}
    z = top.copy()
    for _ in s:
        for v, w, cost in edges:
            z[v] = min(z[v], z[w] + cost)
    require(all(-top[v] <= z[v] <= top[v] for v in s), "outside phase box")
    require(all(z[v] <= z[w]+cost for v, w, cost in edges), "chain gap")


def profile(n, gamma, minimum, onset):
    vs = [v for v in range(2, 2*n+3, 2) if v not in (8, 32, 96)] + [3, 9]
    s = dict(zip(vs, (F(a, 10000) for a in NUMS[n]), strict=True))
    require(len(s) == n and all(0 <= x < 1 for x in s.values()), "input")
    bounds = chain(s, gamma)
    lines = [lower(s, walk) for walk in WALKS[n]]
    require(lines[0] == (gamma, 1) and gamma < F(1, n+1), "initial value")
    require(lines[-1] == (minimum, 0), "plateau")
    xs = [F(0)]
    for (a, b), (c, d) in zip(lines, lines[1:]):
        require(b > d, "slope order")
        xs.append((a-c)/(b-d))
    require(xs[-1] == onset, "onset")
    xs.append(F(1, 1000))
    for i, ((a, b), walk) in enumerate(zip(lines, WALKS[n], strict=True)):
        require(xs[i] < xs[i+1], "empty piece")
        for x in xs[i:i+2]:
            y = a-b*x
            guard(s, walk, x, y)
            witness(s, bounds, x, y)
        print(n, "through", xs[i+1], "intercept", a, "slope", -b)


if __name__ == "__main__":
    profile(64, F(10213, 670000), F(161, 10618), F(41002123, 83112395000))
    profile(66, F(10131, 680000), F(3, 202), F(3231, 68680000))
