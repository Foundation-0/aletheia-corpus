"""Builds the certificates, checks them, and tests the theorems on small cases.

  python3 -I -B test_packing_gyro_fab.py                    compare with the stored files, run all tests
  python3 -I -B test_packing_gyro_fab.py --write            write certificates.json, receipt.json and the Lean suite
  python3 -I -B test_packing_gyro_fab.py --mutants 0 3      print random altered certificates as a Lean program
                                                            (first of three parts)
  python3 -I -B test_packing_gyro_fab.py --mutant-verdicts  print what the Python checker says about them

The genuine certificates are found by the solvers in this file. The expected faults of the tampered ones are
written down by hand. The scans at the end recompute the theorems on many small cases without the checker.
"""
import ast
import copy
import hashlib
import importlib.util
import itertools
import json
import re
import subprocess
import sys
from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean" / "PackingGyroFab"
SUITE = LEAN / "Suite"
MODES = (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"])
MUTANTS = 2000


class Failed(Exception):
    """A test did not give the expected result."""


def require(ok, message):
    if not ok:
        raise Failed(message)


def load(name):
    spec = importlib.util.spec_from_file_location(name, HERE / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


CK = load("check_packing_gyro_fab")


# ------------------------------------------------------------------ numbers
def enc(x):
    """Exact value to JSON: whole numbers as integers, other fractions as strings."""
    if isinstance(x, (bool, str)):
        return x
    if isinstance(x, (list, tuple)):
        return [enc(v) for v in x]
    x = F(x)
    return x.numerator if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


class Random:
    """A small generator with a fixed seed, so that every run makes the same choices."""
    def __init__(self, seed):
        self.state = seed

    def below(self, k):
        self.state = (self.state * 1103515245 + 12345) % 2 ** 31
        return (self.state >> 8) % k

    def pick(self, items):
        return items[self.below(len(items))]


class Surd:
    """An exact number a + b sqrt(d). Comparisons use an integer square root, not the sign rule of the checker."""
    def __init__(self, a, b, d):
        self.a, self.b, self.d = F(a), F(b), d

    def of(self, other):
        return other if isinstance(other, Surd) else Surd(other, 0, self.d)

    def __add__(self, other):
        o = self.of(other)
        return Surd(self.a + o.a, self.b + o.b, self.d)

    def __neg__(self):
        return Surd(-self.a, -self.b, self.d)

    def __sub__(self, other):
        return self + (-self.of(other))

    def __mul__(self, other):
        o = self.of(other)
        return Surd(self.a * o.a + self.d * self.b * o.b, self.a * o.b + self.b * o.a, self.d)

    __radd__, __rmul__ = __add__, __mul__

    def floor(self):
        """The largest whole number that is not above the value."""
        q = self.a.denominator * self.b.denominator
        p, r = int(self.a * q), int(self.b * q)
        s = isqrt(self.d * r * r)
        if r < 0:
            s = -s - (s * s != self.d * r * r)
        return (p + s) // q

    def positive(self):
        if self.a == self.b == 0:
            return False
        return Surd(self.a, self.b, self.d).floor() >= 0

    def __lt__(self, other):
        return (self.of(other) - self).positive()

    def __le__(self, other):
        return not self.of(other) < self

    def __eq__(self, other):
        o = self.of(other)
        return (self.a, self.b) == (o.a, o.b)

    def __hash__(self):
        return hash((self.a, self.b))

    def pair(self):
        return [self.a, self.b]


GOLDEN = Surd(F(1, 2), F(1, 2), 5)
TURN = GOLDEN - 1
CLOSEST = Surd(2, 0, 5) - GOLDEN


# ------------------------------------------------------------------ solvers
def gaps_certificate(angle, points):
    """Neighbours of the point 0, found by sorting."""
    spots = [angle * k - (angle * k).floor() for k in range(points)]
    first = min(range(1, points), key=lambda k: Order(spots[k]))
    last = max(range(1, points), key=lambda k: Order(spots[k]))
    return {"kind": "gaps", "root": angle.d, "angle": angle.pair(), "points": points, "first": first, "last": last,
            "after": spots[first].pair(), "before": (1 - 0 + -spots[last]).pair(),
            "counts": [points - first, points - last, first + last - points]}


class Order:
    """Sort key for exact numbers."""
    def __init__(self, value):
        self.value = value

    def __lt__(self, other):
        return self.value < other.value


def miss_certificate(angle, p, q, bound):
    error = angle * q - p
    value = (-error if error < 0 else error) * q
    return {"kind": "miss", "root": angle.d, "angle": angle.pair(), "p": p, "q": q, "miss": value.pair(),
            "bound": bound, "below": value < Surd(bound, 0, angle.d)}


def inverse(m):
    n = len(m)
    a = [[F(x) for x in row] + [F(i == j) for j in range(n)] for i, row in enumerate(m)]
    for i in range(n):
        k = next(k for k in range(i, n) if a[k][i])
        a[i], a[k] = a[k], a[i]
        a[i] = [x / a[i][i] for x in a[i]]
        for k in range(n):
            if k != i:
                a[k] = [x - a[k][i] * y for x, y in zip(a[k], a[i])]
    return [row[n:] for row in a]


def determinant(m):
    """By elimination, unlike the expansion in the checker."""
    a, out = [[F(x) for x in row] for row in m], F(1)
    for i in range(len(a)):
        k = next((k for k in range(i, len(a)) if a[k][i]), None)
        if k is None:
            return F(0)
        if k != i:
            a[i], a[k], out = a[k], a[i], -out
        out *= a[i][i]
        for k in range(i + 1, len(a)):
            f = a[k][i] / a[i][i]
            a[k] = [x - f * y for x, y in zip(a[k], a[i])]
    return out


def complete_squares(m):
    """Write a form without negative values as a sum of weighted squares."""
    m, out, n = [[F(x) for x in row] for row in m], [], len(m)
    for i in range(n):
        if m[i][i]:
            w, v = m[i][i], [x / m[i][i] for x in m[i]]
            out.append([w, v])
            m = [[m[j][k] - w * v[j] * v[k] for k in range(n)] for j in range(n)]
    require(not any(any(row) for row in m), "not a sum of squares")
    return out


def lattice_certificate(gram):
    n, inv = len(gram), inverse(gram)
    weights = [1 / inv[i][i] for i in range(n)]
    squares = [complete_squares([[gram[j][k] - (weights[i] if i == j == k else 0) for k in range(n)]
                                 for j in range(n)]) for i in range(n)]
    radius, best = 0, None
    while best is None or not all(best < w * (radius + 1) ** 2 for w in weights):
        radius += 1
        lengths = {x: sum(gram[i][j] * x[i] * x[j] for i in range(n) for j in range(n))
                   for x in itertools.product(range(-radius, radius + 1), repeat=n) if any(x)}
        best = min(lengths.values())
    vectors = [list(x) for x, v in lengths.items() if v == best]
    return {"kind": "lattice", "gram": gram, "shortest": best, "vectors": vectors, "weights": weights,
            "squares": squares, "radius": radius, "contacts": len(vectors),
            "density": F(best, 4) ** n / determinant(gram)}


def circle_points(radius):
    """Whole-number points on a circle, in the order of their angle."""
    r = range(-radius, radius + 1)
    pts = [(x, y) for x in r for y in r if x * x + y * y == radius * radius]
    upper = sorted((p for p in pts if p[1] > 0 or (p[1] == 0 and p[0] > 0)), key=lambda p: -p[0])
    return upper + [(-x, -y) for x, y in upper]


def dist2(p, q):
    return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2


def most_balls(pitch, ball, slope):
    """How many balls fit at most, with tan(half the angle of a ball) estimated from below by `slope`."""
    mark, count = -1 / slope, 1
    while mark * slope < 1:
        mark, count = (mark + slope) / (1 - mark * slope), count + 1
    require(mark * slope > 1, "the slope hits a mark")
    return count


def ring_certificate(pitch, ball, want, points=None):
    """An arrangement of `want` balls and the largest slope with a small denominator."""
    slope = max(F(p, q) for q in range(1, 60) for p in range(1, 4 * q)
                if F(p, q) ** 2 * (pitch ** 2 - ball ** 2) <= ball ** 2)
    most = most_balls(pitch, ball, slope)
    circle = circle_points(pitch)

    def extend(chosen, start):
        if len(chosen) == want:
            return chosen
        for i in range(start, len(circle)):
            if all(dist2(circle[i], p) >= 4 * ball ** 2 for p in chosen):
                found = extend(chosen + [circle[i]], i + 1)
                if found:
                    return found
        return None

    centres = points or extend([], 0)
    require(centres is not None, "no arrangement found")
    return {"kind": "ring", "pitch": pitch, "ball": ball, "slope": slope, "most": most, "centres": centres,
            "full": len(centres) == most}


def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def spin_step(moments, old, new):
    """Time and friction of the implicit step between two states of equal momentum."""
    middle = [F(x + y, 2) for x, y in zip(map(F, old), map(F, new))]
    torque = cross(middle, [m / i for m, i in zip(middle, map(F, moments))])
    drag, size, move = cross(middle, torque), dot(torque, torque), [F(y) - F(x) for x, y in zip(old, new)]
    time = dot(move, torque) / size
    return time, dot(move, drag) / dot(drag, drag) / time


def energy(moments, state):
    return sum(F(x) ** 2 / F(i) for x, i in zip(state, moments))


def spin_certificate(moments, states):
    steps = [[*spin_step(moments, a, b), list(b)] for a, b in zip(states, states[1:])]
    return {"kind": "spin", "moments": moments, "start": list(states[0]), "steps": steps,
            "loss": energy(moments, states[0]) - energy(moments, states[-1])}


def flip_state(a, c, l, u):
    u = F(u)
    s, t = 2 * u / (1 + u * u), (u * u - 1) / (1 + u * u)
    return (a * s, l * t, c * s)


# ------------------------------------------------------------------ solids
DIRS = {"east": (0, 1), "west": (0, -1), "north": (1, 1), "south": (1, -1), "up": (2, 1), "down": (2, -1)}


def view(name, p):
    """Height along a direction and the two other coordinates."""
    axis, way = DIRS[name]
    return (way * p[axis], *(p[i] for i in range(3) if i != axis))


def cube(n):
    r = range(-n, n + 1)
    return list(itertools.product(r, r, r))


def vault(k):
    return [p for p in cube(k) if p[2] >= 0 and abs(p[0]) + abs(p[1]) + p[2] + 1 <= k]


def vaulted(k):
    hole = set(vault(k))
    return [p for p in cube(k) if p[2] >= -1 and p not in hole]


def jack(n):
    return [p for p in cube(n) if sum(x != 0 for x in p) <= 1]


def armed(k, m):
    core = [p for p in cube(k) if p[2] >= -1]
    return vaulted(k) + [p for p in jack(k + m + 1) if p not in core]


def gallows(m):
    return [(0, 0, 0), (0, 0, 1)] + [(x, 0, 1) for x in range(1, m + 2)]


def pocket(n, h):
    return [(x, y, z) for x in range(-1, n + 1) for y in range(-1, n + 1) for z in range(-1, h)
            if not (0 <= x < n and 0 <= y < n and z >= 0)]


def passage(l, h):
    return [(x, 0, 0) for x in range(l)] + [(0, 0, z) for z in range(1, h + 1)]


def elbow(l, h):
    way = set(passage(l, h))
    return [(x, y, z) for x in range(-1, l) for y in (-1, 0, 1) for z in range(-1, h + 2) if (x, y, z) not in way]


def ball(r):
    return [p for p in cube(r) if dot(p, p) <= r * r]


def rests(cells, name, reach, square):
    """The cells with something below them that is near enough."""
    seen = {view(name, p) for p in cells}
    out = set()
    for p in cells:
        h, a, b = view(name, p)
        if any((h - 1, a + i, b + j) in seen for i in range(-reach, reach + 1) for j in range(-reach, reach + 1)
               if square or abs(i) + abs(j) <= reach):
            out.add(p)
    return out


def hanging(cells, name, reach, square):
    """The cells that neither lie lowest nor rest on something."""
    low = min(view(name, p)[0] for p in cells)
    good = rests(cells, name, reach, square)
    return [p for p in cells if view(name, p)[0] != low and p not in good]


def blockers(cells, reach):
    return [hanging(cells, name, reach, True)[0] for name in DIRS]


def add_support(cells, reach):
    """Columns under everything that hangs when built upwards."""
    out, low = [], min(p[2] for p in cells)
    while True:
        bad = [p for p in hanging(cells + out, "up", reach, False)]
        if not bad:
            return out
        x, y, z = min(bad, key=lambda p: (p[2], p))
        out += [(x, y, i) for i in range(low, z) if (x, y, i) not in cells and (x, y, i) not in out]


def cuts_for(cells, waste, radius, size):
    """A short list of cuts that avoid the solid and take all the waste, chosen greedily."""
    options, left = {}, set(waste)
    for name in DIRS:
        solid = [view(name, p) for p in cells]
        for a in range(-size - radius, size + radius + 1):
            for b in range(-size - radius, size + radius + 1):
                depth = max([h + 1 for h, x, y in solid if (x - a) ** 2 + (y - b) ** 2 <= radius ** 2] + [-size])
                took = {p for p in left if view(name, p)[0] >= depth
                        and (view(name, p)[1] - a) ** 2 + (view(name, p)[2] - b) ** 2 <= radius ** 2}
                if took:
                    options[(name, a, b, depth)] = took
    out = []
    while left:
        best = max(options, key=lambda k: (len(options[k] & left), k))
        require(bool(options[best] & left), "some waste cannot be cut")
        out.append(list(best))
        left -= options[best]
    return out


def cut_certificate(cells, radius):
    size = max(abs(x) for p in cells for x in p)
    waste = [p for p in cube(size) if p not in cells]
    return {"kind": "cut", "cells": cells, "radius": radius, "stock": size,
            "cuts": cuts_for(cells, waste, radius, size)}


def hybrid_certificate(cells, reach, radius, hole):
    support = add_support(cells, reach)
    size = max(abs(x) for p in cells for x in p)
    return {"kind": "hybrid", "cells": cells, "support": support, "direction": "up", "reach": reach,
            "plate": min(p[2] for p in cells), "radius": radius, "cuts": cuts_for(cells, support, radius, size),
            "blockers": blockers(cells, reach), "void": hole}


def corner_rest(r):
    """The cells of a layer that no position of the tool takes, found by trying all positions."""
    taken = {(x, y) for a in range(r, 2 * r + 1) for b in range(r, 2 * r + 1) for x in range(r) for y in range(r)
             if (x - a) ** 2 + (y - b) ** 2 <= r * r}
    return [(x, y) for x in range(r) for y in range(r) if (x, y) not in taken]


def hidden_certificate(cells, target, walk):
    def stopper(name):
        t = view(name, target)
        return next(p for p in cells if view(name, p)[0] >= t[0] and view(name, p)[1:] == t[1:])

    return {"kind": "hidden", "cells": cells, "target": target, "walk": walk, "blockers": [stopper(n) for n in DIRS]}


# ------------------------------------------------------------------ genuine certificates
def genuine():
    fib = [0, 1]
    while len(fib) < 30:
        fib.append(fib[-2] + fib[-1])
    root_two, root_three = Surd(0, 1, 2), Surd(0, 1, 3)
    out = {}

    def unit(n, sign=1):
        # phi^n = F(n-1) + F(n) phi, and its inverse is (-1)^n times the conjugate
        a, b, s = fib[n - 1], fib[n], (-1) ** n
        return {"kind": "unit", "element": [sign * a, sign * b], "inverse": [sign * s * (a + b), -sign * s * b],
                "norm": s}

    out["unit_golden"] = unit(1)
    out["unit_tenth"] = unit(10)
    out["unit_minus_seventh"] = unit(7, -1)
    out["miss_golden_worst"] = miss_certificate(GOLDEN, 2, 1, F(2, 5))
    out["miss_golden_late"] = miss_certificate(GOLDEN, 377, 233, F(9, 20))
    out["miss_golden_never"] = miss_certificate(GOLDEN, 34, 21, F(9, 25))
    out["miss_root_two"] = miss_certificate(root_two, 577, 408, F(9, 25))
    out["miss_root_three"] = miss_certificate(root_three, 7, 4, F(3, 10))
    out["miss_fraction"] = miss_certificate(Surd(F(3, 8), 0, 5), 3, 8, F(1, 1000))

    def few(bound, largest):
        return {"kind": "floor", "bound": bound, "largest": largest, "separates": 8 * bound ** 2 >= 1}

    out["floor_none"] = few(F(9, 25), 0)
    out["floor_middle"] = few(F(2, 5), 1)
    out["floor_tight"] = few(F(11, 25), 3)
    out["floor_low"] = few(F(1, 3), 0)
    out["gaps_golden_eight"] = gaps_certificate(TURN, 8)
    out["gaps_golden_nine"] = gaps_certificate(TURN, 9)
    out["gaps_golden_seventeen"] = gaps_certificate(TURN, 17)
    out["gaps_fibonacci_fraction"] = gaps_certificate(Surd(F(5, 13), 0, 5), 8)
    out["gaps_equal"] = gaps_certificate(Surd(F(1, 7), 0, 5), 7)
    out["gaps_root_two"] = gaps_certificate(root_two - 1, 6)
    out["gaps_root_three"] = gaps_certificate(root_three - 1, 10)

    out["lattice_square"] = lattice_certificate([[1, 0], [0, 1]])
    out["lattice_hexagonal"] = lattice_certificate([[2, 1], [1, 2]])
    out["lattice_oblique"] = lattice_certificate([[5, 2], [2, 7]])
    out["lattice_cubic"] = lattice_certificate([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    out["lattice_face_centred"] = lattice_certificate([[2, 1, 1], [1, 2, 1], [1, 1, 2]])
    out["lattice_body_centred"] = lattice_certificate([[3, -1, -1], [-1, 3, -1], [-1, -1, 3]])
    out["lattice_stacked"] = lattice_certificate([[2, 1, 0], [1, 2, 0], [0, 0, 2]])
    out["lattice_loose"] = lattice_certificate([[20, 9, 9], [9, 20, 9], [9, 9, 20]])
    out["lattice_four"] = lattice_certificate([[2, -1, 0, 0], [-1, 2, -1, -1], [0, -1, 2, 0], [0, -1, 0, 2]])

    def touching(weight, length, directions):
        return {"kind": "contacts", "weight": weight, "length": length, "directions": directions,
                "contacts": len(directions), "full": len(directions) == 6}

    out["contacts_hexagon"] = touching(3, 4, [(2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)])
    out["contacts_square"] = touching(1, 1, [(1, 0), (0, 1), (-1, 0), (0, -1)])
    out["contacts_five"] = touching(1, 1, [(1, 0), (F(7, 25), F(24, 25)), (F(-4, 5), F(3, 5)), (F(-4, 5), F(-3, 5)),
                                           (F(5, 13), F(-12, 13))])

    def rolling(ri, ro, wi, wo):
        return {"kind": "bearing", "inner": ri, "outer": ro, "innerSpin": wi, "outerSpin": wo,
                "cage": F(wi * ri + wo * ro) / (ri + ro), "ball": F(wo * ro - wi * ri) / (ro - ri)}

    out["bearing_fixed_outer"] = rolling(2, 3, 5, 0)
    out["bearing_still_cage"] = rolling(3, 5, 5, -3)
    out["bearing_both"] = rolling(F(7, 2), 5, 4, F(1, 2))
    out["ring_three"] = ring_certificate(5, F(18, 5), 3)
    out["ring_four"] = ring_certificate(5, F(7, 2), 4)
    out["ring_six"] = ring_certificate(65, 32, 6)
    out["ring_sparse"] = ring_certificate(5, 2, 4)

    def on_circle(radius, corners):
        return {"kind": "polygon", "radius": radius, "start": corners[0], "rest": corners[1:],
                "deficits": [F(dist2(p, q), 4) for p, q in zip(corners, corners[1:] + corners[:1])]}

    out["polygon_square"] = on_circle(1, [(1, 0), (0, 1), (-1, 0), (0, -1)])
    out["polygon_twelve"] = on_circle(5, circle_points(5))
    out["polygon_thirty_six"] = on_circle(65, circle_points(65))

    plate, block, long = [3, 5, 8], [3, 4, 5], [8, F(250, 29), 10]
    out["body_plate"] = {"kind": "body", "moments": plate, "masses": [
        [F(5, 2), 1, 0, 0], [F(5, 2), -1, 0, 0], [F(3, 2), 0, 1, 0], [F(3, 2), 0, -1, 0]]}
    out["body_block"] = {"kind": "body", "moments": block, "masses": [
        [F(3, 2), 1, 0, 0], [F(3, 2), -1, 0, 0], [1, 0, 1, 0], [1, 0, -1, 0], [F(1, 2), 0, 0, 1], [F(1, 2), 0, 0, -1]]}
    x2, y2, z2 = [(sum(map(F, long)) / 2 - F(i)) for i in long]
    out["body_long"] = {"kind": "body", "moments": long, "masses": [
        [v / 2, *[s * (i == k) for i in range(3)]] for k, v in enumerate((x2, y2, z2)) for s in (1, -1)]}

    def state(moments, s, place):
        return {"kind": "energy", "moments": moments, "state": s, "momentum": dot(s, s), "energy": energy(moments, s),
                "place": place}

    out["energy_major"] = state(plate, [0, 0, 5], "major")
    out["energy_minor"] = state(plate, [5, 0, 0], "minor")
    out["energy_middle"] = state(plate, [0, 5, 0], "between")
    out["energy_general"] = state(block, [2, -3, 6], "between")
    out["flip_plate"] = {"kind": "flip", "moments": plate, "a": 3, "c": 4, "l": 5, "rate": F(1, 2)}
    out["flip_long"] = {"kind": "flip", "moments": long, "a": 4, "c": 3, "l": 5, "rate": F(3, 50)}
    out["spin_flip"] = spin_certificate(plate, [flip_state(3, 4, 5, u) for u in (F(1, 3), F(1, 2), 1, 2, 3)])
    out["spin_leaves_minor"] = spin_certificate(plate, [(6, 3, 2), (3, 6, -2), (2, 6, -3), (2, 3, -6)])
    out["spin_free"] = spin_certificate(block, [(6, -2, 3), (6, 2, 3)])

    def built(cells, name, reach):
        return {"kind": "build", "cells": cells, "direction": name, "reach": reach,
                "plate": min(view(name, p)[0] for p in cells)}

    out["build_vault_one"] = built(vaulted(1), "up", 1)
    out["build_vault_two"] = built(vaulted(2), "up", 1)
    out["build_gallows_turned"] = built(gallows(1), "east", 0)
    out["build_pocket"] = built(pocket(3, 2), "up", 0)

    def unsupported(cells, reach):
        return {"kind": "overhang", "cells": cells, "reach": reach, "blockers": blockers(cells, reach)}

    out["overhang_jack"] = unsupported(jack(2), 1)
    out["overhang_long_jack"] = unsupported(jack(4), 3)
    out["overhang_ball"] = unsupported(ball(3), 1)
    out["cut_jack"] = cut_certificate(jack(2), 1)
    out["cut_jack_wide"] = cut_certificate(jack(2), 2)
    out["cut_gallows"] = cut_certificate(gallows(1), 1)
    out["cut_pocket_point"] = cut_certificate(pocket(2, 1), 0)
    out["cavity_vault_one"] = {"kind": "cavity", "cells": vaulted(1), "void": vault(1)}
    out["cavity_vault_two"] = {"kind": "cavity", "cells": vaulted(2), "void": vault(2)}
    out["hybrid_armed"] = hybrid_certificate(armed(1, 1), 1, 1, vault(1))
    out["hybrid_armed_long"] = hybrid_certificate(armed(1, 2), 2, 2, vault(1))
    for name, r in (("one", 1), ("two", 2), ("five", 5)):
        rest = corner_rest(r)
        out["corner_" + name] = {"kind": "corner", "radius": r, "rest": rest, "count": len(rest)}
    out["hidden_elbow"] = hidden_certificate(elbow(3, 2), (0, 0, 2), [(0, 0, 1), (0, 0, 0), (1, 0, 0), (2, 0, 0),
                                                                     (3, 0, 0)])
    out["hidden_short_elbow"] = hidden_certificate(elbow(2, 1), (0, 0, 1), [(0, 0, 0), (1, 0, 0), (2, 0, 0)])
    return {name: {k: enc(v) for k, v in c.items()} for name, c in out.items()}


# ------------------------------------------------------------------ tampered certificates
def put(path, value):
    def change(c):
        for p in path[:-1]:
            c = c[p]
        c[path[-1]] = copy.deepcopy(value)
    return change


def add(path, value):
    def change(c):
        for p in path:
            c = c[p]
        c.append(copy.deepcopy(value))
    return change


def drop(path, value):
    def change(c):
        for p in path:
            c = c[p]
        c.remove(value)
    return change


def fields(**values):
    def change(c):
        c.update(copy.deepcopy(values))
    return change


def tampered(good):
    """Name, genuine certificate, changes, and the faults that must be found."""
    rows = [
        ("unit_norm", "unit_golden", [put(["norm"], 1)], ["normMismatch"]),
        ("unit_norm_five", "unit_golden", [fields(element=[2, 1], inverse=[3, -1], norm=5)],
         ["normNotUnit", "inverseFails"]),
        ("unit_sign", "unit_golden", [put(["inverse"], [1, -1])], ["inverseFails"]),
        ("miss_exact", "miss_golden_worst", [put(["miss"], [0, 0])], ["missMismatch"]),
        ("miss_verdict", "miss_golden_never", [put(["below"], True)], ["verdictMismatch"]),
        ("miss_negative", "miss_golden_worst", [fields(p=-2, q=-1, miss=["-3/2", "1/2"])], ["denominatorNotPositive"]),
        ("floor_zero", "floor_low", [put(["bound"], 0)], ["boundNotPositive"]),
        ("floor_half", "floor_middle", [put(["bound"], "1/2")], ["boundTooLarge", "largestTooSmall"]),
        ("floor_early", "floor_tight", [put(["largest"], 2)], ["largestTooSmall"]),
        ("floor_verdict", "floor_low", [put(["separates"], True)], ["verdictMismatch"]),
        ("gaps_angle", "gaps_equal", [put(["angle"], ["8/7", 0])], ["angleOutside"]),
        ("gaps_return", "gaps_equal", [fields(points=8, counts=[7, 2, 0])], ["pointRepeated", "firstNotNearest"]),
        ("gaps_itself", "gaps_golden_eight", [fields(first=0, after=[0, 0], counts=[8, 5, 0])], ["neighbourOutside"]),
        ("gaps_first", "gaps_golden_eight", [fields(first=2, after=[-2, 1], counts=[6, 5, 0])], ["firstNotNearest"]),
        ("gaps_last", "gaps_golden_eight", [fields(last=1, before=["3/2", "-1/2"], counts=[3, 7, 0])],
         ["lastNotNearest"]),
        ("gaps_length", "gaps_golden_nine", [put(["after"], ["1/9", 0])], ["gapMismatch"]),
        ("gaps_count", "gaps_golden_nine", [put(["counts"], [5, 4, 0])], ["countMismatch"]),
        ("lattice_lopsided", "lattice_hexagonal", [fields(gram=[[2, 2], [0, 2]], density="1/16")],
         ["gramNotSymmetric", "squaresMismatch"]),
        ("lattice_zero_length", "lattice_hexagonal", [fields(shortest=0, vectors=[], contacts=0, density=0)],
         ["shortestNotPositive"]),
        ("lattice_weight", "lattice_hexagonal", [put(["weights", 0], "1/2"), add(["squares", 0], [1, [1, 0]])],
         ["weightTooSmall"]),
        ("lattice_negative_square", "lattice_hexagonal",
         [add(["squares", 0], [1, [1, 0]]), add(["squares", 0], [-1, [1, 0]])], ["squareNegative"]),
        ("lattice_squares", "lattice_hexagonal", [put(["squares", 0, 0, 0], 3)], ["squaresMismatch"]),
        ("lattice_five", "lattice_hexagonal", [drop(["vectors"], [1, 0]), put(["contacts"], 5)], ["boxMismatch"]),
        ("lattice_twice", "lattice_hexagonal", [add(["vectors"], [1, 0]), put(["contacts"], 7)], ["vectorRepeated"]),
        ("lattice_origin", "lattice_hexagonal", [add(["vectors"], [0, 0]), put(["contacts"], 7)], ["zeroListed"]),
        ("lattice_far", "lattice_hexagonal", [add(["vectors"], [2, 0]), put(["contacts"], 7)], ["vectorOutside"]),
        ("lattice_contacts", "lattice_body_centred", [put(["contacts"], 12)], ["contactMismatch"]),
        ("lattice_density", "lattice_body_centred", [put(["density"], "1/32")], ["densityMismatch"]),
        ("contacts_weight", "contacts_square", [fields(weight=-1, directions=[[1, 0], [-1, 0]], contacts=2)],
         ["weightNegative"]),
        ("contacts_length", "contacts_square", [fields(length=0, directions=[], contacts=0)], ["shortestNotPositive"]),
        ("contacts_twice", "contacts_square", [add(["directions"], [1, 0]), put(["contacts"], 5)], ["vectorRepeated"]),
        ("contacts_longer", "contacts_square", [put(["directions", 0], [2, 0])], ["lengthMismatch"]),
        ("contacts_close", "contacts_square", [add(["directions"], ["3/5", "4/5"]), put(["contacts"], 5)], ["tooClose"]),
        ("contacts_count", "contacts_square", [put(["contacts"], 5)], ["contactMismatch"]),
        ("contacts_verdict", "contacts_five", [put(["full"], True)], ["verdictMismatch"]),
        ("bearing_radii", "bearing_fixed_outer", [fields(inner=3, outer=2, innerSpin=0, outerSpin=5)],
         ["radiiNotOrdered"]),
        ("bearing_inner", "bearing_fixed_outer", [put(["innerSpin"], 4)], ["innerSlips"]),
        ("bearing_outer", "bearing_fixed_outer", [put(["outerSpin"], 1)], ["outerSlips"]),
        ("bearing_half", "bearing_fixed_outer", [put(["cage"], "5/2")], ["innerSlips", "outerSlips"]),
        ("ring_radii", "ring_four", [fields(ball=5, centres=[[5, 0]], full=False)], ["radiiNotOrdered"]),
        ("ring_flat", "ring_four", [put(["slope"], 0)], ["slopeNotPositive", "markMissing"]),
        ("ring_steep", "ring_four", [put(["slope"], "99/100")], ["slopeTooLarge"]),
        ("ring_five", "ring_four", [fields(most=5, full=False)], ["markPassed", "markMissing"]),
        ("ring_only_three", "ring_four", [fields(most=3, full=False)], ["markMissing"]),
        ("ring_twice", "ring_four", [add(["centres"], [5, 0]), put(["full"], False)], ["centreRepeated"]),
        ("ring_off_circle", "ring_four", [put(["centres", 0], [6, 0])], ["centreOffCircle"]),
        ("ring_overlap", "ring_four", [put(["centres", 0], [4, 3])], ["ballsOverlap"]),
        ("ring_verdict", "ring_sparse", [put(["full"], True)], ["verdictMismatch"]),
        ("polygon_off", "polygon_square", [fields(start=[2, 0], deficits=["5/4", "1/2", "1/2", "5/4"])],
         ["cornerOffCircle"]),
        ("polygon_twice", "polygon_square",
         [fields(rest=[[1, 0], [0, 1], [-1, 0], [0, -1]], deficits=[0, "1/2", "1/2", "1/2", "1/2"])], ["edgeEmpty"]),
        ("polygon_smooth", "polygon_square", [put(["deficits"], [0, 0, 0, 0])], ["deficitMismatch"]),
        ("body_negative", "body_plate", [add(["masses"], [-1, 0, 0, 0])], ["massNotPositive"]),
        ("body_centre", "body_plate", [add(["masses"], [1, 0, 0, 1]), put(["moments"], [4, 6, 8])], ["centreOff"]),
        ("body_tilted", "body_plate", [add(["masses"], [1, 1, 1, 0]), add(["masses"], [1, -1, -1, 0]),
                                       put(["moments"], [5, 7, 12])], ["axesMixed"]),
        ("body_impossible", "body_plate", [put(["moments"], [1, 2, 4])], ["momentMismatch"]),
        ("body_order", "body_plate", [fields(moments=[5, 3, 8], masses=[
            ["5/2", 0, 1, 0], ["5/2", 0, -1, 0], ["3/2", 1, 0, 0], ["3/2", -1, 0, 0]])], ["momentsNotOrdered"]),
        ("energy_top", "energy_middle", [fields(moments=[5, 5, 8], place="minor")], ["momentsNotOrdered"]),
        ("energy_momentum", "energy_middle", [put(["momentum"], 24)], ["momentumMismatch"]),
        ("energy_value", "energy_middle", [put(["energy"], 6)], ["energyMismatch"]),
        ("energy_place", "energy_middle", [put(["place"], "major")], ["placeMismatch"]),
        ("flip_negative_moments", "flip_plate", [put(["moments"], [-6, "-10/3", "-8/3"])], ["momentsNotOrdered"]),
        ("flip_negative_amplitude", "flip_plate", [fields(a=-3, c=-4)], ["amplitudeNotPositive"]),
        ("flip_third_moment", "flip_plate", [put(["moments", 2], 9)], ["firstFails", "secondFails"]),
        ("flip_second_moment", "flip_plate", [put(["moments", 1], 4)], ["firstFails", "thirdFails"]),
        ("flip_first_moment", "flip_plate", [put(["moments", 0], 2)], ["secondFails", "thirdFails"]),
        ("flip_rate", "flip_plate", [put(["rate"], 1)], ["firstFails", "secondFails", "thirdFails"]),
        ("spin_top", "spin_free", [put(["moments"], [3, 3, 5]), put(["steps"], [["5/3", 0, [6, 2, 3]]])],
         ["momentsNotOrdered"]),
        ("spin_backwards", "spin_free", [fields(start=[6, 2, 3], steps=[["-5/3", 0, [6, -2, 3]]])], ["timeNotPositive"]),
        ("spin_gains", "spin_leaves_minor",
         [fields(start=[-3, 6, -2], steps=[["40/27", "-1/6", [-6, 3, 2]]], loss="-18/5")], ["frictionNegative"]),
        ("spin_time", "spin_leaves_minor", [put(["steps", 0, 0], 1)], ["stepFails"]),
        ("spin_free_of_charge", "spin_leaves_minor", [put(["loss"], 0)], ["lossMismatch"]),
        ("build_plate", "build_vault_one", [put(["plate"], 0)], ["cellBelowPlate", "cellUnsupported"]),
        ("build_upright", "build_gallows_turned", [fields(direction="up", reach=1)], ["cellUnsupported"]),
        ("build_steeper", "build_vault_two", [put(["reach"], 0)], ["cellUnsupported"]),
        ("overhang_missing", "overhang_jack", [put(["blockers", 0], [0, 2, 2])], ["blockerMissing"]),
        ("overhang_lowest", "overhang_jack", [put(["blockers", 0], [-2, 0, 0])], ["blockerLowest"]),
        ("overhang_held", "overhang_jack", [put(["blockers", 0], [1, 0, 0])], ["blockerHeld"]),
        ("overhang_reach", "overhang_jack", [put(["reach"], 2)], ["blockerHeld"]),
        ("cut_outside", "cut_jack", [put(["stock"], 1)], ["cellOutsideStock"]),
        ("cut_too_deep", "cut_jack", [add(["cuts"], ["up", 0, 0, 0])], ["cutHitsSolid"]),
        ("cut_nothing", "cut_jack", [put(["cuts"], [])], ["stockRemains"]),
        ("cut_pocket_wide", "cut_pocket_point", [put(["radius"], 1)], ["cutHitsSolid"]),
        ("cavity_none", "cavity_vault_one", [put(["void"], [])], ["voidEmpty"]),
        ("cavity_filled", "cavity_vault_one", [add(["cells"], [0, 0, 0])], ["voidFilled"]),
        ("cavity_open", "cavity_vault_one", [drop(["cells"], [0, 0, 1])], ["voidLeaks"]),
        ("cavity_wall", "cavity_vault_one", [add(["void"], [1, 0, 0])], ["voidFilled", "voidLeaks"]),
        ("hybrid_overlap", "hybrid_armed", [add(["support"], [0, 0, 1])], ["supportInSolid", "supportRemains"]),
        ("hybrid_plate", "hybrid_armed", [put(["plate"], -2)], ["cellBelowPlate", "cellUnsupported"]),
        ("hybrid_unsupported", "hybrid_armed", [put(["support"], [])], ["cellUnsupported"]),
        ("hybrid_too_deep", "hybrid_armed", [add(["cuts"], ["up", 0, 0, 0])], ["cutHitsSolid"]),
        ("hybrid_uncut", "hybrid_armed", [put(["cuts"], [])], ["supportRemains"]),
        ("hybrid_blocker_missing", "hybrid_armed", [put(["blockers", 4], [3, 1, 0])], ["blockerMissing"]),
        ("hybrid_blocker_lowest", "hybrid_armed", [put(["blockers", 4], [0, 0, -3])], ["blockerLowest"]),
        ("hybrid_blocker_held", "hybrid_armed", [put(["blockers", 4], [0, 0, 3])], ["blockerHeld"]),
        ("hybrid_void_none", "hybrid_armed", [put(["void"], [])], ["voidEmpty"]),
        ("hybrid_void_filled", "hybrid_armed", [add(["cells"], [0, 0, 0])], ["voidFilled"]),
        ("hybrid_void_outside", "hybrid_armed", [put(["void"], [[2, 1, 0]])], ["voidLeaks"]),
        ("corner_clean", "corner_one", [fields(rest=[], count=0)], ["restMismatch"]),
        ("corner_count", "corner_two", [put(["count"], 4)], ["countMismatch"]),
        ("hidden_jump", "hidden_elbow", [drop(["walk"], [1, 0, 0])], ["walkBroken"]),
        ("hidden_through_wall", "hidden_elbow", [put(["walk"], [[0, 0, 3], [0, 0, 4]])], ["walkBlocked"]),
        ("hidden_inside", "hidden_elbow", [put(["walk"], [[0, 0, 1], [0, 0, 0], [1, 0, 0]])], ["endInside"]),
        ("hidden_blocker_missing", "hidden_elbow", [put(["blockers", 0], [0, 0, 2])], ["blockerMissing"]),
        ("hidden_blocker_beside", "hidden_elbow", [put(["blockers", 0], [2, 1, 2])], ["blockerBeside"]),
    ]
    out = []
    for name, base, changes, expected in rows:
        c = copy.deepcopy(good[base])
        for change in changes:
            change(c)
        require(c != good[base], f"{name} changes nothing")
        out.append({"name": name, "base": base, "expected": expected, "certificate": c})
    return out


# ------------------------------------------------------------------ malformed inputs
def malformed(good):
    text = json.dumps(good["energy_middle"])

    def edit(name, *changes):
        c = copy.deepcopy(good[name])
        for change in changes:
            change(c)
        return json.dumps(c)

    def without(name, field):
        return json.dumps({k: v for k, v in good[name].items() if k != field})

    def energy_as(value):
        return text.replace('"energy": 5', '"energy": ' + value)

    require(energy_as("6") != text, "the energy is found in the text")
    rows = [
        ("not_json", "notJson", text[:-1]),
        ("empty_text", "notJson", ""),
        ("deep_nesting", "notJson", "[" * 100000),
        ("top_level_list", "notObject", "[" + text + "]"),
        ("duplicate_key", "duplicateKey", text[:-1] + ', "energy": 5}'),
        ("kind_missing", "unknownKind", without("energy_middle", "kind")),
        ("kind_unknown", "unknownKind", edit("energy_middle", put(["kind"], "Energy"))),
        ("kind_number", "unknownKind", edit("energy_middle", put(["kind"], 3))),
        ("field_missing", "missingField", without("energy_middle", "energy")),
        ("field_extra", "unknownField", edit("energy_middle", put(["note"], 1))),
        ("decimal", "floatNumber", energy_as("0.5")),
        ("not_a_number", "floatNumber", energy_as("NaN")),
        ("infinite", "floatNumber", energy_as("-Infinity")),
        ("exponent", "floatNumber", energy_as("5e0")),
        ("decimal_string", "badRational", energy_as('"0.5"')),
        ("zero_denominator", "badRational", energy_as('"1/0"')),
        ("spaces", "badRational", energy_as('" 5/2"')),
        ("line_break", "badRational", edit("energy_middle", put(["energy"], "5/2\n"))),
        ("other_digits", "badRational", edit("energy_middle", put(["energy"], "\u0665/2"))),
        ("truth_as_number", "badRational", energy_as("true")),
        ("null_number", "badRational", energy_as("null")),
        ("minus_zero", "notReduced", energy_as('"-0/3"')),
        ("not_reduced", "notReduced", energy_as('"10/4"')),
        ("whole_as_fraction", "notReduced", energy_as('"5/1"')),
        ("number_as_truth", "badBoolean", edit("floor_low", put(["separates"], 0))),
        ("fraction_cell", "badInteger", edit("build_vault_one", put(["cells", 0, 0], "1/2"))),
        ("truth_as_cell", "badInteger", edit("build_vault_one", put(["cells", 0, 0], True))),
        ("fraction_in_ring", "badInteger", edit("unit_golden", put(["element", 0], "1/2"))),
        ("negative_radius", "badNatural", edit("cut_jack", put(["radius"], -1))),
        ("negative_reach", "badNatural", edit("build_vault_one", put(["reach"], -1))),
        ("fraction_count", "badNatural", edit("gaps_equal", put(["points"], "7/2"))),
        ("root_of_four", "badRoot", edit("gaps_equal", put(["root"], 4))),
        ("root_truth", "badRoot", edit("miss_fraction", put(["root"], True))),
        ("unknown_direction", "badDirection", edit("build_vault_one", put(["direction"], "Up"))),
        ("direction_number", "badDirection", edit("cut_jack", put(["cuts", 0, 0], 4))),
        ("unknown_place", "badPlace", edit("energy_middle", put(["place"], "middle"))),
        ("huge_count", "tooLarge", edit("lattice_square", put(["contacts"], 10 ** 6))),
        ("huge_integer", "tooLarge", energy_as("9" * 500)),
        ("huge_fraction", "tooLarge", energy_as('"1/' + "3" * 900 + '"')),
        ("too_many_points", "tooLarge", edit("gaps_equal", put(["points"], 65))),
        ("too_large_box", "tooLarge", edit("lattice_four", put(["radius"], 5))),
        ("too_large_stock", "tooLarge", edit("cut_jack", put(["stock"], 7))),
        ("too_many_cells", "tooLarge", edit("cavity_vault_one", put(["cells"], [[0, 0, 0]] * 1001))),
        ("five_dimensions", "tooLarge", edit("lattice_square", fields(
            gram=[[int(i == j) for j in range(5)] for i in range(5)], weights=[1] * 5, squares=[[]] * 5))),
        ("form_not_square", "badShape", edit("lattice_square", put(["gram", 1], [0, 1, 0]))),
        ("form_empty", "badShape", edit("lattice_square", fields(gram=[], weights=[], squares=[]))),
        ("square_too_short", "badShape", edit("lattice_square", put(["squares", 0, 0, 1], [1]))),
        ("cell_of_two", "badShape", edit("build_vault_one", put(["cells", 0], [0, 0]))),
        ("cell_as_object", "badShape", edit("build_vault_one", put(["cells", 0], {"x": 0, "y": 0, "z": 0}))),
        ("five_blockers", "badShape", edit("overhang_jack", put(["blockers"], [[0, 0, 0]] * 5))),
        ("cut_too_short", "badShape", edit("cut_jack", put(["cuts", 0], ["up", 0, 0]))),
        ("step_without_state", "badShape", edit("spin_free", put(["steps", 0], [1, 0]))),
        ("two_moments", "badShape", edit("flip_plate", put(["moments"], [3, 5]))),
    ]
    return [{"name": n, "expected": [e], "text": t} for n, e, t in rows]


# ------------------------------------------------------------------ Lean suite
# How a field is written in Lean, from the outside in: L a list, V a vector of fixed length, T a tuple,
# P a pair whose second part is a list.
STYLE = {"element": "T", "inverse": "T", "angle": "T", "miss": "T", "after": "T", "before": "T", "counts": "T",
         "gram": "LL", "vectors": "LL", "weights": "L", "squares": "LLP", "directions": "LT", "centres": "LT",
         "start": "T", "rest": "LT", "deficits": "L", "masses": "LT", "moments": "T", "state": "T", "steps": "LT",
         "cells": "LT", "support": "LT", "void": "LT", "walk": "LT", "cuts": "LT", "target": "T", "blockers": "VT"}
WORDS = set(DIRS) | {"major", "minor", "between"}


def lean_value(x, style):
    if isinstance(x, bool):
        return "true" if x else "false"
    if not isinstance(x, list):
        return "." + x if x in WORDS else str(x)
    first, rest = style[0], style[1:] or {"T": "T", "P": "L"}.get(style[0], "")
    body = ", ".join(lean_value(v, rest) for v in x)
    return {"L": "[", "V": "#v[", "T": "\u27e8", "P": "\u27e8"}[first] + body + ("]" if first in "LV" else "\u27e9")


def lean_type(c):
    size = f" {c['root']}" if "root" in c else f" {len(c['gram'])}" if "gram" in c else ""
    return f"{c['kind'].capitalize()}Cert{size}"


def lean_fields(c, gap):
    names = [f for f in CK.KINDS[c["kind"]][1] if f != "root"]
    return "\u27e8" + gap.join(lean_value(c[f], STYLE.get(f, " ")) for f in names) + "\u27e9"


FILES = {
    "Golden": ("unit", "miss", "floor", "gaps"),
    "Packing": ("lattice", "contacts", "bearing", "ring", "polygon"),
    "Bodies": ("body", "energy", "flip", "spin"),
    "Fabrication": ("build", "overhang", "cut", "cavity", "hybrid", "corner", "hidden"),
}


def lean_suite(good, bad):
    files = {}
    for file, kinds in FILES.items():
        lines = ["import PackingGyroFab.Checker",
                 "/- Written by python/test_packing_gyro_fab.py. The kernel recomputes every verdict. -/",
                 "namespace PackingGyroFab.Suite", "", "/-! ### Genuine certificates -/", ""]
        for name, c in good.items():
            if c["kind"] in kinds:
                extra = "(by decide) " if c["kind"] == "lattice" else ""
                lines += [f"def {name} : {lean_type(c)} :=\n  {wrap(lean_fields(c, ', '))}\n"
                          f"theorem {name}_verdict : {name}.faults = [] := by decide +kernel\n"
                          f"theorem {name}_claim : {name}.Claim := {name}.sound {extra}{name}_verdict\n"]
        lines += ["/-! ### Tampered certificates -/", ""]
        for item in bad:
            c, name = item["certificate"], "bad_" + item["name"]
            if c["kind"] in kinds:
                found = ", ".join("." + t for t in item["expected"])
                lines += [f"def {name} : {lean_type(c)} :=\n  {wrap(lean_fields(c, ', '))}\n"
                          f"theorem {name}_verdict : {name}.faults = [{found}] := by decide +kernel\n"]
        lines += ["end PackingGyroFab.Suite", ""]
        files[file] = "\n".join(lines)
    return files


def wrap(text, width=110):
    """Break a long term after commas."""
    out, line = [], ""
    for part in re.split(r"(?<=, )", text):
        if len(line) + len(part) > width:
            out.append(line.rstrip())
            line = "   "
        line += part
    return "\n  ".join(out + [line])


def lean_tags():
    """The tags of every kind, in order, read from the text of Checker.lean."""
    text = (LEAN / "Checker.lean").read_text(encoding="utf-8")
    tag = r"(?:\)|^) *\.(\w+)(?: \+\+)?$"
    shared = {name: re.findall(tag, text.split(f"def {name} ")[1].split("\n\n")[0], re.M)
              for name in ("buildFaults", "overhangFaults", "cavityFaults")}
    out = {}
    for block in text.split("\nnamespace ")[2:]:
        kind = block.split("Cert\n")[0].lower()
        body = block.split("def faults : List Tag :=")[1].split("\n\n")[0]
        out[kind] = []
        for name, word in re.findall(r"(buildFaults|overhangFaults|cavityFaults)|" + tag, body, re.M):
            out[kind] += shared[name] if name else [word]
    listed = text.split("inductive Tag where")[1].split("deriving")[0]
    return out, set(re.findall(r"\w+", listed))


# ------------------------------------------------------------------ random altered certificates
def leaves(x, path=()):
    """Positions of all single values and of all lists."""
    if isinstance(x, list):
        return [path] + [p for i, v in enumerate(x) for p in leaves(v, path + (i,))]
    return [path]


def mutants(good):
    """Well-formed certificates, each made from a genuine one by one to three random changes."""
    draw = Random(20261227)
    kinds = list(CK.KINDS)
    out = []
    while len(out) < MUTANTS:
        kind = kinds[len(out) % len(kinds)]
        base = draw.pick([g for g in good.values() if g["kind"] == kind])
        c = copy.deepcopy(base)
        for _ in range(1 + draw.below(3)):
            field = draw.pick([f for f in c if f != "kind"])
            path = draw.pick(leaves(c[field], (field,)))
            at = c
            for p in path[:-1]:
                at = at[p]
            x = at[path[-1]]
            if isinstance(x, bool):
                new = not x
            elif isinstance(x, list):
                k = draw.below(len(x) + 1)
                new = x[:k] + x[k + 1:] if draw.below(2) else x[:k] + x[max(k - 1, 0):]
            elif x in WORDS:
                new = draw.pick(["major", "minor", "between"] if field == "place" else list(DIRS))
            else:
                v = F(x)
                new = enc(draw.pick([F(0), F(1), F(2), F(-1), F(1, 3), v + 1, v - 1, -v, v / 2, 2 * v, v + F(1, 7)]))
            at[path[-1]] = new
        outcome, found = CK.verdict(json.dumps(c))
        if outcome != "refused" and c != base:
            out.append((c, found))
    return out


def mutant_program(items, part, parts):
    """Every certificate whose number leaves the remainder `part`, so that the parts can run side by side."""
    lines = ["import PackingGyroFab", "open PackingGyroFab", "def tell (k : Nat) (l : List Tag) : IO Unit :=",
             "  IO.println (toString k ++ String.join (l.map fun t => \" \" ++ ((reprStr t).splitOn \".\").getLast!))"]
    for k, (c, _) in list(enumerate(items))[part::parts]:
        lines.append(f"#eval tell {k} (({lean_fields(c, ', ')} : {lean_type(c)}).faults)")
    return "\n".join(lines) + "\n"


def mutant_verdicts(items):
    return "".join(" ".join([str(k)] + found) + "\n" for k, (_, found) in enumerate(items))


# ------------------------------------------------------------------ scans of small cases, without the checker
class Tally:
    """Counts the comparisons of one scan. The first one that fails ends the run."""
    def __init__(self):
        self.count = 0

    def __call__(self, ok, message):
        self.count += 1
        require(ok, message)


def distances(spots):
    """Distances between neighbours on the circle, in order. The spots are sorted."""
    return [b - a for a, b in zip(spots, spots[1:])] + [spots[0] + 1 - spots[-1]]


def scan_spacing():
    """Points on a circle for all small fractions and for the golden angle, and how well fractions hit the numbers."""
    check = Tally()
    three = 0
    for q in range(2, 22):
        for p in range(1, q):
            order = q // gcd(p, q)
            for n in range(2, order + 1):
                where = [F(k * p % q, q) for k in range(n)]
                found = distances(sorted(where))
                a, b = where.index(min(where[1:])), where.index(max(where[1:]))
                short, long = where[a], 1 - where[b]
                check(n <= a + b, "neighbours of zero")
                want = sorted([short] * (n - a) + [long] * (n - b) + [short + long] * (a + b - n))
                check(sorted(found) == want, "how often each distance occurs")
                three += len(set(found)) == 3
                check(len(set(found)) <= 3, "at most three distances")
            check(set(distances(sorted(F(k * p % q, q) for k in range(order)))) == {F(1, order)}, "even at the period")
            check(min(distances(sorted(F(k * p % q, q) for k in range(order + 1)))) == 0, "gap zero after the period")
    fib = [1, 2]
    while fib[-1] < 1000:
        fib.append(fib[-2] + fib[-1])
    spots, wide = [Surd(0, 0, 5)], 0
    for n in range(2, 151):
        spots.append(TURN * (n - 1) - (TURN * (n - 1)).floor())
        found = distances(sorted(spots, key=Order))
        low, high = min(found, key=Order), max(found, key=Order)
        exact = n in fib
        check(high == low * (GOLDEN if exact else GOLDEN + 1), "largest over smallest distance")
        check(len(set(found)) == (2 if exact else 3), "two distances at Fibonacci counts, three otherwise")
        check(not low * n < CLOSEST, "smallest distance times the count")
        wide += not exact
    for q in range(1, 401):
        p = (GOLDEN * q + F(1, 2)).floor()
        error = GOLDEN * q - p
        value = (-error if error < 0 else error) * q
        check(not value < CLOSEST, "no fraction comes closer to the golden ratio")
        for bound, largest in ((F(9, 25), 0), (F(2, 5), 1), (F(11, 25), 3)):
            check(Surd(bound, 0, 5) < value or q <= largest, "few fractions below the bound")
    p, q, late = 1, 1, 0
    for _ in range(30):
        p, q = p + 2 * q, p + q
        error = Surd(-p, q, 2)
        value = (-error if error < 0 else error) * q
        check(abs(p * p - 2 * q * q) == 1, "norm of the Pell numbers")
        late += value < F(9, 25)
    check(late >= 15, "the root of two is hit again and again")
    return {"checks": check.count, "fraction_cases_with_three_distances": three, "golden_counts_with_ratio_above_two": wide}


def most_apart(circle, limit):
    """The largest set of points on a circle with pairwise squared distances at least `limit`. After the first point is
    chosen, taking the next possible one each time is best."""
    best, n = 0, len(circle)
    for start in range(n):
        chosen = [circle[start]]
        for k in range(1, n):
            p = circle[(start + k) % n]
            if dist2(p, chosen[-1]) >= limit and dist2(p, chosen[0]) >= limit:
                chosen.append(p)
        best = max(best, len(chosen))
    return best


def scan_packings():
    """All small plane lattices, the classical lattices from coordinates, balls in a ring, polygons and rolling."""
    check = Tally()
    six = 0
    for a, b, c in itertools.product(range(1, 13), range(-12, 13), range(1, 13)):
        det = a * c - b * b
        if det <= 0:
            continue
        # a x^2 + 2 b x y + c y^2 <= min(a, c) keeps |x|, |y| within these bounds
        least = min(a, c)
        r, t = isqrt(least * c // det), isqrt(least * a // det)
        values = [a * x * x + 2 * b * x * y + c * y * y for x in range(-r, r + 1) for y in range(-t, t + 1) if x or y]
        m = min(values)
        check(3 * m * m <= 4 * det, "no plane lattice is denser than the hexagonal one")
        check((3 * m * m == 4 * det) == (values.count(m) == 6), "six contacts iff densest, among whole-number forms")
        six += values.count(m) == 6
    span3, span4 = list(itertools.product(range(-2, 3), repeat=3)), list(itertools.product(range(-2, 3), repeat=4))
    # points of the lattice in ordinary coordinates, and the volume of a cell squared
    lattices = {
        "cubic": ([v for v in span3 if any(v)], 1, 3),
        "face": ([v for v in span3 if any(v) and sum(v) % 2 == 0], 4, 3),
        "body": ([v for v in span3 if any(v) and len({x % 2 for x in v}) == 1], 16, 3),
        "four": ([v for v in span4 if any(v)], 1, 4),
        "four_even": ([v for v in span4 if any(v) and sum(v) % 2 == 0], 4, 4),
    }
    density, touch = {}, {}
    for name, (points, volume, n) in lattices.items():
        m = min(dot(v, v) for v in points)
        near = [v for v in points if dot(v, v) == m]
        density[name], touch[name] = F(m, 4) ** n / volume, len(near)
        check(all(2 * dot(u, v) <= m for u, v in itertools.permutations(near, 2)), "contacts at least 60 degrees apart")
    check([touch[k] for k in lattices] == [6, 12, 8, 8, 24], "contacts per ball")
    check(density["face"] / density["cubic"] == 2 and density["body"] / density["cubic"] == F(27, 16)
          and density["face"] / density["body"] == F(32, 27) and density["four_even"] / density["four"] == 4, "densities")
    circle, exact = circle_points(65), 0
    for ball in range(4, 57, 2):
        slope = F(isqrt(10 ** 8 * ball ** 2 // (65 ** 2 - ball ** 2)), 10 ** 4)
        bound, found = most_balls(65, ball, slope), most_apart(circle, 4 * ball ** 2)
        check(found <= bound, "balls in a ring")
        exact += found == bound
    for p, q, s in itertools.combinations(circle, 3):
        area = (q[0] - p[0]) * (s[1] - p[1]) - (q[1] - p[1]) * (s[0] - p[0])
        check(4 * 65 ** 2 * area ** 2 == dist2(p, q) * dist2(q, s) * dist2(s, p), "curvature of the circle")
    for p, q in itertools.combinations(circle, 2):
        for x in (F(1, 7), F(1, 2), F(4, 5)):
            u = [(1 - x) * a + x * b for a, b in zip(p, q)]
            check(65 ** 2 - dot(u, u) == x * (1 - x) * dist2(p, q) > 0, "a chord lies inside")
    for ri, ro, wi, wo in itertools.product((1, 2, 3), (4, 5), range(-2, 3), range(-2, 3)):
        # roll the ball by hand: its centre moves with the mean of the two contact speeds
        cage = F(wi * ri + wo * ro, 2) / F(ri + ro, 2)
        check(ri * (wi - cage) == -ro * (wo - cage), "seen from the cage the rings turn against each other")
    return {"checks": check.count, "plane_forms_with_six_contacts": six, "ball_sizes_with_exact_bound": exact}


def scan_bodies():
    """Energy bounds, conservation, stability and friction on small states."""
    check = Tally()
    falls = 0
    states = [p for p in itertools.product(range(-2, 3), repeat=3) if any(p)]
    for moments in itertools.combinations(range(1, 7), 3):
        inv = [F(1, i) for i in moments]
        for s in states:
            size, twice = dot(s, s), energy(moments, s)
            check(size * inv[2] <= twice <= size * inv[0], "energy bounds")
            check((twice == size * inv[2]) == (s[0] == s[1] == 0), "lower bound only on the major axis")
            check((twice == size * inv[0]) == (s[1] == s[2] == 0), "upper bound only on the minor axis")
            turn = cross(s, [x * i for x, i in zip(s, inv)])
            check(dot(turn, s) == 0 and dot(turn, [x * i for x, i in zip(s, inv)]) == 0, "both quantities are kept")
    sphere = [p for p in itertools.product(range(-7, 8), repeat=3) if dot(p, p) == 49]
    for moments in ((3, 4, 5), (3, 5, 8)):
        a, b = F(1, moments[0]) - F(1, moments[1]), F(1, moments[1]) - F(1, moments[2])
        for s, t in itertools.permutations(sphere, 2):
            middle = [F(x + y, 2) for x, y in zip(s, t)]
            turn = cross(middle, [x / i for x, i in zip(middle, moments)])
            if not any(turn):
                continue
            drag, move = cross(middle, turn), [y - x for x, y in zip(s, t)]
            along, across = F(dot(move, turn), dot(turn, turn)), F(dot(move, drag), dot(drag, drag))
            check(move == [along * x + across * y for x, y in zip(turn, drag)], "each step is torque and friction")
            drop = energy(moments, s) - energy(moments, t)
            check(drop == 2 * across * dot(turn, turn), "energy lost in a step")
            falls += drop > 0
            if drop == 0:
                check(b * (t[0] ** 2 + t[1] ** 2) <= (a + b) * (s[0] ** 2 + s[1] ** 2), "major axis stable")
                check(a * (t[1] ** 2 + t[2] ** 2) <= (a + b) * (s[1] ** 2 + s[2] ** 2), "minor axis stable")
    for u in (F(p, q) for p in range(0, 40) for q in (1, 7)):
        s = flip_state(3, 4, 5, u)
        check(dot(s, s) == 25 and energy((3, 5, 8), s) == 5, "the turnover keeps both quantities")
    return {"checks": check.count, "steps_that_lose_energy": falls}


def outside_reach(cells):
    """All free cells near the solid that a walk through faces joins to the outside."""
    n = max(abs(x) for p in cells for x in p) + 1
    solid, start = set(cells), (n, n, n)
    seen, todo = {start}, [start]
    while todo:
        x, y, z = todo.pop()
        for a, b, c in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)):
            p = (x + a, y + b, z + c)
            if max(map(abs, p)) <= n and p not in solid and p not in seen:
                seen.add(p)
                todo.append(p)
    return seen


def clearable(cells, radius):
    """All cells near the solid that a round tool takes, found by trying every position."""
    n = max(abs(x) for p in cells for x in p)
    tool = [(a, b) for a in range(-radius, radius + 1) for b in range(-radius, radius + 1) if a * a + b * b <= radius ** 2]
    out = set()
    for axis, way in DIRS.values():
        rest = [i for i in range(3) if i != axis]
        top = {}
        for p in cells:
            key = (p[rest[0]], p[rest[1]])
            top[key] = max(top.get(key, -n - 1), way * p[axis])
        for a, b in itertools.product(range(-n - radius, n + radius + 1), repeat=2):
            low = max([top.get((a + i, b + j), -n - 1) for i, j in tool]) + 1
            for h in range(low, n + 1):
                for i, j in tool:
                    p = [0, 0, 0]
                    p[axis], p[rest[0]], p[rest[1]] = way * h, a + i, b + j
                    if max(map(abs, p)) <= n:
                        out.add(tuple(p))
    return out


def fully_cut(cells, radius):
    n = max(abs(x) for p in cells for x in p)
    return clearable(cells, radius) | set(cells) >= set(cube(n))


def buildable(cells, reach, square):
    return [name for name in DIRS if not hanging(cells, name, reach, square)]


def scan_solids():
    """The families of the theorems for small sizes, and random solids, each by direct search."""
    check = Tally()
    for k in range(1, 5):
        cells = vaulted(k)
        check("up" in buildable(cells, 1, False), "the vault is built upwards")
        check(not outside_reach(cells) & set(vault(k)), "no walk enters the vault")
        check(not clearable(cells, 0) & set(vault(k)), "no tool enters the vault")
    for m, r in itertools.product(range(4), range(3)):
        check(not buildable(jack(m + 1), m, True), "the jack needs support")
        check(buildable(jack(m + 1), m + 1, True) == list(DIRS), "with one more cell of reach it does not")
        check(fully_cut(jack(m + 1), r), "the jack is cut")
    for k, m, r in ((1, 0, 0), (1, 1, 1), (1, 2, 2), (2, 1, 1), (2, 0, 2)):
        cells = armed(k, m)
        check(not buildable(cells, m, True) and not fully_cut(cells, 0), "neither process alone")
        block = [p for p in cube(k + m + 1) if p not in vault(k)]
        check(set(cells) <= set(block) and "up" in buildable(block, 1, False), "the block with the vault is built")
        check(set(block) - set(cells) <= clearable(cells, r), "the rest of the block is cut")
    tight = 0
    for r, m in itertools.product(range(1, 9), range(4)):
        wide = 2 * r >= (m + 1) ** 2 + 1
        check(not (wide and buildable(ball(r), m, True)), "large balls need support")
        tight += wide or bool(buildable(ball(r), m, True))
    check(tight == 32, "in this range the condition for the ball is exact")
    counts = [len(corner_rest(r)) for r in range(1, 9)]
    check(counts == [1, 3, 5, 8, 10, 14, 19, 23], "cells left in a corner")
    for r in range(1, 9):
        rule = [(x, y) for x in range(r) for y in range(r) if (r - x) ** 2 + (r - y) ** 2 > r * r]
        check(corner_rest(r) == rule, "which cells stay in a corner")
    for n, h, r in itertools.product((1, 2, 5), (1, 2), (0, 1, 2)):
        check(fully_cut(pocket(n, h), r) == (r == 0), "square holes need a tool without width")
        check("up" in buildable(pocket(n, h), 0, False), "square holes are built")
    draw, sorts = Random(11), {}
    space = cube(1)
    for _ in range(1500):
        solid = [p for p in space if draw.below(10) < 7] or [(0, 0, 0)]
        walk = outside_reach(solid)
        lost = [p for p in space if p not in solid and p not in walk]
        done = clearable(solid, 0)
        check(not done & set(solid), "a cut never takes the solid")
        check(done & set(space) <= walk, "what is cut is joined to the outside")
        wide = clearable(solid, 1)
        left = [p for p in space if p not in wide]
        check(clearable(left, 1) & set(space) == wide & set(space), "a second pass changes nothing")
        check(not lost or not fully_cut(solid, 0), "enclosed cells stay")
        ways = buildable(solid, 1, True)
        check(set(buildable(solid, 1, False)) <= set(ways), "the strict rule is stricter")
        for name in ways:
            feet = [view(name, p) for p in solid]
            low = min(f[0] for f in feet)
            check(all(any(f[0] == low and max(abs(f[1] - h[1]), abs(f[2] - h[2])) <= h[0] - low for f in feet)
                      for h in feet), "every cell lies in the cone of a foot")
        key = f"{'built' if ways else 'not_built'}_{'cut' if fully_cut(solid, 0) else 'not_cut'}"
        sorts[key] = sorts.get(key, 0) + 1
    return {"checks": check.count, "random_solids": sorts}


def stops(solid, p, e):
    """Whether the ray from p with direction e meets a closed cube of the solid. All input is whole-number data after
    scaling by the common denominator 4 of the starting points."""
    for c in solid:
        low, high = F(0), None
        for x, v, u in zip(p, e, c):
            near, far = 4 * u - x, 4 * u + 4 - x
            if v == 0:
                if near > 0 or far < 0:
                    break
                continue
            a, b = (F(near, v), F(far, v)) if v > 0 else (F(far, v), F(near, v))
            low, high = max(low, a), b if high is None else min(high, b)
            if low > high:
                break
        else:
            return True
    return False


def scan_lines():
    """Straight lines from the end of a bent channel, in many directions."""
    check = Tally()
    seen = {}
    ways = [e for e in itertools.product(range(-3, 4), repeat=3) if any(e) and gcd(gcd(*e[:2]), e[2]) == 1]
    more = [(a, 0, -b) for a in range(1, 12) for b in range(1, 12) if gcd(a, b) == 1]
    for l, h in ((3, 2), (4, 2), (3, 3), (2, 1), (3, 1), (2, 2)):
        solid = sorted(elbow(l, h), key=lambda c: abs(c[0]) + abs(c[1]) + abs(c[2] - h))
        starts = [(x, 2, 4 * h + z) for x in (1, 2, 3) for z in (1, 2, 3)]
        free = sum(not stops(solid, p, e) for p in starts for e in ways + more)
        if l >= 3 and h >= 2:
            check(free == 0, "no line reaches the end of the channel")
            check.count += len(starts) * len(ways + more) - 1
        seen[f"level_{l}_up_{h}"] = free
        check((0, 0, h) in outside_reach(solid), "a walk reaches it")
    check(seen["level_2_up_1"] > 0, "a short channel is seen through")
    solid = sorted(vaulted(1), key=lambda c: dot(c, c))
    for p in itertools.product((1, 2, 3), repeat=3):
        for e in ways:
            check(stops(solid, p, e), "no line leaves the vault")
    return {"checks": check.count, "free_lines": seen}


SCANS = {"spacing": scan_spacing, "packings": scan_packings, "bodies": scan_bodies, "solids": scan_solids,
         "lines": scan_lines}


# ------------------------------------------------------------------ the whole run
def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def run():
    for name in ("check_packing_gyro_fab.py", "test_packing_gyro_fab.py"):
        tree = ast.parse((HERE / name).read_text(encoding="utf-8"))
        require(not any(isinstance(node, ast.Assert) for node in ast.walk(tree)), "assert statement in " + name)
        require(not any(isinstance(node, ast.Constant) and isinstance(node.value, float)
                        for node in ast.walk(tree)), "decimal number in " + name)
    good = genuine()
    bad = tampered(good)
    broken = malformed(good)
    for name, c in good.items():
        got = CK.verdict(json.dumps(c))
        require(got == ("accepted", []), f"{name}: {got}")
    seen, alone = {}, set()
    for item in bad:
        got = CK.verdict(json.dumps(item["certificate"]))
        require(got == ("rejected", item["expected"]), f"{item['name']}: {got}")
        kind = item["certificate"]["kind"]
        seen.setdefault(kind, set()).update(item["expected"])
        if len(item["expected"]) == 1:
            alone.add((kind, item["expected"][0]))
    for item in broken:
        got = CK.verdict(item["text"])
        require(got == ("refused", item["expected"]), f"{item['name']}: {got}")
    order, listed = lean_tags()
    require(set(order) == set(CK.KINDS), "the two checkers have the same kinds")
    for kind in CK.KINDS:
        mine = [tag for _, tag in CK.tests(next(c for c in good.values() if c["kind"] == kind))]
        require(mine == order[kind], f"tags of {kind} differ from Checker.lean")
        require(set(mine) == seen[kind], f"tags of {kind} not all exercised: {set(mine) ^ seen[kind]}")
    require(set().union(*seen.values()) == listed, "every tag of Checker.lean occurs")
    altered = mutants(good)
    scans = {name: scan() for name, scan in SCANS.items()}
    suite = {"format": "packing-gyro-fabrication-certificates",
             "genuine": [{"name": n, "certificate": c} for n, c in good.items()],
             "tampered": bad, "malformed": broken}
    stored = json.dumps(suite, indent=1, ensure_ascii=True) + "\n"
    lean = lean_suite(good, bad)
    summary = {
        "kinds": len(CK.KINDS), "genuine_accepted": len(good), "tampered_rejected": len(bad),
        "malformed_refused": len(broken), "fault_tags": len(listed),
        "kind_tag_pairs": sum(len(v) for v in seen.values()), "pairs_seen_alone": len(alone),
        "refusal_reasons": len({r["expected"][0] for r in broken}),
        "mutants": {"total": len(altered), "accepted": sum(not f for _, f in altered),
                    "rejected": sum(bool(f) for _, f in altered),
                    "fault_tags": len({t for _, f in altered for t in f}),
                    "verdicts_sha256": digest(mutant_verdicts(altered))},
        "scans": scans, "scan_checks": sum(s["checks"] for s in scans.values()),
        "headline": headline(good),
        "certificates_sha256": digest(stored),
        "lean_suite_sha256": {k: digest(v) for k, v in lean.items()},
    }
    return summary, stored, lean


def headline(good):
    """The numbers quoted in the prose files."""
    keep = {
        "floor_none": ("bound", "largest", "separates"), "floor_tight": ("bound", "largest"),
        "lattice_hexagonal": ("shortest", "contacts", "density"), "lattice_square": ("contacts", "density"),
        "lattice_face_centred": ("shortest", "contacts", "density"), "lattice_cubic": ("contacts", "density"),
        "lattice_body_centred": ("contacts", "density"), "lattice_loose": ("contacts", "density"),
        "lattice_stacked": ("contacts", "density"), "lattice_four": ("contacts", "density"),
        "bearing_still_cage": ("innerSpin", "outerSpin", "cage", "ball"), "bearing_fixed_outer": ("cage", "ball"),
        "ring_three": ("ball", "most"), "ring_four": ("ball", "most"), "ring_six": ("ball", "most"),
        "energy_minor": ("energy",), "energy_middle": ("energy",), "energy_major": ("energy",),
        "flip_plate": ("moments", "rate"), "spin_leaves_minor": ("start", "steps", "loss"),
    }
    cells = {name: len(c["cells"]) for name, c in good.items() if "cells" in c}
    out = {name: {f: good[name][f] for f in wanted} for name, wanted in keep.items()}
    return {**out, "cells": cells, "corner_cells": [len(corner_rest(r)) for r in range(1, 9)]}


def show(summary):
    return json.dumps(summary, indent=1, sort_keys=True) + "\n"


def main(argv):
    if len(argv) == 4 and argv[1] == "--mutants" and argv[2].isdigit() and argv[3].isdigit() \
            and int(argv[2]) < int(argv[3]):
        sys.stdout.write(mutant_program(mutants(genuine()), int(argv[2]), int(argv[3])))
        return 0
    if argv[1:] == ["--mutant-verdicts"]:
        sys.stdout.write(mutant_verdicts(mutants(genuine())))
        return 0
    if argv[1:] not in ([], ["--write"], ["--core"]):
        print("usage: test_packing_gyro_fab.py [--write | --mutants PART PARTS | --mutant-verdicts]")
        return 2
    others = {}
    if argv[1:] == ["--write"]:
        # the three modes run side by side with this process
        others = {" ".join(mode): subprocess.Popen([sys.executable, *mode, str(Path(__file__).resolve()), "--core"],
                                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE) for mode in MODES}
    summary, stored, lean = run()
    text = show(summary)
    if argv[1:] == ["--core"]:
        sys.stdout.write(text)
        return 0
    if argv[1:] == ["--write"]:
        SUITE.mkdir(parents=True, exist_ok=True)
        (HERE / "certificates.json").write_text(stored, encoding="utf-8")
        for file, body in lean.items():
            (SUITE / f"{file}.lean").write_text(body, encoding="utf-8")
        modes = {}
        for mode, process in others.items():
            out, err = process.communicate()
            require(process.returncode == 0 and err == b"" and out == text.encode(),
                    "interpreter modes disagree: " + mode)
            modes["python3 " + mode] = {"exit": 0, "stderr_bytes": 0, "stdout_sha256": digest(text)}
        receipt = {"summary": summary, "modes": modes, "modes_identical": True}
        (HERE / "receipt.json").write_text(show(receipt), encoding="utf-8")
        sys.stdout.write(text)
        return 0
    receipt = json.loads((HERE / "receipt.json").read_text(encoding="utf-8"))
    require(receipt["summary"] == summary, "receipt.json differs from this run")
    require(all(m["stdout_sha256"] == digest(text) for m in receipt["modes"].values()), "stored digest differs")
    require((HERE / "certificates.json").read_text(encoding="utf-8") == stored, "certificates.json differs")
    for file, body in lean.items():
        require((SUITE / f"{file}.lean").read_text(encoding="utf-8") == body, f"Suite/{file}.lean differs")
    sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
