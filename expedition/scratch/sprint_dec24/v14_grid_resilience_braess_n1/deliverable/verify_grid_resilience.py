"""Exact verification of the certificate suite and independent re-derivation of what it claims.

Run: python3 -I -B verify_grid_resilience.py
Writes receipt.json next to this file. With --write-lean it first regenerates lean/GridResilience/Suite.lean,
the same certificates as Lean data; without it, that file must already match byte for byte.
Every number is a fractions.Fraction or an int. No bare assertion is used, so -O changes nothing.
"""

import hashlib
import importlib.util
import json
import os
import sys
from fractions import Fraction as F

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
SUITE = os.path.join(HERE, "lean", "GridResilience", "Suite.lean")


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


ck = load("grid_resilience_cert_checker")


class VerificationError(Exception):
    pass


CHECKS = [0]


def check(ok, message):
    if ok is not True:
        raise VerificationError(message)
    CHECKS[0] += 1


def v(text):
    return tuple(F(x) for x in text.split())


# ---------------------------------------------------------------- linear algebra, separate from the checker

def solve_system(rows, rhs):
    """One exact solution of a linear system, or None. Free unknowns are set to 0."""
    a = [list(map(F, r)) + [F(x)] for r, x in zip(rows, rhs)]
    n, pivots, r = len(rows[0]), [], 0
    for c in range(n):
        k = next((i for i in range(r, len(a)) if a[i][c] != 0), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        head = a[r][c]
        a[r] = [x / head for x in a[r]]
        for i in range(len(a)):
            if i != r and a[i][c] != 0:
                m = a[i][c]
                a[i] = [x - m * y for x, y in zip(a[i], a[r])]
        pivots.append(c)
        r += 1
    if any(row[n] != 0 for row in a[r:]):
        return None
    x = [F(0)] * n
    for i, c in enumerate(pivots):
        x[c] = a[i][n]
    return x


def laplacian(n, lines, b):
    m = [[F(0)] * n for _ in range(n)]
    for (s, t), w in zip(lines, b):
        m[s][s] += w
        m[t][t] += w
        m[s][t] -= w
        m[t][s] -= w
    return m


def angles(n, lines, b, p):
    """Potentials for injections p, grounded at the last node when the network is connected."""
    x = solve_system(laplacian(n, lines, b), p)
    return None if x is None else tuple(x)


def flow_of(lines, b, x):
    return tuple(w * (x[s] - x[t]) for (s, t), w in zip(lines, b))


def determinant(m):
    m, d = [list(r) for r in m], F(1)
    for c in range(len(m)):
        k = next((i for i in range(c, len(m)) if m[i][c] != 0), None)
        if k is None:
            return F(0)
        if k != c:
            m[c], m[k], d = m[k], m[c], -d
        d *= m[c][c]
        for i in range(c + 1, len(m)):
            q = m[i][c] / m[c][c]
            m[i] = [x - q * y for x, y in zip(m[i], m[c])]
    return d


def signature(m):
    """Numbers of positive, negative and zero squares of a symmetric form, by exact congruence."""
    m = [list(r) for r in m]
    pos = neg = 0
    while m:
        k = next((i for i in range(len(m)) if m[i][i] != 0), None)
        if k is None:
            pair = next(((i, j) for i in range(len(m)) for j in range(i) if m[i][j] != 0), None)
            if pair is None:
                break
            i, j = pair
            m[i] = [x + y for x, y in zip(m[i], m[j])]
            for row in m:
                row[i] += row[j]
            k = i
        d, row = m[k][k], m[k]
        pos, neg = pos + (d > 0), neg + (d < 0)
        keep = [i for i in range(len(m)) if i != k]
        m = [[m[i][j] - m[i][k] * row[j] / d for j in keep] for i in keep]
    return pos, neg, len(m)


def reachable(n, lines, start):
    seen, todo = {start}, [start]
    while todo:
        i = todo.pop()
        for s, t in lines:
            for a, b in ((s, t), (t, s)):
                if a == i and b not in seen:
                    seen.add(b)
                    todo.append(b)
    return seen


# ---------------------------------------------------------------- the suite

def swap(cert, **fields):
    """The same certificate with numbered fields replaced, for example f3=value."""
    out = list(cert)
    for name, value in fields.items():
        out[int(name[1:])] = value
    return tuple(out)


def put(values, i, x):
    return tuple(values[:i]) + (F(x),) + tuple(values[i + 1:])


SQUARE4 = (4, ((0, 1), (0, 2), (1, 3), (2, 3)))
SQUARE5 = (4, SQUARE4[1] + ((1, 2),))
P2 = v("2 0 0 -2")
SQUARE_R = v("1/2 1 1 1/2 1/2")
SQUARE_B = v("2 1 1 2 2")
SQUARE_V = v("7/5 4/5 3/5 0")

THOMSON = ("thomson", SQUARE5, SQUARE_R, P2, SQUARE_V, v("6/5 4/5 4/5 6/5 2/5"), F(14, 5))


def thomson_of(grid, r, p):
    n, lines = grid
    x = angles(n, lines, [1 / F(w) for w in r], p)
    f = flow_of(lines, [1 / F(w) for w in r], x)
    return ("thomson", grid, r, p, x, f, sum((w * g * g for w, g in zip(r, f)), F(0)))


def rayleigh_of(grid, r, r2, p):
    a, b = thomson_of(grid, r, p), thomson_of(grid, r2, p)
    return ("rayleigh", grid, r, r2, p, a[4], b[4], a[6], b[6])


RAYLEIGH = rayleigh_of(SQUARE5, v("1/2 1 1 1/2 1/2"), v("1/2 1 1 1/2 1/8"), P2)


def braess(al, be, ga, d, after, times):
    """The four-node routing example. after and times describe the state with the shortcut."""
    al, be, ga, d = F(al), F(be), F(ga), F(d)
    h = d / 2
    return ("wardrop", SQUARE5, (al, F(0), F(0), al, F(0)), (F(0), be, be, F(0), ga), 0, 3, d, (h,) * 4,
            (F(0), al * h, be, be + al * h), after, times, be + al * h, times[3])


BRAESS = braess(1, 1, 0, 1, v("1 0 0 1 1"), v("0 1 1 2"))
THERMAL = ("thermal", SQUARE5, SQUARE_B, (F(11, 10),) * 5, P2, v("3/2 1 1/2 0"), SQUARE_V, 0)

FIVE = (5, ((0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4)))
FIVE_P = v("4 1 -1 -1 -3")
UNIT8 = (F(1),) * 8
WEAK = v("1 2 3 1 3/2 1 1 1")
STRONG = v("2 5/2 3 3/2 2 1 2 3/2")
FIVE_V = angles(5, FIVE[1], UNIT8, FIVE_P)


def cascade_of(grid, b, C, p, first, side):
    n, lines = grid
    gone, rounds = {first}, []
    while True:
        live = [F(0) if e in gone else w for e, w in enumerate(b)]
        x = angles(n, lines, live, p)
        if x is None:
            break
        f = flow_of(lines, live, x)
        hot = tuple(e for e in range(len(lines)) if e not in gone and abs(f[e]) > C[e])
        if not hot:
            raise VerificationError("the example stops short of a blackout")
        rounds.append((x, hot))
        gone |= set(hot)
    return ("cascade", grid, b, C, p, angles(n, lines, b, p), first, tuple(rounds), side)


SIDE01 = (True, True, False, False, False)
CASCADE = cascade_of(FIVE, UNIT8, WEAK, FIVE_P, 4, SIDE01)
FOUR_WAY = (5, ((0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (2, 4), (3, 4)))


def unit(n, s, t):
    return tuple(F(int(i == s) - int(i == t)) for i in range(n))


def secure_of(grid, b, C, p, bridges=()):
    n, lines = grid
    plans = []
    for l, (s, t) in enumerate(lines):
        if l in bridges:
            side = reachable(n, lines[:l] + lines[l + 1:], s)
            plans.append(("bridge", tuple(i in side for i in range(n))))
        else:
            plans.append(("reroute", angles(n, lines, b, unit(n, s, t))))
    return ("secure", grid, b, C, p, angles(n, lines, b, p), tuple(plans))


SECURE = secure_of(FIVE, UNIT8, STRONG, FIVE_P)
RADIAL = (4, ((0, 1), (1, 2), (0, 2), (2, 3)))
SECURE_RADIAL = secure_of(RADIAL, v("1 1 1 1"), v("3 2 3 1"), v("2 0 -1 -1"), bridges=(3,))
CHAIN = (3, ((0, 1), (1, 2)))
SECURE_CHAIN = secure_of(CHAIN, v("1 1"), v("2 2"), v("1 0 -1"), bridges=(0, 1))

ISLAND = ("island", FIVE, FIVE_P, (4, 3, 1, 2), SIDE01)
PAIR = (2, ((0, 1),))
TRIANGLE = (3, ((0, 1), (0, 2), (2, 1)))
UNSYNC_MESH = ("unsync", FIVE, v("1 1 3/2 1/2 1 1 1 1"), v("4 1 -1 -1 -3"), SIDE01)


def phase(t):
    """A rational point on the unit circle at angle 2 atan t."""
    t = F(t)
    return (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)


def powers(grid, k, x, y):
    n, lines = grid
    out = [F(0)] * n
    for (s, t), w in zip(lines, k):
        f = w * (y[s] * x[t] - x[s] * y[t])
        out[s] += f
        out[t] -= f
    return tuple(out)


def cosines(lines, x, y):
    return [x[s] * x[t] + y[s] * y[t] for s, t in lines]


def tree_routes(grid, tree):
    """Unit flows from every node to node 0 along the spanning tree given by line numbers."""
    n, lines = grid
    routes, known = {0: (F(0),) * len(lines)}, True
    while known and len(routes) < n:
        known = False
        for l in tree:
            for (a, b), sign in ((lines[l], 1), (lines[l][::-1], -1)):
                if b in routes and a not in routes:
                    routes[a] = put(routes[b], l, sign)
                    known = True
    return tuple(routes[i] for i in range(n)), unit(n, 0, n)


def electrical_routes(grid, c):
    """Flows of least cost from every node to the uniform profile."""
    n, lines = grid
    q = (F(1, n),) * n
    return tuple(flow_of(lines, c, angles(n, lines, c, tuple(F(int(i == j)) - q[j] for j in range(n))))
                 for i in range(n)), q


def cohesive_of(grid, k, ts, routing):
    n, lines = grid
    pts = [phase(t) for t in ts]
    x, y = tuple(a for a, _ in pts), tuple(b for _, b in pts)
    c = [w * z for w, z in zip(k, cosines(lines, x, y))]
    routes, q = routing(c)
    cost = sum((g * g / w for r in routes for g, w in zip(r, c)), F(0))
    return ("cohesive", grid, k, powers(grid, k, x, y), x, y, q, routes, 1 / cost)


RING = (4, ((0, 1), (1, 2), (2, 3), (3, 0)))
COHESIVE = ("cohesive", PAIR, v("1"), v("3/5 -3/5"), v("4/5 1"), v("3/5 0"), v("1/2 1/2"), (v("1/2"), v("-1/2")),
            F(8, 5))
COHESIVE_TREE = cohesive_of(RING, v("2 1 1 3"), ("1/2", "1/3", "0", "1/4"), lambda c: tree_routes(RING, (0, 1, 2)))
COHESIVE_BEST = cohesive_of(RING, v("2 1 1 3"), ("1/2", "1/3", "0", "1/4"), lambda c: electrical_routes(RING, c))
SADDLE = ("saddle", PAIR, v("1"), v("3/5 -3/5"), v("-4/5 1"), v("3/5 0"), v("1 -1"))
SADDLE_MESH_X = tuple(phase(t)[0] for t in ("3", "1/3", "0"))
SADDLE_MESH_Y = tuple(phase(t)[1] for t in ("3", "1/3", "0"))
SADDLE_MESH = ("saddle", (3, ((0, 1), (1, 2), (0, 2))), v("1 2 2"),
               powers((3, ((0, 1), (1, 2), (0, 2))), v("1 2 2"), SADDLE_MESH_X, SADDLE_MESH_Y),
               SADDLE_MESH_X, SADDLE_MESH_Y, v("2 -1 -1"))

LUMPED = ("lumped", F(8), F(2), F(1), F(1, 8), F(1, 2))
GOVERNOR = ("governor", F(8), F(1, 2), F(1), F(1, 8), F(1, 2))
RAMP = ("ramp", F(5), F(1, 5), F(1), F(1, 2))
TURBINE = ("turbine", F(8), F(1), F(20), F(1, 2), F(1), F(1, 8), F(3, 25))
TWO_AREA = ("twoArea", F(4), F(6), F(1), F(1), F(10), F(1), F(1, 4), F(3, 2))
UNDERSIZED = ("undersized", F(6), F(1, 2), F(1), F(1, 4), F(1, 2))
RUN = ("run", F(6), F(0), F(1, 2), F(1), F(1), F(1, 2), 4)
PLACEMENT = ("placement", v("3 5 1"), v("1 1/2 3/4"), v("1 0 2"), F(1, 4), F(3))

GENUINE = [
    ("braced square, least dissipation 14/5", THOMSON),
    ("five buses with unequal resistances", thomson_of(FIVE, v("1 2 1/2 3 1 1 2/3 1"), FIVE_P)),
    ("weaker brace, lower dissipation", RAYLEIGH),
    ("three lines improved at once", rayleigh_of(FIVE, v("1 2 1/2 3 1 1 2/3 1"), v("1 1 1/2 1 1 1/2 2/3 1"), FIVE_P)),
    ("Braess 1968 pattern, 3/2 to 2", BRAESS),
    ("all three routes in use", braess(1, 1, 0, "3/2", v("1 1/2 1/2 1 1/2"), v("0 1 1 2"))),
    ("shortcut with its own delay", braess(2, 3, "1/2", 1, v("1 0 0 1 1"), v("0 2 5/2 9/2"))),
    ("square overloaded by a new brace", THERMAL),
    ("weak brace, tight limit", ("thermal", SQUARE5, v("2 1 1 2 1/10"), (F(101, 100),) * 5, P2, v("3/2 1 1/2 0"),
                                 angles(4, SQUARE5[1], v("2 1 1 2 1/10"), P2), 3)),
    ("five buses with raised limits", SECURE),
    ("triangle feeding a radial bus", SECURE_RADIAL),
    ("two buses cut off", ISLAND),
    ("sink cut off by its last line", ("island", CHAIN, v("1 0 -1"), (1,), (False, False, True))),
    ("one loss, three more trips, blackout", CASCADE),
    ("seven lines, equal limits", cascade_of(FOUR_WAY, (F(1),) * 7, (F(2),) * 7, v("4 -1 0 0 -3"), 1,
                                          (True, False, False, False, False))),
    ("two parallel corridors trip together", cascade_of((4, ((0, 3), (0, 1), (1, 3), (0, 2), (2, 3))), v("2 1 1 1 1"),
                                                   v("3 1 5/4 1 5/4"), v("3 0 0 -3"), 0, (True, False, False, False))),
    ("two buses above their coupling", ("unsync", PAIR, v("1"), v("101/100 -101/100"), (True, False))),
    ("mesh cut of capacity 4 asked for 5", UNSYNC_MESH),
    ("two buses, exact margin 8/5", COHESIVE),
    ("ring, routes along a spanning tree", COHESIVE_TREE),
    ("ring, electrical routes", COHESIVE_BEST),
    ("two buses on the far branch", SADDLE),
    ("mesh with one node past a quarter turn", SADDLE_MESH),
    ("one area, both limits attained", LUMPED),
    ("integrating governor, both limits attained", GOVERNOR),
    ("ramping reserve, limit attained", RAMP),
    ("lagging turbine", TURBINE),
    ("two areas with a tie line", TWO_AREA),
    ("inertia too small for the nadir", UNDERSIZED),
    ("inertia too small for the first rate", ("undersized", F(3), F(9), F(1), F(1, 4), F(1, 2))),
    ("four steps to leave the band", RUN),
    ("damping delays the exit", ("run", F(6), F(1, 5), F(1, 2), F(1), F(1), F(1, 2), 5)),
    ("three areas, two short of inertia", PLACEMENT),
]


def with_line(cert, line, *per_line):
    """Insert a line in front, with one number for each listed per-line field."""
    out = list(cert)
    n, lines = out[1]
    out[1] = (n, (line,) + lines)
    for field, x in per_line:
        out[field] = (F(x),) + tuple(out[field])
    return tuple(out)


def append_line(cert, line, *per_line):
    out = list(cert)
    n, lines = out[1]
    out[1] = (n, lines + (line,))
    for field, x in per_line:
        out[field] = tuple(out[field]) + (F(x),)
    return tuple(out)


def longer(cert, field):
    return swap(cert, **{"f%d" % field: tuple(cert[field]) + (F(0),)})


def negative_line():
    """A consistent thermal certificate in which the new line has negative susceptance."""
    b = v("2 1 1 2 -1/2")
    return ("thermal", SQUARE5, b, (F(11, 10),) * 5, P2, v("3/2 1 1/2 0"), angles(4, SQUARE5[1], b, P2), 1)


ROOMY = (F(9),) * 8
SIGNED_B = v("1 1 1 1 1 1 1 -1/10")
NEGATIVE_R = v("1/2 1 1 1/2 -4")
FAR_PAIR = swap(COHESIVE, f4=v("-4/5 1"), f8=F(1))
BIG_X, BIG_Y = v("8/5 1"), v("6/5 0")
LATE = braess(1, 1, 0, 1, v("1 0 1/10 9/10 9/10"), v("0 1 1 19/10"))

TAMPERED = [
    ("line to a node that does not exist", append_line(THOMSON, (3, 7), (2, 1), (5, 0)), "badNetwork"),
    ("one injection too many", longer(THOMSON, 3), "lengthMismatch"),
    ("negative resistance", thomson_of(SQUARE5, NEGATIVE_R, P2), "badResistance"),
    ("feasible flow without a potential", swap(THOMSON, f5=v("1 1 1 1 0"), f6=F(3)), "ohmViolated"),
    ("flow for a different demand", swap(THOMSON, f3=v("3 0 0 -3")), "kclViolated"),
    ("understated dissipation", swap(THOMSON, f6=F(13, 5)), "wrongEnergy"),
    ("line to a node that does not exist", append_line(RAYLEIGH, (3, 7), (2, 1), (3, 1)), "badNetwork"),
    ("one potential too many", longer(RAYLEIGH, 6), "lengthMismatch"),
    ("negative resistance after the change", rayleigh_of(SQUARE5, SQUARE_R, NEGATIVE_R, P2), "badResistance"),
    ("resistance raised instead of lowered",
     rayleigh_of(SQUARE5, v("1/2 1 1 1/2 1/8"), v("1/2 1 1 1/2 1/2"), P2), "resistanceRaised"),
    ("different demand", swap(RAYLEIGH, f4=v("3 0 0 -3")), "kclViolated"),
    ("overstated gain", swap(RAYLEIGH, f8=F(5, 2)), "wrongEnergy"),
    ("road to a node that does not exist", swap(with_line(BRAESS, (3, 7), (2, 0), (3, 1), (7, 0), (9, 0))),
     "badNetwork"),
    ("one arrival time too many", longer(BRAESS, 8), "lengthMismatch"),
    ("delay that falls with load", swap(BRAESS, f2=v("1 -1 0 1 0"), f3=v("0 3/2 1 0 0")), "badDelay"),
    ("traffic for a different demand", swap(BRAESS, f6=F(2)), "kclViolated"),
    ("negative traffic", swap(BRAESS, f3=v("0 5/4 5/4 0 0"), f8=v("0 1/2 5/4 7/4"), f9=v("5/4 -1/4 -1/4 5/4 3/2"),
                          f10=v("0 5/4 5/4 5/2"), f11=F(7, 4), f12=F(5, 2)), "negativeFlow"),
    ("faster route left unused", swap(BRAESS, f9=v("1 0 1 0 0"), f10=v("0 1 2 2")), "shortcutOpen"),
    ("a tenth of the traffic on a slower route", LATE, "usedNotTight"),
    ("overstated time", swap(BRAESS, f12=F(5, 2)), "wrongTime"),
    ("light traffic, the shortcut helps", braess(1, 1, 0, "1/2", v("1/2 0 0 1/2 1/2"), v("0 1/2 1/2 1")), "noParadox"),
    ("heavy traffic, the shortcut is idle", braess(1, 1, 0, 2, v("1 1 1 1 0"), v("0 1 1 2")), "noParadox"),
    ("line to a node that does not exist", swap(with_line(THERMAL, (3, 7), (2, 1), (3, 1)), f7=1), "badNetwork"),
    ("the new line named as the overloaded one", swap(THERMAL, f7=4), "badNetwork noOverload"),
    ("one angle too many", longer(THERMAL, 5), "lengthMismatch"),
    ("negative susceptance", negative_line(), "badSusceptance"),
    ("angles after the change off by a little", swap(THERMAL, f6=v("3/2 4/5 3/5 0")), "kclViolated"),
    ("line already over its limit", swap(THERMAL, f3=(F(9, 10),) * 5), "intactOverload"),
    ("line that is relieved, not overloaded", swap(THERMAL, f7=1), "noOverload"),
    ("limit just high enough", swap(THERMAL, f3=(F(6, 5),) * 5), "noOverload"),
    ("line to a node that does not exist",
     swap(append_line(SECURE, (4, 7), (2, 1), (3, 1)), f6=SECURE[6] + (("bridge", (True,) * 5),)), "badNetwork"),
    ("one line without a plan", swap(SECURE, f6=SECURE[6][:-1]), "lengthMismatch notABridge"),
    ("one limit too many", longer(SECURE, 3), "lengthMismatch"),
    ("negative susceptance", secure_of(FIVE, SIGNED_B, ROOMY, FIVE_P), "badSusceptance"),
    ("angles for a different load", swap(SECURE, f4=v("4 1 -1 -2 -2")), "kclViolated"),
    ("overloaded before any outage", swap(SECURE_CHAIN, f3=v("1/2 2")), "intactOverload"),
    ("scaled transfer pattern",
     swap(SECURE, f3=ROOMY, f6=(("reroute", tuple(x * F(9, 10) for x in SECURE[6][0][1])),) + SECURE[6][1:]),
     "badTransfer"),
    ("bridge declared as an ordinary line",
     swap(SECURE_RADIAL, f6=SECURE_RADIAL[6][:3] + (("reroute", v("0 0 0 -1")),)), "islanding"),
    ("limits that only hold before outages", swap(SECURE, f3=WEAK), "outageOverload"),
    ("one limit lowered by a hundredth of its load", swap(SECURE, f3=put(STRONG, 1, F(52, 21) * F(99, 100))),
     "outageOverload"),
    ("ordinary line declared as a bridge", swap(SECURE, f6=(("bridge", (True,) + (False,) * 4),) + SECURE[6][1:]),
     "notABridge"),
    ("line to a node that does not exist", swap(ISLAND, f1=(5, FIVE[1] + ((4, 7),))), "badNetwork"),
    ("side with a missing entry", swap(ISLAND, f4=SIDE01[:4]), "lengthMismatch"),
    ("one crossing line still in service", swap(ISLAND, f3=(4, 3, 1)), "cutNotSevered"),
    ("island that balances itself", swap(ISLAND, f2=v("1 -1 1 1 -2")), "cutBalanced"),
    ("line to a node that does not exist", append_line(CASCADE, (4, 7), (2, 1), (3, 1)), "badNetwork"),
    ("one injection too many", longer(CASCADE, 4), "lengthMismatch"),
    ("line of zero susceptance", append_line(CASCADE, (2, 3), (2, 0), (3, 1)), "badSusceptance"),
    ("last angles off by a little",
     swap(CASCADE, f7=CASCADE[7][:2] + ((put(CASCADE[7][2][0], 0, F(501, 100)), CASCADE[7][2][1]),)), "kclViolated"),
    ("a line exactly at its limit before the loss", swap(CASCADE, f3=put(put(WEAK, 4, 1), 5, 1)), "intactOverload"),
    ("one trip too many", swap(CASCADE, f7=CASCADE[7][:2] + ((CASCADE[7][2][0], (2, 5)),)), "wrongTrip"),
    ("raised limit stops the second round", swap(CASCADE, f3=put(WEAK, 1, F(9, 4))), "wrongTrip"),
    ("trace that stops early", swap(CASCADE, f7=CASCADE[7][:2]), "cutNotSevered"),
    ("whole network named as the island", swap(CASCADE, f8=(True,) * 5), "cutBalanced"),
    ("line to a node that does not exist", swap(UNSYNC_MESH, f1=(5, FIVE[1] + ((4, 7),)), f2=UNSYNC_MESH[2] + (F(1),)),
     "badNetwork"),
    ("one coupling too many", longer(UNSYNC_MESH, 2), "lengthMismatch"),
    ("negative coupling", swap(UNSYNC_MESH, f2=v("1 1 3/2 1/2 1 1 1 -1")), "badCoupling"),
    ("transfer equal to the capacity", swap(UNSYNC_MESH, f3=v("3 1 -1 -1 -2")), "cutNotViolated"),
    ("a lockable transfer declared impossible", ("unsync", PAIR, v("1"), v("3/5 -3/5"), (True, False)), "cutNotViolated"),
    ("line to a node that does not exist",
     swap(append_line(COHESIVE, (1, 7), (2, 1)), f7=(v("1/2 0"), v("-1/2 0"))), "badNetwork notCohesive"),
    ("one coupling too many", longer(COHESIVE, 2), "lengthMismatch"),
    ("negative coupling", swap(COHESIVE, f2=v("-1"), f3=v("-3/5 3/5")), "badCoupling"),
    ("phase off the unit circle", swap(COHESIVE, f3=v("6/5 -6/5"), f4=BIG_X, f5=BIG_Y), "notUnit"),
    ("injections off by a hundredth", swap(COHESIVE, f3=v("61/100 -61/100")), "powerMismatch"),
    ("far branch declared cohesive", FAR_PAIR, "notCohesive"),
    ("route that loses a tenth of its unit", swap(COHESIVE, f7=(v("9/20"), v("-1/2"))), "badRoute"),
    ("zero margin", swap(COHESIVE, f8=F(0)), "badMargin"),
    ("margin raised by a hundredth", swap(COHESIVE, f8=F(161, 100)), "marginTooLarge"),
    ("tree routes with the margin of the best routes", swap(COHESIVE_TREE, f8=COHESIVE_BEST[8]), "marginTooLarge"),
    ("line to a node that does not exist", append_line(SADDLE, (1, 7), (2, 1)), "badNetwork"),
    ("one direction entry too many", longer(SADDLE, 6), "lengthMismatch"),
    ("negative coupling", swap(SADDLE, f2=v("-1"), f3=v("-3/5 3/5"), f4=v("4/5 1")), "badCoupling"),
    ("phase off the unit circle", swap(SADDLE, f3=v("6/5 -6/5"), f4=v("-8/5 1"), f5=BIG_Y), "notUnit"),
    ("injections off by a hundredth", swap(SADDLE, f3=v("61/100 -61/100")), "powerMismatch"),
    ("direction that moves the average", swap(SADDLE, f6=v("1 0")), "notCentered"),
    ("near branch declared a saddle", swap(SADDLE, f4=v("4/5 1")), "notNegative"),
    ("negative loss", swap(LUMPED, f3=F(-1)), "badParameters"),
    ("inertia one percent short", swap(LUMPED, f1=F(792, 100)), "rocofTooFast"),
    ("extra inertia offered for missing droop", swap(LUMPED, f1=F(800), f2=F(199, 100)), "droopTooWeak"),
    ("extra droop offered for missing inertia", swap(LUMPED, f1=F(799, 100), f2=F(200)), "rocofTooFast"),
    ("negative deviation limit", swap(GOVERNOR, f5=F(-1, 2)), "badParameters"),
    ("tighter rate limit", swap(GOVERNOR, f4=F(1, 9)), "rocofTooFast"),
    ("governor one percent slow", swap(GOVERNOR, f2=F(99, 200)), "nadirTooLow"),
    ("negative loss", swap(RAMP, f3=F(-1)), "badParameters"),
    ("ramp one percent slow", swap(RAMP, f2=F(99, 500)), "nadirTooLow"),
    ("negative load damping", swap(TURBINE, f2=F(-1, 2), f7=F(1, 7)), "badParameters"),
    ("inertia below the rate limit", swap(TURBINE, f1=F(79, 10), f7=F(1, 5)), "rocofTooFast"),
    ("limit below the final error", swap(TURBINE, f7=F(1, 25)), "droopTooWeak nadirTooLow"),
    ("negative deviation limit", swap(TURBINE, f7=F(-1)), "droopTooWeak"),
    ("limit between final error and overshoot", swap(TURBINE, f7=F(1, 10)), "nadirTooLow"),
    ("negative damping in one area", swap(TWO_AREA, f3=F(-1, 4), f4=F(9, 4)), "badParameters"),
    ("lumped inertia used for a local loss", swap(TWO_AREA, f7=F(1, 10)), "rocofTooFast"),
    ("limit below the final error", swap(TWO_AREA, f8=F(1, 4)), "droopTooWeak nadirTooLow"),
    ("negative deviation limit", swap(TWO_AREA, f8=F(-3, 2)), "droopTooWeak"),
    ("limit between final error and swing", swap(TWO_AREA, f8=F(4, 5)), "nadirTooLow"),
    ("negative deviation limit", swap(UNDERSIZED, f5=F(-1, 2)), "badParameters"),
    ("inertia that is just enough", swap(UNDERSIZED, f1=F(8)), "noViolation"),
    ("negative damping", swap(RUN, f2=F(-1, 10)), "badParameters"),
    ("one step too early", swap(RUN, f7=2), "noViolation"),
    ("negative rate limit", ("placement", v("1"), v("-2"), v("0"), F(-1), F(0)), "badParameters"),
    ("one loss too many", longer(PLACEMENT, 2), "lengthMismatch"),
    ("inertia taken from a strong area", swap(PLACEMENT, f3=v("1 -1 2"), f5=F(2)), "negativeInertia"),
    ("inertia placed in the wrong area", swap(PLACEMENT, f3=v("0 1 2")), "areaUnderInertia"),
    ("understated total", swap(PLACEMENT, f5=F(5, 2)), "wrongTotal"),
    ("more inertia than needed", swap(PLACEMENT, f3=v("1 1/2 2"), f5=F(7, 2)), "notMinimal"),
]

MALFORMED = [
    ("not a sequence", 7),
    ("empty certificate", ()),
    ("unknown kind", ("perpetual", F(1))),
    ("kind that is not a word", ((1, 2), F(1))),
    ("missing field", LUMPED[:-1]),
    ("extra field", LUMPED + (F(1),)),
    ("text instead of a number", swap(LUMPED, f1="8")),
    ("truth value instead of a number", swap(LUMPED, f1=True)),
    ("nothing instead of a number", swap(LUMPED, f1=None)),
    ("complex number", swap(LUMPED, f1=complex(1, 0))),
    ("number instead of a truth value", swap(UNSYNC_MESH, f4=(1, 1, 0, 0, 0))),
    ("negative number of nodes", swap(THOMSON, f1=(-1, SQUARE5[1]))),
    ("negative node", swap(THOMSON, f1=(4, SQUARE5[1][:4] + ((-1, 2),)))),
    ("fractional node", swap(THOMSON, f1=(4, SQUARE5[1][:4] + ((F(1), 2),)))),
    ("line with three ends", swap(THOMSON, f1=(4, SQUARE5[1][:4] + ((1, 2, 3),)))),
    ("network of a billion nodes", swap(THOMSON, f1=(10 ** 9, SQUARE5[1]))),
    ("number instead of a list", swap(THOMSON, f2=F(1))),
    ("unknown plan", swap(SECURE, f6=(("hope", v("0")),) + SECURE[6][1:])),
    ("round without its trips", swap(CASCADE, f7=(CASCADE[7][0][:1],))),
]

MALFORMED_JSON = [
    ("decimal number", '["lumped", 8, 2, 1, 0.125, "1/2"]'),
    ("not a number", '["lumped", NaN, 2, 1, "1/8", "1/2"]'),
    ("zero denominator", '["lumped", "8/0", 2, 1, "1/8", "1/2"]'),
    ("spelled exponent", '["lumped", "8e0", 2, 1, "1/8", "1/2"]'),
    ("object instead of an array", '{"kind": "lumped"}'),
    ("unfinished text", '["lumped", 8, 2'),
]


# ---------------------------------------------------------------- the same suite as Lean data

def lean_number(x):
    x = F(x)
    s = str(abs(x.numerator)) + ("" if x.denominator == 1 else "/" + str(x.denominator))
    return s if x >= 0 else "-" + s


def lean_value(kind, value):
    if kind == "q":
        s = lean_number(value)
        return s if s.isdigit() else "(" + s + ")"
    if kind == "n":
        return str(value)
    if kind == "grid":
        return "⟨%d, [%s]⟩" % (value[0], ", ".join("(%d, %d)" % line for line in value[1]))
    if kind == "plans":
        return "[" + ", ".join("." + name + " " + lean_value("lq" if name == "reroute" else "lb", data)
                               for name, data in value) + "]"
    if kind == "rounds":
        return "[" + ", ".join("(%s, %s)" % (lean_value("lq", a), lean_value("ln", b)) for a, b in value) + "]"
    if kind == "llq":
        return "[" + ", ".join(lean_value("lq", x) for x in value) + "]"
    word = {"lq": lean_number, "ln": str, "lb": lambda x: "true" if x else "false"}[kind]
    return "[" + ", ".join(word(x) for x in value) + "]"


def lean_cert(cert):
    cert = ck.normalize(cert)
    return "." + cert[0] + " " + " ".join(lean_value(t, x) for t, x in zip(ck.KINDS[cert[0]], cert[1:]))


def lean_suite():
    out = ["import GridResilience.Soundness", "set_option autoImplicit false", "namespace GridResilience",
           "/-! ## 11. The certificate suite, evaluated by the kernel", "",
           "Generated by `verify_grid_resilience.py --write-lean` from the list that the Python checker is tested on.",
           "The verifier fails unless this file equals its own rendering, so both checkers see the same data. -/", "",
           "/-- Certificates that must be accepted. -/", "def genuine : List Cert := ["]
    for i, (name, cert) in enumerate(GENUINE):
        out += ["  -- " + name, "  " + lean_cert(cert) + ("," if i + 1 < len(GENUINE) else "]")]
    out += ["", "/-- Certificates that must be rejected, each with the exact list of its faults. -/",
            "def tampered : List (Cert × List Tag) := ["]
    for i, (name, cert, tags) in enumerate(TAMPERED):
        out += ["  -- " + name, "  (%s, [%s])%s" % (lean_cert(cert), ", ".join("." + t for t in tags.split()),
                                                    "," if i + 1 < len(TAMPERED) else "]")]
    out += ["", "theorem genuine_accepted : ∀ c ∈ genuine, faults c = [] := by decide +kernel", "",
            "/-- Every accepted certificate of the suite proves its claim. -/",
            "theorem genuine_claims : ∀ c ∈ genuine, Claim c := fun c h => sound c (genuine_accepted c h)", "",
            "theorem tampered_rejected : ∀ p ∈ tampered, faults p.1 = p.2 ∧ p.2 ≠ [] := by decide +kernel", "",
            "theorem suite_size : genuine.length = %d ∧ tampered.length = %d := by decide" % (len(GENUINE), len(TAMPERED)),
            "end GridResilience", ""]
    return "\n".join(out)


# ---------------------------------------------------------------- is the claim true? asked without the checker

def subsets(n):
    return [tuple(bool(m >> i & 1) for i in range(n)) for m in range(1 << n)]


def across(lines, k, side):
    return sum((w for (s, t), w in zip(lines, k) if side[s] != side[t]), F(0))


def inner(p, side):
    return sum((x for x, i in zip(p, side) if i), F(0))


def distances(n, lines, delay, s):
    """Shortest times from s by relaxation. Every delay must be nonnegative."""
    w = [None] * n
    w[s] = F(0)
    for _ in range(n):
        for (a, b), x in zip(lines, delay):
            if w[a] is not None and (w[b] is None or w[a] + x < w[b]):
                w[b] = w[a] + x
    return w


def equilibrium_time(n, lines, a, c, f, s, t, d):
    """The travel time if f is an equilibrium: all traffic together spends d times the shortest time."""
    net = [F(0)] * n
    for (i, j), x in zip(lines, f):
        net[i] += x
        net[j] -= x
    want = tuple(d * u for u in unit(n, s, t))
    if tuple(net) != want or min(f) < 0:
        return None
    delay = [x * g + y for x, g, y in zip(a, f, c)]
    far = distances(n, lines, delay, s)[t]
    return far if sum((g * x for g, x in zip(f, delay)), F(0)) == d * far else None


def limits_hold(n, lines, b, C, p):
    """None if the power balance has no solution, otherwise whether every line stays within its limit."""
    x = angles(n, lines, b, p)
    return None if x is None else all(abs(f) <= c for f, c in zip(flow_of(lines, b, x), C))


def without(b, gone):
    return [F(0) if e in gone else w for e, w in enumerate(b)]


def midpoint(rows, push, h, steps):
    """States of x' = A x + push from rest, by midpoint steps solved as linear systems."""
    n = len(rows)
    left = [[F(int(i == j)) - h * rows[i][j] / 2 for j in range(n)] for i in range(n)]
    x, out = [F(0)] * n, []
    for _ in range(steps):
        rhs = [x[i] + h * push[i] + h * sum((rows[i][j] * x[j] for j in range(n)), F(0)) / 2 for i in range(n)]
        x = solve_system(left, rhs)
        out.append(x)
    return [[F(0)] * n] + out


def stays(rows, push, watched, R, W, h, steps):
    """Do the first `watched` coordinates keep their rates within R and their values within W?"""
    for x in midpoint(rows, push, h, steps):
        rate = [push[i] + sum((a * y for a, y in zip(rows[i], x)), F(0)) for i in range(watched)]
        if any(abs(r) > R for r in rate) or any(abs(y) > W for y in x[:watched]):
            return False
    return True


def confirm(cert):
    """Is the claim of this certificate true? Decided by elimination, search and simulation, not by the checker."""
    kind, f = cert[0], cert[1:]
    if kind in ("thomson", "rayleigh", "wardrop", "thermal", "secure", "island", "cascade", "unsync", "cohesive", "saddle"):
        n, lines = f[0]
    if kind == "thomson":
        _, r, p, _, flow, E = f
        best = thomson_of(f[0], r, p)
        return best[5] == flow and best[6] == E
    if kind == "rayleigh":
        _, r, r2, p, _, _, E, E2 = f
        return thomson_of(f[0], r, p)[6] == E and thomson_of(f[0], r2, p)[6] == E2 and E2 <= E
    if kind == "wardrop":
        _, a, c, s, t, d, f1, _, f2, _, T, T2 = f
        return (equilibrium_time(n, lines[:-1], a[:-1], c[:-1], f1, s, t, d) == T
                and equilibrium_time(n, lines, a, c, f2, s, t, d) == T2 and T < T2)
    if kind == "thermal":
        _, b, C, p, _, _, e = f
        g = flow_of(lines, b, angles(n, lines, b, p))
        return limits_hold(n, lines[:-1], b[:-1], C, p) is True and abs(g[e]) > C[e]
    if kind == "secure":
        _, b, C, p, _, plans = f
        for l, (s, t) in enumerate(lines):
            bridge = t not in reachable(n, lines[:l] + lines[l + 1:], s)
            if bridge != (plans[l][0] == "bridge"):
                return False
            held = limits_hold(n, lines, without(b, {l}), C, p)
            if held is False or (held is None and not bridge):
                return False
        return limits_hold(n, lines, b, C, p) is True
    if kind == "island":
        _, p, out, _ = f
        return angles(n, lines, without([F(1)] * len(lines), set(out)), p) is None
    if kind == "cascade":
        _, b, C, p, _, first, rounds, _ = f
        if not all(abs(g) < c for g, c in zip(flow_of(lines, b, angles(n, lines, b, p)), C)):
            return False
        gone = {first}
        for _, trips in rounds:
            live = without(b, gone)
            x = angles(n, lines, live, p)
            if x is None:
                return False
            g = flow_of(lines, live, x)
            hot = {e for e in range(len(lines)) if e not in gone and abs(g[e]) > C[e]}
            if not hot or hot != set(trips):
                return False
            gone |= hot
        return angles(n, lines, without(b, gone), p) is None
    if kind == "unsync":
        _, k, P, _ = f
        return any(abs(inner(P, S)) > across(lines, k, S) for S in subsets(n))
    if kind == "cohesive":
        _, k, P, x, y, _, _, lam = f
        c = [w * z for w, z in zip(k, cosines(lines, x, y))]
        m = laplacian(n, lines, c)
        gap = [[m[i][j] - lam * (F(int(i == j)) - F(1, n)) for j in range(n)] for i in range(n)]
        return (powers(f[0], k, x, y) == P and min(c) > 0 and lam > 0 and signature(m) == (n - 1, 0, 1)
                and signature(gap)[1] == 0)
    if kind == "saddle":
        _, k, P, x, y, _ = f
        m = laplacian(n, lines, [w * z for w, z in zip(k, cosines(lines, x, y))])
        return powers(f[0], k, x, y) == P and signature(m)[1] > 0
    if kind == "lumped":
        M, D, P, R, W = f
        return stays([[-D / M]], [-P / M], 1, R, W, M / D, 12) and P / D <= W
    if kind == "governor":
        M, k, P, R, W = f
        return all(stays([[-D / M, 1 / M], [-k, F(0)]], [-P / M, F(0)], 1, R, W, h, 12)
                   for D in (F(0), M / 9) for h in (F(1), F(1, 3)))
    if kind == "ramp":
        M, r, P, W = f
        return all(abs(-P * t + r * t * t / 2) <= M * W for t in (P / r * F(i, 12) for i in range(13)))
    if kind == "turbine":
        M, D, k, T, P, R, W = f
        return all(stays([[-D / M, 1 / M], [-k / T, -1 / T]], [-P / M, F(0)], 1, R, W, h, 16) for h in (F(1, 2), F(1, 7)))
    if kind == "twoArea":
        M1, M2, D1, D2, T, P, R, W = f
        rows = [[-D1 / M1, F(0), -1 / M1], [F(0), -D2 / M2, 1 / M2], [T, -T, F(0)]]
        return all(stays(rows, [-P / M1, F(0), F(0)], 2, R, W, h, 16) for h in (F(1, 2), F(1, 7)))
    if kind == "undersized":
        M, k, P, R, W = f
        return P / M > R or not stays([[F(0), 1 / M], [-k, F(0)]], [-P / M, F(0)], 1, R, W, F(1, 4), 40)
    if kind == "run":
        M, D, k, h, P, W, steps = f
        return abs(midpoint([[-D / M, 1 / M], [-k, F(0)]], [-P / M, F(0)], h, steps)[-1][0]) > W
    if kind == "placement":
        M, P, x, R, total = f
        need = [max(F(0), a / R - m) for m, a in zip(M, P)]
        return list(x) == need and sum(need, F(0)) == total
    raise VerificationError("no independent test for " + kind)


# ---------------------------------------------------------------- deterministic pseudo-random data

class Draw:
    """A fixed linear congruential generator, so that every Python version draws the same data."""

    def __init__(self, seed):
        self.state = seed

    def below(self, n):
        self.state = (self.state * 6364136223846793005 + 1442695040888963407) % 2 ** 64
        return (self.state >> 33) % n

    def number(self, low, high, parts=6):
        q = 1 + self.below(parts)
        return low + (high - low) * F(self.below(q * 8 + 1), q * 8)

    def network(self, n, extra):
        """A connected network: a random tree, then extra lines between distinct nodes."""
        lines = []
        for i in range(1, n):
            j = self.below(i)
            lines.append((j, i) if self.below(2) else (i, j))
        for _ in range(extra):
            i = self.below(n)
            j = (i + 1 + self.below(n - 1)) % n
            lines.append((i, j))
        return n, tuple(lines)

    def injections(self, n):
        p = [self.number(F(-3), F(3)) for _ in range(n - 1)]
        return tuple(p) + (-sum(p, F(0)),)


def leaves(value, path=()):
    """Places of all rational numbers in a certificate."""
    if isinstance(value, F):
        yield path
    elif isinstance(value, tuple):
        for i, x in enumerate(value):
            yield from leaves(x, path + (i,))


def changed(value, path, g):
    if not path:
        return g(value)
    i = path[0]
    return value[:i] + (changed(value[i], path[1:], g),) + value[i + 1:]


def perturb_suite():
    """Move one number at a time in every genuine certificate. Whatever is still accepted must still be true."""
    moves = (lambda x: x + F(1, 50), lambda x: x - F(1, 50), lambda x: -x, lambda x: x * F(9, 8), lambda x: F(0))
    kept = dropped = 0
    for name, cert in GENUINE:
        for path in leaves(cert):
            for g in moves:
                other = changed(cert, path, g)
                if other == cert:
                    continue
                if ck.faults(other):
                    dropped += 1
                else:
                    check(confirm(other), "a changed certificate was accepted but its claim fails: " + name)
                    kept += 1
    return {"certificates with one number changed": kept + dropped, "rejected": dropped,
            "still accepted, and confirmed independently": kept}


# ---------------------------------------------------------------- the theorems, tested on fresh data

def rederive_flows():
    rng, ties, lines_added, bridges, outages = Draw(1), 0, 0, 0, 0
    for _ in range(40):
        n, lines = grid = rng.network(3 + rng.below(4), 1 + rng.below(4))
        m = len(lines)
        r = tuple(rng.number(F(1, 4), F(3)) for _ in lines)
        p = rng.injections(n)
        base = thomson_of(grid, r, p)
        check(ck.faults(base) == [] and confirm(base), "a solved network gives an accepted certificate")
        # Exact slack: move the flow by the cycle that each extra line closes.
        b = [1 / w for w in r]
        for e in range(n - 1, m):
            s, t = lines[e]
            back = angles(n, lines, b, unit(n, t, s))
            loop = tuple(x + int(i == e) for i, x in enumerate(flow_of(lines, b, back)))
            size = rng.number(F(-2), F(2))
            other = tuple(x + size * y for x, y in zip(base[5], loop))
            slack = sum((w * (size * y) ** 2 for w, y in zip(r, loop)), F(0))
            check(sum((w * x * x for w, x in zip(r, other)), F(0)) == base[6] + slack, "Thomson slack")
            ties += 1
        lower = tuple(w - rng.number(F(0), w / 2) for w in r)
        check(ck.faults(rayleigh_of(grid, r, lower, p)) == [], "Rayleigh comparison")
        # A new line of susceptance beta: flow and saving in closed form.
        i = rng.below(n)
        j = (i + 1 + rng.below(n - 1)) % n
        beta = rng.number(F(1, 3), F(3))
        v0, h = base[4], angles(n, lines, b, unit(n, i, j))
        D, R = v0[i] - v0[j], h[i] - h[j]
        more = thomson_of((n, lines + ((i, j),)), r + (1 / beta,), p)
        check(more[5][-1] == beta * D / (1 + beta * R), "flow on a new line")
        check(base[6] - more[6] == beta * D * D / (1 + beta * R), "saving by a new line")
        minor = [row[1:] for row in laplacian(n, lines, b)[1:]]
        plus = [row[1:] for row in laplacian(n, lines + ((i, j),), b + [F(1)])[1:]]
        check(determinant(plus) / determinant(minor) == 1 + R, "effective resistance as a ratio of tree counts")
        lines_added += 1
        # Outage factors against a direct solution, and the bridge test against a graph search.
        f = base[5]
        for l, (s, t) in enumerate(lines):
            h = angles(n, lines, b, unit(n, s, t))
            share = b[l] * (h[s] - h[t])
            severed = t not in reachable(n, lines[:l] + lines[l + 1:], s)
            check((share == 1) == severed and 0 < share <= 1, "a line is a bridge exactly when its share is 1")
            after = angles(n, lines, without(b, {l}), p)
            if severed:
                bridges += 1
                check((after is None) == (f[l] != 0), "losing a bridge is feasible exactly when it carries nothing")
                continue
            outages += 1
            direct = flow_of(lines, without(b, {l}), after)
            factor = [b[e] * (h[a] - h[c]) / (1 - share) for e, (a, c) in enumerate(lines)]
            check(all(direct[e] == f[e] + factor[e] * f[l] for e in range(m) if e != l), "outage factors")
    return {"networks": 40, "cycle flows with exact slack": ties, "lines added": lines_added,
            "line outages matched to a direct solution": outages, "bridges matched to a graph search": bridges}


def rederive_security():
    """On random networks the certificate exists exactly when brute force finds every outage harmless."""
    rng, yes, no = Draw(2), 0, 0
    for _ in range(40):
        n, lines = grid = rng.network(4 + rng.below(2), 2 + rng.below(3))
        b = tuple(rng.number(F(1, 2), F(2)) for _ in lines)
        p = rng.injections(n)
        need = [abs(x) for x in flow_of(lines, b, angles(n, lines, b, p))]
        bridges = [l for l, (s, t) in enumerate(lines) if t not in reachable(n, lines[:l] + lines[l + 1:], s)]
        for l in range(len(lines)):
            if l not in bridges:
                g = flow_of(lines, b, angles(n, lines, without(b, {l}), p))
                need = [max(x, abs(y)) if e != l else x for e, (x, y) in enumerate(zip(need, g))]
        check(ck.faults(secure_of(grid, b, tuple(need), p, bridges)) == [], "limits equal to the worst case suffice")
        yes += 1
        for e, x in enumerate(need):
            if x > 0:
                tight = put(need, e, x * F(999, 1000))
                found = ck.faults(secure_of(grid, b, tight, p, bridges))
                check(found != [] and set(found) <= {"intactOverload", "outageOverload"}, "a lower limit must fail")
                no += 1
    return {"networks": yes, "limits lowered by 0.1 percent, all rejected": no}


def diamond_equilibria(al, be, ga, d):
    """All equilibria of the four-node example with the shortcut, over the three routes, by trying every support."""
    routes = ((0, 2), (1, 3), (0, 4, 3))
    a, c = (al, F(0), F(0), al, F(0)), (F(0), be, be, F(0), ga)
    found = set()
    for mask in range(1, 8):
        used = [i for i in range(3) if mask >> i & 1]
        # Unknowns: the flows on used routes, then the common time.
        rows, rhs = [[F(1)] * len(used) + [F(0)]], [d]
        for i in used:
            rows.append([sum((a[e] for e in routes[i] if e in routes[j]), F(0)) for j in used] + [F(-1)])
            rhs.append(-sum((c[e] for e in routes[i]), F(0)))
        x = solve_system(rows, rhs)
        if x is None:
            continue
        flow = [F(0)] * 3
        for i, y in zip(used, x):
            flow[i] = y
        load = [sum((flow[i] for i in range(3) if e in routes[i]), F(0)) for e in range(5)]
        time = [sum((a[e] * load[e] + c[e] for e in routes[i]), F(0)) for i in range(3)]
        if min(flow) >= 0 and all(flow[i] == 0 or time[i] == min(time) for i in range(3)):
            found.add((tuple(load), min(time)))
    return found


def rederive_routing():
    worse = same = 0
    top = (F(0), None)
    for be in (F(1), F(3, 2)):
        for ga in (F(0), F(1, 4), F(1, 2)):
            for step in range(1, 61):
                d = F(step, 20)
                found = diamond_equilibria(F(1), be, ga, d)
                check(len(found) == 1, "the equilibrium is unique")
                after = next(iter(found))[1]
                before = d / 2 + be
                check((after > before) == (F(2, 3) * (be - ga) < d < 2 * (be - ga)), "window of the paradox")
                check(3 * after <= 4 * before, "the 4/3 ceiling")
                worse, same = worse + (after > before), same + (after <= before)
                top = max(top, (after / before, "d = %s, be = %s, ga = %s" % (d, be, ga)))
    return {"demands where the shortcut hurts": worse, "demands where it does not": same,
            "largest ratio": "%s at %s" % top}


def rederive_sync():
    rng, cuts, trees, thresholds, stable_negative = Draw(3), 0, 0, 0, 0
    for _ in range(30):
        n, lines = grid = rng.network(3 + rng.below(3), rng.below(4))
        k = tuple(rng.number(F(1, 4), F(3)) for _ in lines)
        pts = [phase(rng.number(F(-4), F(4))) for _ in range(n)]
        x, y = tuple(a for a, _ in pts), tuple(b for _, b in pts)
        P = powers(grid, k, x, y)
        for S in subsets(n):
            check(abs(inner(P, S)) <= across(lines, k, S), "cut bound for a locked state")
            cuts += 1
        # On a tree the single-line cuts already decide all cuts.
        tree, kt, p = lines[:n - 1], k[:n - 1], rng.injections(n)
        flow = flow_of(tree, kt, angles(n, tree, kt, p))
        check(all(abs(g) <= w for g, w in zip(flow, kt)) == all(abs(inner(p, S)) <= across(tree, kt, S)
                                                              for S in subsets(n)), "cuts of a tree")
        trees += 1
        # A negative line across a stiff network: stable exactly while 1 + kappa R stays positive.
        i, j = 0, 1 + rng.below(n - 1)
        h = angles(n, lines, k, unit(n, i, j))
        R = h[i] - h[j]
        for ratio in (F(-11, 10), F(-1), F(-9, 10), F(-1, 2)):
            got = signature(laplacian(n, lines + ((i, j),), k + (ratio / R,)))
            want = (n - 1, 0, 1) if ratio > -1 else (n - 2, 0, 2) if ratio == -1 else (n - 2, 1, 1)
            check(got == want, "threshold for a negative line")
            thresholds += 1
            stable_negative += ratio > -1
        ts = [rng.number(F(-1, 5), F(1, 5)) for _ in range(n)]
        for routing in (lambda c: tree_routes(grid, tuple(range(n - 1))), lambda c: electrical_routes(grid, c)):
            cert = cohesive_of(grid, k, ts, routing)
            check(ck.faults(cert) == [] and confirm(cert), "margin from routes")
    # The unit triangle with transfer P from node 0 to node 1. Two lines in series carry equal flow, so either
    # both angles equal a, giving P = sin a + sin 2a, or they add to a half turn, giving P <= 1.
    best = F(0)
    for i in range(-400, 401):
        q, s = phase(F(i, 100))
        P = s + 2 * s * q
        check(F(81, 25) - P * P == (2 * q * q + q - F(6, 5)) ** 2 + F(4, 5) * (q - 1) ** 2, "bound for the triangle")
        best = max(best, P)
    check(F(44, 25) < best < F(9, 5) and all(abs(inner(v("9/5 -9/5 0"), S)) * 10 <= 9 * across(TRIANGLE[1], v("1 1 1"), S)
                                            for S in subsets(3)), "gap between cuts and locking")
    return {"cuts checked on random locked states": cuts, "trees": trees, "negative lines classified": thresholds,
            "of which stable": stable_negative, "largest triangle transfer on the grid": "%s, below 9/5" % best,
            "smallest cut reserve at transfer 9/5": "10 percent"}


def rederive_inertia():
    grid = (F(1, 2), F(1), F(3), F(8))
    exact = 0
    for M in grid:
        for D in grid:
            for P in (F(1, 2), F(2)):
                for R, W in ((P / M, P / D), (P / M * F(99, 100), P / D), (P / M, P / D * F(99, 100))):
                    good = ck.faults(("lumped", M, D, P, R, W)) == []
                    seen = stays([[-D / M]], [-P / M], 1, R, W, M / D, 12)
                    check(good == seen, "sizing of one area")
                    exact += 1
    swings = overshoot = 0
    rng = Draw(4)
    worst = F(0)
    for _ in range(30):
        M, k, P, D = (rng.number(F(1, 2), F(5)) for _ in range(4))
        for damping in (F(0), D):
            for x in midpoint([[-damping / M, 1 / M], [-k, F(0)]], [-P / M, F(0)], F(1, 3), 20):
                energy = k * M * x[0] ** 2 + (x[1] - P) ** 2
                check(energy == P * P if damping == 0 else energy <= P * P, "governor energy")
                swings += 1
                worst = max(worst, k * M * x[0] ** 2 / (P * P)) if damping == 0 else worst
        # The sufficient size for a lagging turbine and for two areas, with the limit placed just above it.
        T, D2, M2 = (rng.number(F(1, 2), F(5)) for _ in range(3))
        W = P / (D + k)
        while ck.faults(("turbine", M, D, k, T, P, P / M, W)):
            W *= F(21, 20)
        check(confirm(("turbine", M, D, k, T, P, P / M, W)), "turbine limits in simulation")
        R = P / M
        while P * P > M * M2 * R * R:
            R *= F(21, 20)
        W = P / (D + D2)
        while ck.faults(("twoArea", M, M2, D, D2, T, P, R, W)):
            W *= F(21, 20)
        check(confirm(("twoArea", M, M2, D, D2, T, P, R, W)), "two-area limits in simulation")
        overshoot += 2
    nadirs = 0
    for M in grid:
        for P in (F(1), F(2)):
            for r in grid:
                low = max(P * t - r * t * t / 2 for t in (P / r * F(i, 24) for i in range(49))) / M
                check(low == P * P / (2 * r * M), "nadir of a ramping reserve")
                nadirs += 1
    # Cheapest inertia placement, against every placement on a grid of quarters.
    M, P, R = PLACEMENT[1], PLACEMENT[2], PLACEMENT[4]
    quarter = [F(i, 4) for i in range(13)]
    fits = [(a + b + c, (a, b, c)) for a in quarter for b in quarter for c in quarter
            if all(p <= (m + x) * R for m, p, x in zip(M, P, (a, b, c)))]
    low = min(fits)
    check(low == (PLACEMENT[5], PLACEMENT[3]) and sum(t == low[0] for t, _ in fits) == 1, "cheapest placement")
    return {"one-area sizes decided the same way by simulation": exact, "governor states on or under the energy bound": swings,
            "largest undamped k M w^2 / P^2 seen": "%s, at most 1" % ("1" if worst == 1 else "above 0.99" if worst > F(99, 100) else "below 0.99"),
            "turbine and two-area sizes confirmed by simulation": overshoot, "ramping reserves": nadirs,
            "placements compared": len(fits)}


# ---------------------------------------------------------------- report

REPORTABLE = {
    "thomson": "badNetwork lengthMismatch badResistance ohmViolated kclViolated wrongEnergy",
    "rayleigh": "badNetwork lengthMismatch badResistance resistanceRaised kclViolated wrongEnergy",
    "wardrop": "badNetwork lengthMismatch badDelay kclViolated negativeFlow shortcutOpen usedNotTight wrongTime noParadox",
    "thermal": "badNetwork lengthMismatch badSusceptance kclViolated intactOverload noOverload",
    "secure": "badNetwork lengthMismatch badSusceptance kclViolated intactOverload badTransfer islanding outageOverload"
              " notABridge",
    "island": "badNetwork lengthMismatch cutNotSevered cutBalanced",
    "cascade": "badNetwork lengthMismatch badSusceptance kclViolated intactOverload wrongTrip cutNotSevered cutBalanced",
    "unsync": "badNetwork lengthMismatch badCoupling cutNotViolated",
    "cohesive": "badNetwork lengthMismatch badCoupling notUnit powerMismatch notCohesive badRoute badMargin marginTooLarge",
    "saddle": "badNetwork lengthMismatch badCoupling notUnit powerMismatch notCentered notNegative",
    "lumped": "badParameters rocofTooFast droopTooWeak",
    "governor": "badParameters rocofTooFast nadirTooLow",
    "ramp": "badParameters nadirTooLow",
    "turbine": "badParameters rocofTooFast droopTooWeak nadirTooLow",
    "twoArea": "badParameters rocofTooFast droopTooWeak nadirTooLow",
    "undersized": "badParameters noViolation",
    "run": "badParameters noViolation",
    "placement": "badParameters lengthMismatch negativeInertia areaUnderInertia wrongTotal notMinimal",
}


def digest(*parts):
    with open(os.path.join(HERE, *parts), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def main(argv):
    text = lean_suite()
    if argv == ["--write-lean"]:
        with open(SUITE, "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
    elif argv:
        raise VerificationError("the only option is --write-lean")

    print("genuine certificates")
    for name, cert in GENUINE:
        check(ck.faults(cert) == [], "a genuine certificate was rejected: " + name)
        check(ck.accepted(ck.from_json(ck.to_json(cert))), "a certificate did not survive JSON: " + name)
        check(confirm(cert), "the claim of a genuine certificate fails: " + name)
        print("  accepted  %-10s  %s" % (cert[0], name))
    check({c[0] for _, c in GENUINE} == set(ck.KINDS), "every kind has a genuine certificate")

    print("tampered certificates, with exactly the predicted faults")
    alone, seen = set(), set()
    for name, cert, tags in TAMPERED:
        found = ck.faults(cert)
        check(found == tags.split() and found != [], "%s %s: found %s" % (cert[0], name, found))
        check(ck.faults(ck.from_json(ck.to_json(cert))) == found, "a certificate did not survive JSON: " + name)
        seen |= {(cert[0], t) for t in found}
        if len(found) == 1:
            alone.add((cert[0], found[0]))
        print("  rejected  %-10s  %s: %s" % (cert[0], name, " ".join(found)))
    pairs = {(k, t) for k, line in REPORTABLE.items() for t in line.split()}
    check(seen == pairs, "every reportable pair of kind and fault occurs")
    check(pairs - alone == {("cohesive", "badNetwork")}, "all pairs but one occur alone")
    print("  the checker can report %d pairs of kind and fault; all occur, %d of them as the only fault"
          % (len(pairs), len(alone)))

    print("malformed input")
    for reader, items in ((ck.faults, MALFORMED), (ck.from_json, MALFORMED_JSON)):
        for name, item in items:
            try:
                reader(item)
            except ck.CertificateError:
                check(True, name)
                print("  refused   %s" % name)
            else:
                raise VerificationError("malformed input was read: " + name)

    with open(SUITE, encoding="utf-8", newline="") as f:
        check(f.read() == text, "lean/GridResilience/Suite.lean differs from the suite in this file")
    print("Lean suite file: identical to this suite")

    derived = {}
    for title, part in (("one number changed", perturb_suite), ("flows", rederive_flows),
                        ("outage security", rederive_security), ("routing", rederive_routing),
                        ("synchronization", rederive_sync), ("inertia", rederive_inertia)):
        derived[title] = part()
        print("independent test: " + title)
        for key, value in derived[title].items():
            print("  %s: %s" % (key, value))

    receipt = {
        "arithmetic": "fractions.Fraction and int only",
        "kinds": sorted(ck.KINDS),
        "genuine": [{"name": n, "kind": c[0], "faults": []} for n, c in GENUINE],
        "tampered": [{"name": n, "kind": c[0], "faults": t.split()} for n, c, t in TAMPERED],
        "malformed_refused": [n for n, _ in MALFORMED + MALFORMED_JSON],
        "fault_pairs": {"reportable": len(pairs), "seen": len(seen), "seen_alone": len(alone)},
        "derived": derived,
        "exact_checks": CHECKS[0],
        "sha256": {"grid_resilience_cert_checker.py": digest("grid_resilience_cert_checker.py"),
                   "lean/GridResilience/Suite.lean": digest("lean", "GridResilience", "Suite.lean")},
        "result": "pass",
    }
    with open(os.path.join(HERE, "receipt.json"), "w", encoding="utf-8", newline="\n") as f:
        json.dump(receipt, f, indent=1, sort_keys=True)
        f.write("\n")
    print("%d genuine accepted, %d tampered rejected, %d malformed refused, %d exact checks"
          % (len(GENUINE), len(TAMPERED), len(MALFORMED) + len(MALFORMED_JSON), CHECKS[0]))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main(sys.argv[1:])
