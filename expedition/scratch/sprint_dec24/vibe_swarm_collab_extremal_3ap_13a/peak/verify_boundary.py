"""Independent check of the two exposed lines for the three-segment extremum.

All inputs below are polygon data and contact labels from the report. Intervals
are pairs of integers, in units of 10^(-85). Every rounding is outward. The
only equalities at the supporting lines are tested by their defining labels.
"""
from itertools import combinations, product

UNITS = 10**85
checks = 0


def test(value):
    global checks
    if not value:
        raise ArithmeticError("boundary check %d" % (checks + 1))
    checks += 1


def constant(n):
    return (n * UNITS, n * UNITS)


def opposite(x):
    return (-x[1], -x[0])


def plus(x, y):
    return (x[0] + y[0], x[1] + y[1])


def minus(x, y):
    return plus(x, opposite(y))


def times(x, y):
    products = [a * b for a in x for b in y]
    return min(products) // UNITS, -((-max(products)) // UNITS)


def divide(x, y):
    if y[0] <= 0:
        raise ArithmeticError("nonpositive denominator")
    return (min(a * UNITS // b for a in x for b in y),
            max(-((-a * UNITS) // b) for a in x for b in y))


def total(*args):
    return sum(a for a, b in args), sum(b for a, b in args)


def between(x, lo, hi, scale):
    return lo * UNITS < x[0] * scale <= x[1] * scale < hi * UNITS


def overlap(p, q):
    return all(a[0] <= b[1] and b[0] <= a[1] for a, b in zip(p, q))


def negative(p):
    return tuple(map(opposite, p))


def combine(*ps):
    return tuple(total(*row) for row in zip(*ps))


def weight(x, p):
    return tuple(times(x, v) for v in p)


def inner(p, q):
    return total(*(times(i, j) for i, j in zip(p, q)))


def wedge(p, q):
    return inner(p, (q[1], opposite(q[0])))


def squared(p):
    return inner(p, p)


def cmul(p, q):
    return inner(p, (q[0], opposite(q[1]))), inner(p, (q[1], q[0]))


def ratio(p, q):
    return tuple(divide(i, squared(q)) for i in (inner(p, q), wedge(q, p)))


# Normals and right sides of the fifteen inequalities, in the reported order.
table = [
    (-10000, -846, 348027), (-5278, -10000, 249064),
    (-4617, -10000, 232360), (-3460, -10000, 206728),
    (-2488, -10000, 188074), (10000, 3581, 178037),
    (10000, 4800, 151215), (10000, 5086, 148241),
    (10000, 6228, 147720), (10000, 7163, 150656),
    (10000, 8976, 216915), (10000, 9685, 248566),
    (8815, 10000, 297190), (-10000, 1278, 376895), (-10000, 871, 358451),
]


def determinant(i, j):
    x, y, _ = table[i]
    u, v, _ = table[j]
    return x * v - u * y


corners = []
for row in range(len(table)):
    x, y, h = table[row]
    u, v, g = table[(row + 1) % len(table)]
    den = 100 * (x * v - u * y)
    test(den > 0)
    corners.append(tuple(divide(constant(j), constant(den))
                         for j in (v * h - y * g, x * g - u * h)))
area = divide(total(*(wedge(a, b) for a, b in
                      zip(corners, corners[1:] + corners[:1]))), constant(2))

# Circuit weights only depend on the normal labels. Group them by normal.
maps = {}
for i, j, k in combinations(range(len(table)), 3):
    factors = {i: determinant(j, k), j: determinant(k, i), k: determinant(i, j)}
    if all(c > 0 for c in factors.values()):
        denominator = constant(sum(table[r][2] * factors[r] for r in factors))
        maps[i, j, k] = {
            r: tuple(divide(constant(100 * factors[r] * entry), denominator)
                     for entry in table[r][:2]) for r in factors}
test(len(maps) == 96)

# Read segment coefficients by summing weights of vertices downstream
# from each segment. The three coefficients of a label are for segments
# 1, 2 and 3, in order, in conjugated path coordinates.
ip = (4, 12, 14)
iq = (4, 6, 14)
left, right = maps[ip], maps[iq]
p1, p2, p3 = negative(left[12]), left[4], left[4]
q1, q2, q3 = (constant(0), constant(0)), negative(right[14]), right[4]
p13 = combine(p1, p3)
q13 = combine(q1, q3)
du, dv = combine(q2, negative(p2)), combine(q13, negative(p13))


def interpolate(start, offset, lam):
    return combine(start, weight(lam, offset))


def balance(lam):
    u = interpolate(p2, du, lam)
    v = interpolate(p13, dv, lam)
    return minus(times(constant(4), squared(u)), squared(v))


# Degree at most two and opposite endpoint signs give a unique simple root.
test(balance(constant(0))[1] < 0 < balance(constant(1))[0])
low, high = 0, UNITS
for _ in range(225):
    m = (low + high) // 2
    interval = balance((m, m))
    test(interval[1] < 0 or interval[0] > 0)
    if interval[1] < 0:
        low = m
    else:
        high = m
lam = low, high
test(between(lam, 55784733682225708, 55784733682225709, 10**17))
U = interpolate(p2, du, lam)
V = interpolate(p13, dv, lam)
z = ratio(weight(constant(2), U), V)
test(z[0][0] > 0 and z[1][0] > 0)
test(squared(z)[0] <= UNITS <= squared(z)[1])
tangent = divide(opposite(z[1]), plus(constant(1), z[0]))
test(between(tangent, -681028609760410, -681028609760409, 10**15))
r = inner(U, du)
s = inner(U, cmul(dv, z))
test(r[0] > 0 > s[1])
a = divide(r, minus(plus(r, r), s))
test(between(a, 1147731006889, 1147731006890, 10**13))
b = minus(constant(1), plus(a, a))
test(b[0] > 0)
gamma = combine(weight(minus(constant(1), lam), combine(p1, negative(p3))),
                weight(lam, combine(q1, negative(q3))))
kappa = ratio(weight(constant(2), gamma), V)
test(squared(kappa)[1] * 10 < 4 * UNITS)
test(kappa[0][1] * 100 < -42 * UNITS)
test(between(kappa[1], -474, 474, 1000))

target = squared(U)
floor = 24732437929651657568806404126003278258
test(between(times(area, target), floor, floor + 1, 10**38))

# Build the complete cloud separately from the segment coefficients.
arm = weight(a, z)
straight = (b, constant(0))
path = [(constant(0), constant(0)), arm, combine(arm, straight),
        combine(arm, straight, arm)]
owners = [(ip, (3, 0, 1)), (iq, (3, 2, 1)), (iq, (1, 2, 0))]
cloud = {}
for labels, mapping in maps.items():
    actions = [[cmul(mapping[j], x) for x in path] for j in labels]
    for word in product(range(4), repeat=3):
        cloud[labels, word] = combine(*(row[col] for row, col in zip(actions, word)))
test(len(cloud) == 6144)
p, q, aux = [cloud[key] for key in owners]
edge = combine(q, negative(p))
test(squared(edge)[0] > 0)
test(overlap(interpolate(p, edge, lam), U))
test(inner(U, edge)[0] <= 0 <= inner(U, edge)[1])
six = [p, q, aux, negative(p), negative(q), negative(aux)]
for j, (y, w) in enumerate(zip(six, six[1:] + six[:1])):
    cross = wedge(y, w)
    test(cross[0] > 0)
    gap = minus(times(cross, cross), times(target, squared(combine(w, negative(y)))))
    if j in (0, 3):
        # Equality follows algebraically by the perpendicular foot identity.
        test(gap[0] <= 0 <= gap[1])
    else:
        test(gap[0] > 0)
strict = 0
for key, x in cloud.items():
    if key not in owners[:2]:
        test(wedge(edge, combine(x, negative(p)))[0] > 0)
        strict += 1
test(strict == 6142)

print("B independent interval proof | outward unit 10^-85 | bisections 225")
print("r > 0 > s | z first quadrant | a, lambda, kappa certified")
print("A_P times scale squared times 10^38 floored", floor)
print("circuits", len(maps), "tuples", len(cloud), "strict", strict,
      "contact labels 2 | hexagon 6 strict distances 4")
print("PASS checks", checks)
