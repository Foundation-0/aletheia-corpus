"""Certify through intrinsic module layers, transported frames and Ore products."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from math import comb, factorial, gcd, prod
import os
from pathlib import Path
import stat
import sys


class Rejected(Exception):
    pass


class PathRejected(Exception):
    pass


def checked_path(raw, directory):
    path = Path(raw)
    if not path.is_absolute():
        path = Path.cwd().joinpath(path)
    current = Path(path.anchor)
    for part in path.parts[1:]:
        current = current.joinpath(part)
        try:
            mode = os.lstat(current).st_mode
        except OSError as error:
            raise PathRejected from error
        if stat.S_ISLNK(mode):
            raise PathRejected
    if not (stat.S_ISDIR if directory else stat.S_ISREG)(os.lstat(current).st_mode):
        raise PathRejected
    return current.resolve(strict=True)


def reject_float(_):
    raise ValueError("inexact number")


def canonical(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()


class Checks:
    def __init__(self):
        self.count = 0

    def require(self, condition):
        if not condition:
            raise Rejected
        self.count += 1


class Ring:
    """Elements are fixed-length coefficient vectors in a monic quotient."""

    def __init__(self, base, relation, uniformizer, sigma_generator):
        self.base = base
        self.relation = relation
        self.elements = tuple(product(range(base), repeat=len(relation)))
        self.index = {a: i for i, a in enumerate(self.elements)}
        self.zero = 0
        self.one = self.index[(1,) + (0,) * (len(relation) - 1)]
        self.pi = self.index[uniformizer]
        self.add = tuple(tuple(self.sum(x, y) for y in self.elements) for x in self.elements)
        self.mul = tuple(tuple(self.multiply(x, y) for y in self.elements) for x in self.elements)
        images = [self.one]
        for _ in relation[1:]:
            images.append(self.mul[images[-1]][self.index[sigma_generator]])
        self.sigma = tuple(self.evaluate(a, images) for a in self.elements)

    def sum(self, a, b):
        return self.index[tuple((x + y) % self.base for x, y in zip(a, b))]

    def multiply(self, a, b):
        degree = len(self.relation)
        coefficients = [0] * (2 * degree - 1)
        for (i, x), (j, y) in product(enumerate(a), enumerate(b)):
            coefficients[i + j] += x * y
        for i in range(len(coefficients) - 1, degree - 1, -1):
            for j, coefficient in enumerate(self.relation):
                coefficients[i - degree + j] += coefficients[i] * coefficient
        return self.index[tuple(c % self.base for c in coefficients[:degree])]

    def evaluate(self, coefficients, images):
        value = self.zero
        for c, image in zip(coefficients, images):
            for _ in range(c):
                value = self.add[value][image]
        return value

    def setup(self, checks):
        elements = range(len(self.elements))
        inverse = {v: i for i, v in enumerate(self.sigma)}
        checks.require(len(inverse) == len(elements) and self.sigma[self.one] == self.one)
        for a, b in product(elements, repeat=2):
            checks.require(
                self.sigma[self.add[a][b]] == self.add[self.sigma[a]][self.sigma[b]]
                and self.sigma[self.mul[a][b]] == self.mul[self.sigma[a]][self.sigma[b]]
            )
        image = self.sigma
        order = 1
        while tuple(elements) != image:
            image = tuple(self.sigma[i] for i in image)
            order += 1
        powers = [self.one]
        while powers[-1]:
            following = self.mul[powers[-1]][self.pi]
            checks.require(following not in powers)
            powers.append(following)
        ideals = [frozenset(self.mul[c][a] for a in elements) for c in powers]
        units = {a for a in elements if self.one in self.mul[a]}
        checks.require(units == set(elements) - ideals[1])
        for i, p in enumerate(powers[:-1]):
            checks.require({self.mul[p][a] for a in units} == ideals[i] - ideals[i + 1])
        residue = len(elements) // len(ideals[1])
        return inverse, order, powers, residue


def cases():
    return (
        ("F4^0", 2, (-1, -1), (0, 0), (1, 1), 0),
        ("F4^2", 2, (-1, -1), (0, 0), (1, 1), 2),
        ("F4^3", 2, (-1, -1), (0, 0), (1, 1), 3),
        ("GR(4,2)^2", 4, (-1, -1), (2, 0), (3, 3), 2),
        ("F8^2", 2, (1, 1, 0), (0, 0, 0), (0, 0, 1), 2),
        ("(F2[t]/t^3)^2", 2, (0, 0, 0), (0, 1, 0), (0, 1, 1), 2),
        ("(Z/8)^2", 8, (0,), (2,), (0,), 2),
    )


def length_table(q, length):
    table = {1: 0}
    size = 1
    for j in range(1, length + 1):
        size *= q
        table[size] = j
    return table


def descending_parts(parts):
    return sorted((b for b in parts if b), reverse=True)


def frobenius(checks):
    records = {}
    for name, base, relation, uniformizer, generator, rank in cases():
        ring = Ring(base, relation, uniformizer, generator)
        inverse, order, powers, q = ring.setup(checks)
        k = len(powers) - 1
        lengths = length_table(q, k * rank)
        vectors = tuple(product(range(len(ring.elements)), repeat=rank))
        index = {x: i for i, x in enumerate(vectors)}
        dilation = tuple(tuple(index[tuple(ring.mul[c][x] for x in v)] for v in vectors)
                         for c in range(len(ring.elements)))
        translate = tuple(tuple(index[tuple(ring.add[x][y] for x, y in zip(v, w))]
                                for w in vectors) for v in vectors)
        twist = tuple(index[tuple(inverse[x] for x in v)] for v in vectors)
        cyclic = {frozenset(column[i] for column in dilation) for i in range(len(vectors))}
        zero = frozenset((0,))
        modules, pending = {zero}, [zero]
        while pending:
            current = pending.pop()
            for line in cyclic:
                if not line <= current:
                    extension = frozenset(translate[x][y] for x in current for y in line)
                    if extension not in modules:
                        modules.add(extension)
                        pending.append(extension)
        histogram = Counter()
        widths = [0] * (rank + 2)
        fixed = 0
        for s in modules:
            t = frozenset(twist[x] for x in s)
            intersection = s & t
            quotient_lengths = [
                lengths[len(t)] - lengths[sum(dilation[p][x] in intersection for x in t)]
                for p in powers
            ]
            layers = [a - b for a, b in zip(quotient_lengths, quotient_lengths[1:])]
            parts = [sum(layer >= i for layer in layers) for i in range(1, rank + 1)]
            parts = descending_parts(parts)
            checks.require(sum(parts) == quotient_lengths[0] and (not parts) == (s == t))
            histogram[tuple(parts)] += 1
            fixed += s == t
            for r in range(len(widths)):
                widths[r] += sum(parts[:r])
        records[name] = {
            "chain_length": k, "residue_size": q, "automorphism_order": order,
            "submodules": len(modules), "fixed": fixed,
            "parts_histogram": [[list(parts), histogram[parts]] for parts in sorted(histogram)],
            "signed_optimum_totals": widths,
        }

    ring = Ring(4, (-1, -1), (2, 0), (3, 3))
    w = ring.index[(0, 1)]
    slopes = [ring.mul[ring.pi][w], w]
    lengths = length_table(4, 2)
    ideal_length = [lengths[len(set(row))] for row in ring.mul]

    def row_image(row, slopes):
        a, b, c, d = row
        return max(ideal_length[ring.add[a][ring.mul[c][slopes[0]]]],
                   ideal_length[ring.add[b][ring.mul[d][slopes[1]]]])

    maximum = 0
    for row in product(range(len(ring.elements)), repeat=4):
        gap = row_image(tuple(ring.sigma[x] for x in row), slopes) - row_image(row, slopes)
        maximum = max(maximum, gap)
        checks.require(abs(gap) <= 2)
    negative = [next(y for y in range(len(ring.elements)) if ring.add[x][y] == 0)
                for x in slopes]
    differences = [ring.add[x][ring.sigma[y]] for x, y in zip(slopes, negative)]
    untwisted = [ring.add[x][y] for x, y in zip(slopes, negative)]
    graph_parts = descending_parts(ideal_length[x] for x in differences)
    checks.require(maximum == max(graph_parts) and untwisted == [0, 0])
    residue = {ring.mul[ring.pi][x] for x in range(len(ring.elements))}
    checks.require(differences[0] in residue and differences[0] != 0)
    return {"censuses": records, "graph": {
        "one_row_optimum": maximum, "two_row_optimum": sum(graph_parts),
        "parts": graph_parts, "hidden_layer_length": ideal_length[differences[0]],
    }, "length_three_graphs": deep_graphs(checks)}


def deep_graphs(checks):
    ring = Ring(8, (-1, -1), (2, 0), (7, 7))
    _, _, powers, q = ring.setup(checks)
    lengths = length_table(q, len(powers) - 1)
    ideal_length = [lengths[len(set(row))] for row in ring.mul]
    w = ring.index[(0, 1)]
    result = []
    for i, power in enumerate(powers[:-1]):
        slope = ring.mul[power][w]
        difference = next(y for y in range(len(ring.elements))
                          if ring.add[y][ring.sigma[slope]] == slope)
        result.append([i, ideal_length[difference]])
    return result


def matmul(a, b):
    return tuple(sum(a[2 * i + k] * b[2 * k + j] for k in range(2))
                 for i, j in product(range(2), repeat=2))


def inverse(a):
    x, y, z, t = a
    determinant = x * t - y * z
    return tuple(Fraction(c, determinant) for c in (t, -y, -z, x))


def v2(value):
    def numerator_order(number):
        return (number & -number).bit_length() - 1
    return numerator_order(abs(value.numerator)) - numerator_order(value.denominator)


def lattice_distance(matrix):
    return max(0, *(-v2(x) for a in (matrix, inverse(matrix)) for x in a if x))


def running_cutoff(marks):
    longest = run = 0
    for multiplicity in marks:
        run = run + 1 if multiplicity else 0
        longest = max(longest, run)
    return longest + 1


def distance_rows(arrows):
    prefix = [(1, 0, 0, 1)]
    for arrow in arrows:
        prefix.append(matmul(arrow, prefix[-1]))
    frame = [inverse(a) for a in prefix]
    return [(i, j, lattice_distance(matmul(prefix[j], frame[i])))
            for i, j in combinations(range(len(prefix)), 2)]


def first_bad(intervals, height):
    return min((n for n, d, weight in intervals
                if (d > height * weight if height is not None else d and not weight)), default=0)


def clock(checks):
    half = Fraction(1, 2)
    alphabet = ((1, 0, 0, 1), (8, 0, 0, Fraction(1, 8)), (1, half, 0, 1),
                (1, 0, 1, 1), (0, 1, -1, 0))
    checks.require(matmul(alphabet[2], alphabet[3]) != matmul(alphabet[3], alphabet[2]))
    patterns = [(0, *w, 0) for w in product((0, 1, 3), repeat=3)]
    stats = Counter()
    least_heights = Counter()
    failure_lengths = [Counter() for _ in range(4)]
    for arrows in product(alphabet, repeat=4):
        distances = distance_rows(arrows)
        head = {j: d for i, j, d in distances if i == 0}
        for marks in patterns:
            cutoff = running_cutoff(marks)
            data = [(j - i, d, marks[i] + marks[j]) for i, j, d in distances]
            bad = [first_bad(data, h) for h in (None, 0, 1, 2)]
            short = [row for row in data if row[0] <= cutoff]
            checks.require(bad == [first_bad(short, h) for h in (None, 0, 1, 2)] and bad[1] <= 1)
            for counter, value in zip(failure_lengths, bad):
                counter[value] += 1
            stats["cases"] += 1
            stats["intervals"] += len(data)
            if not bad[0]:
                minimal = max(((head[j] + m - 1) // m for j, m in enumerate(marks) if m),
                              default=0)
                checks.require(all(d <= minimal * w for _, d, w in data))
                checks.require(minimal == 0 or first_bad(data, minimal - 1) != 0)
                least_heights[minimal] += 1
    witnesses = []
    for run in range(25):
        marks = [0] + [1] * run + [0]
        arrows = [(2, 0, 0, 1)] + [(1, 0, 0, 1)] * run
        linear = [(j - i, d, marks[i] + marks[j]) for i, j, d in distance_rows(arrows)]
        # Rotate the periodic lift so that a run of at least two crosses zero.
        period = run + 2
        periodic_marks = [int((j + 1) % period < run) for j in range(period)]
        periodic_arrows = [((2, 0, 0, 1) if j == period - 2 else (1, 0, 0, 1))
                           for j in range(period)]
        cyclic = [(j - i, d, periodic_marks[i % period] + periodic_marks[j % period])
                  for i, j, d in distance_rows(periodic_arrows * 2)
                  if i < period and j - i <= period]
        target = running_cutoff(marks)
        row = [run, first_bad(linear, None), first_bad(linear, 1),
               first_bad(cyclic, None), first_bad(cyclic, 1)]
        checks.require(row[1:] == [target] * 4)
        witnesses.append(row)
    return {**stats, "least_heights": sorted(least_heights.items()),
            "first_failures": [sorted(c.items()) for c in failure_lengths],
            "sharpness": witnesses}


def falling(n, order):
    return prod(n - i for i in range(order))


def ore(left, right):
    out = Counter()
    for ((x, j), a), ((y, k), b) in product(left.items(), right.items()):
        for i in range(j + 1):
            out[x + y - i, j + k - i] += a * b * comb(j, i) * falling(y, i)
    return {key: val for key, val in out.items() if val}


def operator_rows(operator):
    return [[x, j, operator[x, j]] for x, j in sorted(operator)]


def kdv(checks):
    d = {(0, 1): 1}
    a, b = {(0, 1): 1, (-1, 0): -1}, {(0, 1): 1, (-1, 0): 1}
    l = ore(a, b)
    p = ore(ore(a, d), b)
    checks.require(ore(b, a) == {(0, 2): 1})
    checks.require(ore(p, l) == ore(l, p))
    cusp = ore(p, p)
    checks.require(cusp == ore(l, ore(l, l)))
    operators = {0: {(0, 0): 1}, 2: l, 3: p}
    for m in range(4, 39):
        operators[m] = ore(operators[m - 2], l)
    moduli = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 18, 25, 27, 30, 32, 45, 60, 72, 105)
    values = {}
    result = []
    for m in sorted(operators):
        op = operators[m]
        checks.require(op.get((0, m)) == 1 and all(j - x == m for x, j in op))
        if m:
            checks.require(op == ore(a, ore({(0, m - 2): 1}, b)))
        values[m] = [sum(c * falling(n, j) for (_, j), c in op.items())
                     for n in range(-7, m + 9)]
        divisor = gcd(*values[m])
        expected = m * factorial(m - 2) if m else 1
        checks.require(divisor == expected == gcd(*values[m][6:7 + m]))
        for n, image in zip(range(-7, m + 9), values[m]):
            checks.require(image == ((n + 1) * (n - m) * falling(n - 1, m - 2) if m else 1))
        if m:
            steps = []
            for modulus in moduli:
                killed = [c for c in range(modulus)
                          if all(c * v % modulus == 0 for v in values[m])]
                step = killed[1] if len(killed) > 1 else modulus
                checks.require(killed == list(range(0, modulus, step)))
                steps.append(step)
            result.append([m, divisor, steps])
    low = [m for m in sorted(values) if m <= 6]
    tuple_counts = []
    for modulus in (2, 3, 4, 6):
        columns = [[tuple(c * v % modulus for v in values[m]) for c in range(modulus)]
                   for m in low]
        killed = 0
        for coefficients in product(range(modulus), repeat=len(low)):
            zero = all(not any(column[c]) for c, column in zip(coefficients, columns))
            predicted = all(c * (m * factorial(m - 2) if m else 1) % modulus == 0
                            for c, m in zip(coefficients, low))
            checks.require(zero == predicted)
            killed += zero
        tuple_counts.append([modulus, prod(len(c) for c in columns), killed])
    survivors = []
    first_losses = []
    for prime in (2, 3, 5, 7, 11):
        live = [m for m in sorted(values) if any(v % prime for v in values[m])]
        checks.require(live == [0, *range(2, prime), prime + 1])
        survivors.append([prime, live])
        modulus = 1
        for k in range(1, 4):
            modulus *= prime
            first = next(m for m in sorted(values) if m and all(v % modulus == 0 for v in values[m]))
            checks.require(first == next(m for m in range(2, 39) if factorial(m) % modulus == 0))
            first_losses.append([modulus, first])
    return {"operators": {"L": operator_rows(l), "P": operator_rows(p), "P2": operator_rows(cusp)},
            "moduli": moduli, "kernels": result, "small_tuple_spectra": tuple_counts,
            "survivors": survivors, "first_monic_losses": first_losses}


def obstructions(checks):
    roots = [x for x in range(3) if (x * x + 5) % 3 == 0]
    checks.require(len(roots) == 2 and all(2 * x % 3 for x in roots))
    integral = [(a, b) for a, b in product(range(-1, 2), repeat=2) if a * a + 5 * b * b == 3]
    residues = [(a, b, c) for a, b, c in product(range(25), repeat=3)
                if (a * a + 5 * b * b - 3 * c * c) % 25 == 0]
    primitive = [x for x in residues if any(a % 5 for a in x)]
    checks.require(not integral and not primitive)
    frame_orders = (-1, 0)
    paths = []
    for s, t, origin in product(range(2), repeat=3):
        middle = 1 if s else origin
        end = 1 if t else middle
        direct = frame_orders[end] - frame_orders[origin]
        checks.require(direct == (frame_orders[end] - frame_orders[middle])
                       + (frame_orders[middle] - frame_orders[origin]))
        paths.append([s, t, origin, end, direct])
    units = []
    for prime in (2, 3, 5, 7):
        for d in range(1, 6):
            c = prod(prime for _ in range(d)) - 1
            prime_factor = next((q for q in range(2, c + 1) if c % q == 0), 0)
            zero = int(1 % c == 0)
            checks.require(gcd(prime, c) == 1 and bool(zero) == (prime_factor == 0))
            units.append([prime, d, c, zero, prime_factor])
    repeated = []
    for weight, steps in product(range(1, 5), range(1, 9)):
        orders = Counter()
        for j in range(steps):
            orders[j] += weight
            orders[j + 1] -= weight
        support = sorted((j, d) for j, d in orders.items() if d)
        checks.require(support == [(0, weight), (steps, -weight)])
        repeated.append([weight, steps, support])
    return {"split_norm": [roots, len(integral), len(residues), len(primitive)],
            "doubled_origin": paths, "unit_fibre": units, "repeated_phases": repeated}


def main():
    methods = {"frobenius": frobenius, "clock": clock, "kdv": kdv, "obstructions": obstructions}
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", default=str(Path(__file__).parent))
    parser.add_argument("--section", choices=sorted(methods))
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--emit", action="store_true")
    modes.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not sys.dont_write_bytecode:
        return 2
    try:
        checked_path(__file__, False)
        root = checked_path(args.root, True)
        if not args.emit:
            certificate = checked_path(root.joinpath("CERTIFICATES.json"), False).read_bytes()
            try:
                expected = json.loads(certificate, parse_float=reject_float, parse_constant=reject_float)
                if canonical(expected) != certificate or set(expected) != set(methods):
                    raise ValueError
            except (TypeError, ValueError):
                print("certificate rejected")
                return 3
    except PathRejected:
        print("path rejected")
        return 4
    checks = Checks()
    keys = (args.section,) if args.section else sorted(methods)
    try:
        result = {name: methods[name](checks) for name in keys}
    except Rejected:
        print("derivation rejected")
        return 3
    if not args.emit and canonical(result) != canonical({key: expected[key] for key in keys}):
        print("certificate rejected")
        return 3
    sys.stdout.buffer.write(canonical({"certificate": result, "checks": checks.count}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
