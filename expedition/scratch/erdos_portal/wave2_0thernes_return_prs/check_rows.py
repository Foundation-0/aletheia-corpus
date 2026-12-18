"""Independent integer replay of the five fixed Sloane representatives."""

import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from pathlib import Path

checks = Counter()
bits = tuple(1 << j for j in range(16))
S = sum(bits[j] for j in (0, 1, 2, 4, 8, 15))


def check(name, ok):
    if not ok:
        raise ValueError(name)
    checks[name] += 1


def sidelobes(mask):
    ac = [n - 2 * (((mask >> (16 - n)) ^ mask) & ((1 << n) - 1)).bit_count()
          for n in range(1, 16)]
    return sum(v * v for v in ac), max(map(abs, ac))


def fourth_moment(row):
    # Parseval applied to the coefficients of P squared.
    coefficients = [0] * (2 * len(row) - 1)
    for i, x in enumerate(row):
        for j, y in enumerate(row):
            coefficients[i + j] += 1 if x == y else -1
    return sum(c * c for c in coefficients)


def minimax(rows, support):
    # Each minority mask encodes a signed restriction with those entries negative.
    mask = sum(support)
    sides = {min(r & mask, ~r & mask, key=int.bit_count) for r in rows[1:]}
    if 0 in sides:
        return Q(1)  # The constant restriction gives equality for every simplex point.
    single = [b for b in support if b in sides]
    rest = [b for b in support if b not in sides]
    mass = 6 + len(single)
    peak = max(abs(mass - 2 * (s.bit_count() + (s & sum(single)).bit_count()))
               for s in sides)
    check("primal", peak == mass - 4)
    # Each singleton twice plus a cycle on the remaining columns covers each twice.
    for tail in permutations(rest[1:]):
        cycle = (rest[0], *tail)
        pairs = [v | cycle[i - 1] for i, v in enumerate(cycle)]
        if all(pair in sides for pair in pairs):
            dual = single * 2 + pairs
            check("dual", len(dual) == mass and all(
                sum(-1 if s & b else 1 for s in dual) == peak for b in support))
            return Q(peak, mass)
    raise ValueError("missing dual")


def main():
    matrices = json.loads(Path(__file__).with_name("h16_sloane_refs.json").read_text())
    check("catalogue", len(matrices) == 5)
    levels = (Q(1, 3), Q(3, 7), Q(1, 2), Q(5, 9), Q(1))
    expected = [(448, 0, 6720, 0, 840), (192, 768, 5952, 256, 840),
                (64, 1152, 5568, 384, 840), (0, 1344, 5376, 448, 840),
                (0, 1344, 5376, 448, 840)]
    winners = [(14, 15), (11, 13), (10, 11), (10, 13, 15), (5,)]
    fingerprints = set()
    walsh = set()
    for k, matrix in enumerate(matrices):
        check("normalization", len(matrix) == 16 and matrix[0] == "+" * 16 and
              all(len(r) == 16 and set(r) <= set("+-") for r in matrix))
        masks = [sum(b for b, s in zip(bits, r) if s == "-") for r in matrix]
        if k == 0:
            check("Sylvester", all(r == sum(bits[j] for j in range(16)
                  if (i & j).bit_count() % 2) for i, r in enumerate(masks)))
        products = Counter()
        for a, b in combinations(masks, 2):
            check("orthogonality", (a ^ b).bit_count() == 8)
            products[min(a ^ b, 65535 ^ a ^ b)] += 1
        signature = sorted(Counter(products.values()).items())
        fingerprints.add(tuple(signature))  # Pair products modulo sign permute.
        stats = [sidelobes(r) for r in masks]
        for row, (e, _) in zip(matrix, stats):
            check("convolution", fourth_moment(row) == 256 + 2 * e)
        energy, psl = min(stats)
        check("best rows", tuple(i for i, (e, _) in enumerate(stats) if e == energy)
              == winners[k] and energy == (248, 200, 120, 120, 88)[k])
        hist = Counter()
        for support in combinations(bits, 6):
            value = minimax(masks, support)
            hist[value] += 1
            if k == 0 and value == levels[0]:
                walsh.add(sum(support))
            if sum(support) == S:
                canonical = value
                check("fixed support", canonical == levels[(0, 1, 1, 1, 2)[k]])
        counts = tuple(hist[t] for t in levels)
        check("all supports", counts == expected[k] and sum(counts) == 8008)
        print(k, signature, winners[k], energy, psl, Q(128, energy),
              1 + Q(energy, 128), -canonical, counts)
    check("inequivalence", len(fingerprints) == 5)
    check("lift", Q(128, 120) / Q(128, 248) == Q(31, 15))

    # Up to global sign, a periodic perfect word has six negatives by the sum law.
    cyclic = Counter()
    for cols in combinations(range(16), 6):
        failure = next((k for k in range(1, 9) if
                        sum((x + k) % 16 in cols for x in cols) != 2), 0)
        cyclic[failure] += 1
        binary = all(sum((x ^ k) in cols for x in cols) == 2 for k in range(1, 16))
        check("binary differences", binary == (sum(bits[x] for x in cols) in walsh))
    check("cyclic differences", cyclic == dict(enumerate((4648, 2000, 768, 336,
                                                         160, 64, 32), 1)))
    census = Counter(sidelobes(x) for x in range(65536))
    for j, target in enumerate(((24, 32), (2, 80))):
        low = min(pair[j] for pair in census)
        count = sum(n for pair, n in census.items() if pair[j] == low)
        check("unrestricted", (low, count) == target)
        print(("min E", "min PSL")[j], low, "multiplicity", count)
    a = b = "+"
    for _ in range(4):
        a, b = a + b, a + b.translate(str.maketrans("+-", "-+"))
    check("Rudin-Shapiro", fourth_moment(a) == 336)
    check("Barker", fourth_moment("+++++--++-+-+") == 181)
    print("cyclic", cyclic[0], "binary", len(walsh), "words", sum(census.values()))
    print("checks", sum(checks.values()), dict(checks))


if __name__ == "__main__":
    main()
