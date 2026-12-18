"""Project exact local equality conditions for seven ring-loading examples."""

from fractions import Fraction
from itertools import product
from math import gcd

# Integer numerators in u, v order.
EXAMPLES = {
    "Daeubel": (16, [(4, 4), (5, 11), (12, 2), (8, 8), (2, 12), (11, 5)] * 2),
    "Mak": (
        16,
        [
            (6, 2),
            (3, 13),
            (12, 2),
            (8, 8),
            (2, 12),
            (11, 5),
            (4, 4),
            (5, 11),
            (12, 2),
            (8, 8),
            (2, 12),
            (13, 3),
            (2, 6),
            (12, 4),
        ],
    ),
    "Nguyen13": (
        16,
        [
            (12, 2),
            (8, 8),
            (2, 12),
            (11, 5),
            (4, 4),
            (5, 11),
            (12, 2),
            (8, 8),
            (2, 12),
            (11, 5),
            (4, 4),
            (7, 9),
            (4, 12),
        ],
    ),
    "Nguyen15a": (
        16,
        [
            (12, 2),
            (5, 11),
            (4, 4),
            (11, 5),
            (2, 12),
            (8, 8),
            (12, 2),
            (5, 11),
            (4, 4),
            (4, 12),
            (12, 0),
            (1, 15),
            (12, 2),
            (8, 8),
            (0, 14),
        ],
    ),
    "Nguyen15b": (
        16,
        [
            (14, 0),
            (8, 8),
            (2, 12),
            (11, 5),
            (4, 4),
            (11, 5),
            (2, 12),
            (8, 8),
            (12, 2),
            (5, 11),
            (4, 4),
            (11, 5),
            (7, 9),
            (9, 7),
            (2, 12),
        ],
    ),
    "Nguyen16": (
        48,
        [
            (48, 0),
            (6, 40),
            (26, 22),
            (34, 8),
            (29, 15),
            (32, 16),
            (12, 12),
            (33, 15),
            (6, 36),
            (24, 24),
            (36, 6),
            (15, 33),
            (12, 12),
            (15, 33),
            (25, 19),
            (21, 27),
        ],
    ),
    "Yadav": (
        420,
        [
            (396, 4),
            (190, 230),
            (200, 180),
            (140, 280),
            (110, 100),
            (125, 295),
            (320, 50),
            (210, 210),
            (50, 320),
            (295, 125),
            (100, 110),
            (280, 140),
            (180, 200),
            (230, 190),
            (46, 354),
        ],
    ),
}

WEIGHTS = {
    "Daeubel": [
        [
            1,
            7,
            2,
            2,
            1,
            1,
            7,
            1,
            1,
            2,
            1,
            1,
            1,
            1,
            1,
            2,
            2,
            1,
            1,
            1,
            1,
            1,
            2,
            1,
            1,
            7,
            1,
            1,
            2,
            2,
            7,
            1,
            11,
            8,
            17,
            11,
            8,
            17,
        ]
    ],
    "Mak": [
        [
            2,
            2,
            13,
            10,
            4,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            8,
            19,
            2,
            2,
            2,
            2,
            6,
            2,
            17,
            2,
            6,
            6,
            17,
            2,
            2,
            6,
            19,
            10,
            2,
            2,
            6,
            15,
            2,
            2,
            15,
            2,
            2,
            2,
            6,
            6,
            13,
            2,
            2,
            30,
            20,
            49,
            69,
            32,
            40,
            48,
        ]
    ],
    "Nguyen13": [
        [
            2,
            2,
            7,
            2,
            1,
            2,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            2,
            1,
            2,
            7,
            2,
            2,
            1,
            1,
            1,
            7,
            1,
            1,
            1,
            6,
            1,
            1,
            1,
            8,
            17,
            11,
            8,
            17,
            3,
            8,
        ]
    ],
    "Nguyen15a": [
        [
            1,
            11,
            8,
            3,
            5,
            1,
            1,
            1,
            4,
            4,
            1,
            1,
            1,
            1,
            4,
            3,
            2,
            1,
            4,
            5,
            2,
            1,
            1,
            11,
            1,
            1,
            1,
            1,
            1,
            1,
            0,
            12,
            4,
            1,
            1,
            11,
            2,
            1,
            2,
            1,
            1,
            1,
            25,
            30,
            7,
            36,
            24,
            2,
            2,
            11,
            0,
        ]
    ],
    "Nguyen15b": [
        [
            2,
            4,
            2,
            0,
            14,
            10,
            2,
            2,
            4,
            10,
            4,
            2,
            4,
            5,
            4,
            2,
            25,
            16,
            4,
            2,
            2,
            2,
            4,
            20,
            4,
            2,
            20,
            20,
            16,
            23,
            2,
            2,
            3,
            2,
            0,
            24,
            38,
            61,
            46,
            91,
            2,
            6,
            2,
        ]
    ],
    "Nguyen16": [
        [
            0,
            0,
            8,
            2,
            2,
            4,
            2,
            2,
            2,
            2,
            4,
            4,
            8,
            7,
            4,
            2,
            19,
            4,
            2,
            2,
            24,
            2,
            2,
            4,
            2,
            24,
            10,
            2,
            2,
            0,
            0,
            2,
            0,
            2,
            8,
            0,
            0,
            19,
            8,
            7,
            10,
            0,
            0,
            28,
            16,
            49,
            34,
            31,
            52,
            24,
        ]
    ],
    "Yadav": [
        [
            1,
            2,
            1,
            4,
            1,
            1,
            4,
            1,
            0,
            9,
            10,
            0,
            2,
            0,
            1,
            9,
            1,
            2,
            0,
            0,
            0,
            0,
            0,
            7,
            1,
            1,
            0,
            1,
            2,
            1,
            1,
            3,
            1,
            9,
            1,
            2,
            1,
            17,
            15,
            16,
            7,
            6,
            16,
            17,
            4,
        ],
        [
            1,
            1,
            4,
            8,
            3,
            1,
            0,
            3,
            0,
            9,
            10,
            0,
            1,
            0,
            1,
            9,
            1,
            2,
            0,
            0,
            0,
            0,
            4,
            4,
            1,
            1,
            0,
            1,
            2,
            1,
            1,
            1,
            1,
            6,
            1,
            1,
            1,
            18,
            8,
            14,
            6,
            6,
            24,
            18,
            4,
        ],
    ],
}

# Tight words, uniquely tight words, support rank.
EXPECTED = {
    "Daeubel": (32, 32, 24),
    "Mak": (52, 46, 28),
    "Nguyen13": (38, 33, 25),
    "Nguyen15a": (48, 42, 28),
    "Nguyen15b": (48, 34, 26),
    "Nguyen16": (50, 41, 26),
    "Yadav": (41, 37, 24),
}


def require(test, message):
    if not test:
        raise ValueError(message)


def row(bits, cut, sign):
    out = []
    for i, bit in enumerate(bits):
        coefficient = sign if i < cut else -sign
        out.extend((0, coefficient) if bit else (-coefficient, 0))
    return tuple(out)


def rows(pairs, d, t):
    """Unique active words in binary order, then tight triangle faces."""
    n = len(pairs)
    require(type(d) is int and d > 0 and n >= 1, "invalid denominator or length")
    faces = []
    for i, (u, v) in enumerate(pairs):
        require(type(u) is int and type(v) is int and min(u, v) >= 0 and u + v <= d, "invalid pair")
        if u + v == d:
            faces.append(tuple(-int(j // 2 == i) for j in range(2 * n)))
        for k, x in enumerate((u, v)):
            if x == 0:
                faces.append(tuple(int(j == 2 * i + k) for j in range(2 * n)))
    singles = []
    ties = []
    inactive_gap = above_gap = n * d
    for bits in product((0, 1), repeat=n):
        z = [v if b else -u for b, (u, v) in zip(bits, pairs, strict=True)]
        # k=n is the negative of k=0 and contributes the same absolute cut.
        cuts = [sum(z[:k]) - sum(z[k:]) for k in range(n)]
        score = max(map(abs, cuts))
        require(score >= t, "word beats the claimed minimum")
        if score > t:
            above_gap = min(above_gap, score - t)
            continue
        active = []
        for k, x in enumerate(cuts):
            if abs(x) == t:
                active.append(row(bits, k, 1 if x > 0 else -1))
            else:
                inactive_gap = min(inactive_gap, t - abs(x))
        if len(active) == 1:
            singles.extend(active)
        else:
            ties.append(active)
    return singles, faces, ties, inactive_gap, above_gap


def kernel(rows):
    """Rational reduced row echelon form in original column order."""
    matrix = [list(map(Fraction, r)) for r in rows]
    size = len(matrix[0])
    pivots = []
    for j in range(size):
        i = len(pivots)
        k = next((k for k in range(i, len(matrix)) if matrix[k][j]), None)
        if k is None:
            continue
        pivots.append(j)
        matrix[i], matrix[k] = matrix[k], matrix[i]
        matrix[i] = [x / matrix[i][j] for x in matrix[i]]
        for k, r in enumerate(matrix):
            if k != i and r[j]:
                matrix[k] = [x - r[j] * y for x, y in zip(r, matrix[i], strict=True)]
    free = [j for j in range(size) if j not in pivots]
    basis = []
    for j in free:
        v = [int(k == j) for k in range(size)]
        for i, k in enumerate(pivots):
            v[k] = -matrix[i][j]
        basis.append(v)
    return free, basis


def projected(r, basis):
    # Remove positive scale, retaining the orientation of the inequality.
    values = [sum(x * y for x, y in zip(r, v, strict=True)) for v in basis]
    scaled = [int(2 * x) for x in values]
    require(all(2 * x == y for x, y in zip(values, scaled, strict=True)), "unexpected denominator")
    divisor = gcd(*scaled) or 1
    return tuple(x // divisor for x in scaled)


def verify(name):
    d, pairs = EXAMPLES[name]
    value = Fraction(47, 42) if name == "Yadav" else Fraction(9, 8)
    require((value * d).denominator == 1, "nonintegral target")
    singles, faces, ties, gap, above = rows(pairs, d, int(value * d))
    total, unique, rank = EXPECTED[name]
    require((len(singles) + len(ties), len(singles)) == (total, unique), "wrong tight counts")
    require(gap == (8 if name == "Yadav" else 2), "wrong inactive gap")
    print(
        name,
        "value",
        value,
        "tight",
        total,
        "unique",
        unique,
        "inactive gap",
        Fraction(gap, d),
        "above gap",
        Fraction(above, d),
    )
    branches = [[r] for r in ties[0]] if name == "Yadav" else [[]]
    for extra, weights in zip(branches, WEIGHTS[name], strict=True):
        constraints = singles + faces + extra
        require(len(constraints) == len(weights), "weight count")
        require(all(type(w) is int and w >= 0 for w in weights), "invalid weight")
        require(sum(weights[:unique]) > 0, "no signed cut has positive weight")
        for column in zip(*constraints, strict=True):
            require(sum(w * x for w, x in zip(weights, column, strict=True)) == 0, "dual residual")
        support = [r for r, w in zip(constraints, weights, strict=True) if w]
        free, basis = kernel(support)
        require(2 * len(pairs) - len(free) == rank, "wrong support rank")
        print("  rank", rank, "free", [j + 1 for j in free])
        clauses = set()
        for options in [[r] for r in constraints] + ties:
            forms = {projected(r, basis) for r in options}
            if all(any(f) for f in forms):
                clauses.add(tuple(sorted(forms)))
        for clause in sorted(clauses):
            print("  ", clause)


if __name__ == "__main__":
    for example in EXPECTED:
        verify(example)
