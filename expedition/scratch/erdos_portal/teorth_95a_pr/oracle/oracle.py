"""Count all optimum and at-most-9/8 words by integer prefix extrema.

Run with no arguments for the regressions. With an argument, read a JSON
object {"d": denominator, "pairs": [[u_num,v_num], ...]} from that file.
"""

from fractions import Fraction
from json import loads
from pathlib import Path
from sys import argv


def evaluate(d, pairs):
    if type(d) is not int or d <= 0 or type(pairs) not in (list, tuple) or not pairs:
        raise ValueError("Expected a positive denominator and a nonempty sequence")
    for u, v in pairs:
        if type(u) is not int or type(v) is not int or min(u, v) < 0 or u + v > d:
            raise ValueError("Pair outside the integer triangle")

    size = len(pairs)
    best = size * d + 1
    attained = small = visited = 0

    def walk(i, total, low, high):
        nonlocal best, attained, small, visited
        # The extreme prefix cuts differ by twice this range, regardless
        # of the final total. A strict test keeps every equality case.
        spread = high - low
        if spread > best and 8 * spread > 9 * d:
            visited += 1 << (size - i)
            return
        if i == size:
            cost = max(total - 2 * low, 2 * high - total)
            if cost < best:
                best = cost
                attained = 0
            attained += int(cost == best)
            small += int(8 * cost <= 9 * d)
            visited += 1
            return
        u, v = pairs[i]
        walk(i + 1, total - u, min(low, total - u), high)
        walk(i + 1, total + v, low, max(high, total + v))

    walk(0, 0, 0, 0)
    if visited != 1 << size:
        raise ArithmeticError("Incomplete binary tree")
    return Fraction(best, d), attained, small


def test():
    # The two examples from the AlphaEvolve problem repository, issue 12.
    examples = [
        (16, [(4, 4), (5, 11), (12, 2), (8, 8), (2, 12), (11, 5)] * 2, (Fraction(9, 8), 32, 32)),
        (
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
            (Fraction(9, 8), 52, 52),
        ),
        (1, [(0, 0)], (0, 2, 2)),
        (3, [(1, 2)], (Fraction(1, 3), 1, 2)),
        (2, [(1, 1), (1, 1)], (1, 4, 4)),
    ]
    for d, pairs, expected in examples:
        got = evaluate(d, pairs)
        if got != expected:
            raise ArithmeticError((got, expected))
        print(len(pairs), *got)


if __name__ == "__main__":
    if len(argv) == 1:
        test()
    elif len(argv) == 2:
        print(*evaluate(**loads(Path(argv[1]).read_text(encoding="utf-8"))))
    else:
        raise SystemExit("At most one input file is accepted")
