"""Interval proof of Proposition 3.1 for the restricted Q-systems of E7 and E8."""

from collections import defaultdict
from math import prod

import flint
from flint import arb, ctx

from roots import MARKS, positive_roots


def run(n):
    roots = positive_roots(n)
    h = 1 + sum(MARKS[n])
    heights = defaultdict(list)
    for root in roots:
        pair = (root[1], root[8] if n == 8 else 0)
        if max(pair):
            heights[pair].append(sum(root))
    print(n, {k: len(v) for k, v in heights.items()}, flush=True)

    # The factors at the last vertex also enter the polynomial calculation.
    if n == 7:
        end_heights = [sum(root) for root in roots if root[7]]
        assert sorted(end_heights) == sorted([9, *range(1, 18), *range(5, 14)])
    else:
        assert sorted(sum(b) for b in roots if b[8] == 1) == sorted(
            [*range(1, 29), *range(6, 24), *range(10, 20)]
        )
        assert [b[1:] for b in roots if b[8] == 2] == [MARKS[8]]

    count = 0
    J = n - 2
    for level in range(1, 801):
        c = level // 2
        t = arb.pi() / (level + h)
        sine = [(j * t).sin() for j in range(2 * c + h)]

        # P_ab and H in Section 3.2. Positive fixed denominators are omitted.
        tab = {
            (a, b): [
                prod((sine[i + s] for i in entries), start=arb(1))
                for s in range(max(a, b) * c + 1)
            ]
            for (a, b), entries in heights.items()
        }

        def H(i, j):
            return prod((f[a * i + b * j] for (a, b), f in tab.items()), start=arb(1))

        r, q = [], []
        A = B = arb(0)
        for m in range(c + 1):
            if n == 7:
                A += H(m, 0)
                B = prod((sine[m + i] for i in end_heights), start=arb(1))
            else:
                A += sum((H(i, m - i) for i in range(m + 1)), arb(0))
                B += prod((f[b * m] for (a, b), f in tab.items() if b), start=arb(1))
            r.append(A)
            q.append(B)

        def at(values, i):
            if i < 0 or i > level:
                return arb(0)
            return values[min(i, level - i)]

        # At step j, previous and q contain the minors of orders j-1 and j.
        # Only a ball lying strictly above zero can serve as a divisor.
        previous = [arb(1)] * (c + 1)
        for j in range(1, J + 1):
            assert all(x > 0 for x in q), (n, level, j)
            if j == J:
                break
            previous, q = q, [
                (x * x - at(q, i - 1) * at(q, i + 1)) / previous[i]
                for i, x in enumerate(q)
            ]
        assert all(
            x > 0 and x * x - at(r, i - 1) * at(r, i + 1) > 0
            for i, x in enumerate(r)
        ), (n, level, "node 1")
        count += len(r)
        if level % 100 == 0:
            print("OK", n, level, count, flush=True)
    assert count == 160800


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    ctx.prec = 384
    print(flint.__version__, ctx.prec, flush=True)
    for rank in (7, 8):
        run(rank)
