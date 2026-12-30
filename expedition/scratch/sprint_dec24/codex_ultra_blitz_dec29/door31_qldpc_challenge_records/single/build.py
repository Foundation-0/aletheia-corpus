from hook_order import bb, solve
from itertools import combinations
from pathlib import Path
import json


def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def draw(w, t):
    rows = bb(w, t)
    # Each ray hosts the qubits in one X/Z intersection.
    coords = [(0, 0)]
    for (u, v), m in zip(
        [(0, 1), (-1, 0), (1, 0), (0, -1)], [t, w - 1 - t, w - 1 - t, t]
    ):
        coords.extend([(u * i, v * i) for i in range(1, m + 1)])
        if w == 7 and m == 3:
            coords[-1] = ((272 * u - 70 * v) / 100, (272 * v + 70 * u) / 100)
    anc = [(-1, 1), (1, -1), (1, 1), (-1, -1)]
    edges = [(i, q) for i, r in enumerate(rows) for q in r]
    for (i, q), (j, p) in combinations(edges, 2):
        a, b, c, d = anc[i], coords[q], anc[j], coords[p]
        if i == j or p == q:
            continue
        if (
            orient(a, b, c) * orient(a, b, d) <= 0
            and orient(c, d, a) * orient(c, d, b) <= 0
        ):
            raise ValueError((i, q, j, p))
    schedule = [list(enumerate(r)) for r in zip(*solve(w, t))]
    return dict(
        X=rows[:2], Z=rows[2:], coordinates=coords, schedule=schedule, edges=[edges]
    )


if __name__ == "__main__":
    doc = draw(5, 1)
    Path("9-5-2-b.json").write_text(json.dumps(doc, indent=1) + "\n")
    doc = draw(7, 3)
    Path("13-9-2.json").write_text(json.dumps(doc, indent=1) + "\n")
