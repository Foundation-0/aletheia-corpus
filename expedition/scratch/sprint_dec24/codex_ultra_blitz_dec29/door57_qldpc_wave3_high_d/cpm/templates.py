"""Derive integer pairing constraints from the upstream CPM seeds.

Emit focused search jobs for lift.c. This uses only seed checks, target sizes,
and the frozen global CSS thresholds. It never reads the selected answers.
"""

import collections
import csv
import json
import math
import os
from pathlib import Path

JOBS = [
    ("136-34-8", (1, 1, 16)),
    ("150-30-10-b", (1, 1, 15)),
    ("378-44-14", (1, 1, 8)),
    ("110-22-8", (1, 2, 8)),
    ("448-64-14", (1, 1, 10)),
    ("84-14-8-b", (1, 1, 9)),
]


def template(src):
    """Recover a cyclic template by normalizing the phase of every row."""
    n = src["n"]
    mx, mz = [len(src["checks"][s]) for s in "XZ"]
    for p in range(math.gcd(n, mx, mz), 2, -1):
        if n % p or mx % p or mz % p:
            continue
        for interleaved in [False, True]:
            width = n // p
            rows = []
            for side in "XZ":
                norms = collections.Counter()
                for row in src["checks"][side]:
                    ids = sorted(
                        (q % width, q // width) if interleaved else divmod(q, p)
                        for q in row
                    )
                    if len({c for c, _ in ids}) != len(ids):
                        break
                    norms[tuple((c, (s - ids[0][1]) % p) for c, s in ids)] += 1
                else:
                    if set(norms.values()) == {p}:
                        rows.extend(norms)
                        continue
                break
            else:
                return p, width, mx // p, mz // p, rows
    raise ValueError("could not infer a cyclic template")


def pairs(form):
    """Group each X/Z row pair's shared columns by relative shift."""
    p, _, mx, _, rows = form
    ix = {}
    for i, row in enumerate(rows):
        for c, _ in row:
            ix[i, c] = len(ix)
    eq = []
    for i, x in enumerate(rows[:mx]):
        for j, z in enumerate(rows[mx:], mx):
            shared = collections.defaultdict(list)
            for c, u in x:
                for t, v in z:
                    if c == t:
                        shared[(u - v) % p].append(c)
            for columns in shared.values():
                if len(columns) % 2:
                    raise ValueError("unpaired incidence")
                for a, b in zip(columns[::2], columns[1::2]):
                    eq.append((ix[i, a], ix[i, b], ix[j, a], ix[j, b]))
    return ix, eq


def gauge(ix, width):
    """Set shift zero on a spanning forest of block rows and columns."""
    forest = list(range(max(i for i, _ in ix) + 1 + width))

    def find(i):
        while i != forest[i]:
            i = forest[i]
        return i

    out = []
    for (i, j), a in ix.items():
        u = find(i + width)
        v = find(j)
        if u != v:
            forest[u] = v
            out.append(a)
    return out


def solve(ix, eq, zeros):
    """Unit pivots suffice for these seeds. This works also for composite lifts."""
    n = len(ix)
    mat = []
    for a, b, c, d in eq:
        t = [0] * n
        t[a] = t[d] = 1
        t[b] = t[c] = -1
        mat.append(t)
    for i in zeros:
        t = [0] * n
        t[i] = 1
        mat.append(t)
    piv = []
    for r in range(len(mat)):
        pos = next(
            (
                (i, a)
                for i in range(r, len(mat))
                for a, u in enumerate(mat[i])
                if abs(u) == 1
            ),
            None,
        )
        if pos is None:
            break
        i, a = pos
        mat[i], mat[r] = mat[r], mat[i]
        if mat[r][a] == -1:
            mat[r] = [-x for x in mat[r]]
        for j, t in enumerate(mat):
            if j != r and t[a]:
                mat[j] = [v - t[a] * w for v, w in zip(t, mat[r])]
        piv.append(a)
    if any(any(t) for t in mat[len(piv) :]):
        raise ValueError("residual non-unit constraints")
    out = []
    for a in range(n):
        if a not in piv:
            t = [0] * n
            t[a] = 1
            for b, v in zip(piv, mat):
                t[b] = -v[a]
            if any(t[i] for i in zeros) or any(
                t[i] - t[j] - t[k] + t[h] for i, j, k, h in eq
            ):
                raise ValueError("invalid generator of shift assignments")
            out.append(t)
    return out


def main():
    upstream = Path(os.environ.get("UPSTREAM", ".work/main"))
    with Path("results/search_thresholds.csv").open() as f:
        best = {
            (int(x["n"]), int(x["w"]), int(x["d"])): int(x["css_k_all"])
            for x in csv.DictReader(f)
            if x["locality"] == "0"
        }
    for slug, factors in JOBS:
        doc = json.loads((upstream / "codes" / (slug + ".json")).read_text())
        form = template(doc)
        _, width, mx, mz, rows = form
        if mx != mz:
            raise ValueError("asymmetric seed")
        ix, eq = pairs(form)
        out = solve(ix, eq, gauge(ix, width))
        p = math.prod(factors)
        n = width * p
        w = max(map(len, rows))
        target = [
            next(
                (
                    d
                    for d in range(8, 12)
                    if best[n, w, d] < k and (d >= 9 or k * d * d > 10 * n)
                ),
                0,
            )
            for k in range(n + 1)
        ]
        if factors[1] != 1:
            slug += "_" + "x".join(map(str, factors))
        print(
            slug,
            p,
            width,
            mx,
            w,
            len(out),
            *factors,
            2 if factors[1] != 1 or slug in {"448-64-14", "84-14-8-b"} else 0,
            120,
        )
        print(*target)
        for row in rows:
            print(len(row), *[c for c, _ in row])
        for vector in out:
            print(*vector)


if __name__ == "__main__":
    main()
