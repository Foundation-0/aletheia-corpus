#!/usr/bin/env python3
"""Exact table closure and dimension sweep of a grouped 3x4x8 product."""

import csv
import json
import os
import runpy
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import prod
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
ROOT = Path(__file__).resolve().parent
RESULTS = ROOT / "results"
construct = runpy.run_path(str(ROOT / "construct.py"))
FIELDS = ("Q", "Z", "F2", "C")


def canon(t):
    return tuple(sorted(t))


def splits(n, k):
    for c in combinations(range(1, n), k - 1):
        yield tuple(b - a for a, b in zip((0,) + c, c + (n,)))


def pareto(pairs):
    """Retain one witness per undominated vector of group dimensions."""
    seen = {}
    for v, s in pairs:
        seen.setdefault(v, s)
    out = []
    for v in sorted(seen, key=lambda v: (sum(v), v)):
        if not any(all(x <= y for x, y in zip(w, v)) for w, _ in out):
            out.append((v, seen[v]))
    return out


def basis(rows):
    pivots = {}
    for x in rows:
        for i, y in pivots.items():
            if x[i]:
                x = [a * y[i] - b * x[i] for a, b in zip(x, y)]
        if any(x):
            pivots[next(i for i, a in enumerate(x) if a)] = x
    return list(pivots.values())


def tail_rank(cols, group):
    # The matrix of pairings of column bases has the rank of X^T Y.
    V = basis(zip(*[[x for i, x in enumerate(v) if i % 8 in cols] for _, v, _ in group]))
    W = basis(zip(*[[x for i, x in enumerate(w) if i // 3 in cols] for _, _, w in group]))
    return len(basis([[sum(a * b for a, b in zip(x, y)) for x in V] for y in W]))


def profiles():
    groups = construct["groups"]()

    def side(axis):
        supports = []
        for u, group in groups.items():
            if axis == 0:
                r = {i // 4 for i, x in enumerate(u) if x}
                s = {i % 3 for _, _, w in group for i, x in enumerate(w) if x}
            else:
                r = {i % 4 for i, x in enumerate(u) if x}
                s = {i // 8 for _, v, _ in group for i, x in enumerate(v) if x}
            supports.append((r, s))

        def shape(z):
            return tuple(min(max(z[j] for j in r), max(z[j] for j in s)) for r, s in supports)

        return {n: pareto((shape(z), z) for z in splits(n, 3 + axis)) for n in range(4, 17)}

    def tail(n):
        q, r = divmod(n, 8)
        for cols in combinations(range(8), r):
            dims = tuple(q * len(g) + tail_rank(cols, g) for g in groups.values())
            yield dims, tuple(q + int(i in cols) for i in range(8))

    return side(0), side(1), {n: pareto(tail(n)) for n in range(4, 17)}


@cache
def choices(shape):
    sums, tensors = [], []
    for i, x in enumerate(shape):
        for k in range(1, x // 2 + 1):
            sums.append((shape[:i] + (k,) + shape[i + 1 :], shape[:i] + (x - k,) + shape[i + 1 :]))
    for left in product(*[[j for j in range(1, x + 1) if x % j == 0] for x in shape]):
        right = tuple(x // y for x, y in zip(shape, left))
        if prod(left) > 1 and prod(right) > 1 and left <= right:
            tensors.append((left, right))
    return sums, tensors


def table():
    with (ROOT / "audit" / "ranks.csv").open() as f:
        return {
            tuple(int(r[k]) for k in "mnp"): {k: int(r[k]) for k in FIELDS}
            for r in csv.DictReader(f)
        }


def closure(data, field, limit=16, restrict=True):
    formats = sorted(combinations_with_replacement(range(1, limit + 1), 3), key=prod)
    d = {s: data.get(s, {}).get(field, prod(s)) for s in formats}
    info = {}
    while True:
        old = d.copy()
        if restrict:
            for s in reversed(formats):
                for i, x in enumerate(s):
                    if x > 1:
                        t = canon(s[:i] + (x - 1,) + s[i + 1 :])
                        d[t] = min(d[t], d[s])
        for s in formats:
            sums, kron = choices(s)
            add = min(((d[canon(a)] + d[canon(b)], a, b) for a, b in sums), default=(None,))
            mul = min(((d[canon(a)] * d[canon(b)], a, b) for a, b in kron), default=(None,))
            info[s] = add, mul
            d[s] = min(d[s], add[0] or d[s], mul[0] or d[s])
        if old == d:
            return d, info


def scan(profs, closed):
    import subprocess
    import tempfile

    payload = []
    for shape in product(range(17), repeat=3):
        payload.append(" ".join(str(closed[k].get(canon(shape), 0)) for k in ("Q", "Z")))
    for side in profs:
        for group in side.values():
            payload.append(str(len(group)))
            payload.extend(" ".join(map(str, v)) for v, _ in group)
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        exe = str(Path(tmp) / "sweep")
        env = dict(os.environ, TMPDIR=tmp, OMP_NUM_THREADS=os.environ.get("OMP_NUM_THREADS", "4"))
        subprocess.run(
            ["g++", "-O3", "-fopenmp", "-std=c++17", str(ROOT / "sweep.cpp"), "-o", exe],
            check=True,
            env=env,
        )
        text = subprocess.check_output([exe], input="\n".join(payload) + "\n", text=True, env=env)
    out = {}
    for line in text.splitlines():
        r = tuple(map(int, line.split()))
        s = r[:3]
        for k, j in (("Q", 3), ("Z", 7)):
            val = r[j]
            parts = [side[n][i] for side, n, i in zip(profs, s, r[j + 1 : j + 4])]
            dims = list(zip(*(g for g, _ in parts)))
            checks = sum(closed[k].get(canon(x), 0) for x in dims)
            if checks != val:
                raise ValueError("cost mismatch")
            out[k, s] = val, tuple(z for _, z in parts), Counter(canon(x) for x in dims)
    if len(out) != 2 * 13**3:
        raise ValueError("incomplete sweep")
    return out


def extend(data):
    """Extra comparison against the pinned 1..32 Q grouped-product reference."""
    import gzip
    from hashlib import sha256

    raw = gzip.decompress((ROOT / "audit/grouped_reference.csv.gz").read_bytes())
    ref = json.loads((ROOT / "literature/pins.json").read_text())["grouped_reference.csv"]
    if sha256(raw).hexdigest() != ref["sha256"]:
        raise ValueError("comparison snapshot drift")
    for r in csv.DictReader(raw.decode().splitlines()):
        shape = canon(map(int, r["format"].split("x")))
        if len(shape) != 3 or min(shape) < 1 or max(shape) > 32:
            raise ValueError(shape)
        values = data.setdefault(shape, {})
        for k in ["Q", "C"]:
            values[k] = min(values.get(k, prod(shape)), int(r["before"]))


def fmt(shape):
    return "x".join(map(str, shape))


def main():
    RESULTS.mkdir(exist_ok=True)
    data = table()
    if len(data) != 680:
        raise ValueError("incomplete table")
    plain = {k: closure(data, k, restrict=False) for k in FIELDS}
    extended = {s: d.copy() for s, d in data.items()}
    extend(extended)
    closed = {k: closure(extended, k, 32 if k in ("Q", "C") else 16)[0] for k in FIELDS}
    with (RESULTS / "closure.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(
            [
                "shape",
                "field",
                "table",
                "sum",
                "L",
                "R",
                "tensor",
                "U",
                "V",
                "closed",
                "with_restriction",
            ]
        )
        for s in sorted(data):
            for k in FIELDS:
                d, meta = plain[k]
                (a, l, r), times = meta[s]
                b, x, y = times
                w.writerow(
                    [
                        fmt(s),
                        k,
                        data[s][k],
                        a,
                        fmt(l),
                        fmt(r),
                        b,
                        fmt(x),
                        fmt(y),
                        d[s],
                        closed[k][s],
                    ]
                )
                if s == (9, 13, 16):
                    print(k, fmt(s), data[s][k], "sum", a, "tensor", b, "closed", closed[k][s])
    prof = profiles()
    print("undominated layouts", prod(sum(len(t) for t in side.values()) for side in prof))
    out = scan(prof, closed)
    records = {}
    with (RESULTS / "sweep.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(
            [
                "shape",
                "field",
                "table",
                "closed",
                "cost",
                "rows",
                "inner",
                "columns",
                "local_counts",
            ]
        )
        for (k, t), (v, layout, counts) in sorted(out.items()):
            s = canon(t)
            w.writerow(
                [
                    fmt(t),
                    k,
                    data[s][k],
                    closed[k][s],
                    v,
                    *map(fmt, layout),
                    " ".join(f"{n}*{fmt(x)}" for x, n in sorted(counts.items())),
                ]
            )
            if v < closed[k][s] and v < records.get((s, k), [prod(s)])[0]:
                records[s, k] = v, layout
    plans = []
    for (s, k), (rank, layout) in sorted(records.items()):
        if k == "Q" and records.get((s, "Z"), (None,))[0] == rank:
            continue
        plans.append(dict(shape=s, field=k, rank=rank, layout=layout))
    (RESULTS / "winners.json").write_text(json.dumps(plans, indent=1) + "\n")
    print(
        "strict wins",
        Counter(k for s, k in records),
        "formats",
        len({s for s, k in records}),
        "distinct certificates",
        len(plans),
    )


if __name__ == "__main__":
    main()
