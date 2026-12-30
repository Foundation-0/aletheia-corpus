#!/usr/bin/env python3
"""Integer linear circuits for the two 9 by 13 by 16 certificates."""

import gzip
import heapq
import json
import os
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
ROOT = Path(__file__).resolve().parent
OUT = ROOT / "circuits"


def split(c, d):
    scale = gcd(c, d) * (1 if c > 0 else -1)
    return scale, c // scale, d // scale


def expression(row, i, j):
    a, b = sorted((i, j))
    scale, c, d = split(row[a], row[b])
    return (a, c, b, d), scale


def reduce_rows(n, rows):
    """Greedily share the most frequent two-wire sum, ignoring common content."""
    rows = [row.copy() for row in rows]
    uses = defaultdict(set)
    for pos, row in enumerate(rows):
        for i, j in combinations(row, 2):
            uses[expression(row, i, j)[0]].add(pos)
    queue = [(-len(v), key) for key, v in uses.items() if len(v) > 1]
    heapq.heapify(queue)
    ops = []
    while queue:
        neg, key = heapq.heappop(queue)
        count = len(uses[key])
        if count < 2:
            continue
        if count != -neg:
            heapq.heappush(queue, (-count, key))
            continue
        i, _, j, d = key
        k = n + len(ops)
        ops.append(key)
        new = set()
        for pos in sorted(uses[key]):
            row = rows[pos]
            for a in (i, j):
                for b in row:
                    if a != b:
                        uses[expression(row, a, b)[0]].remove(pos)
                if a == i:
                    row.pop(a)
            q = row.pop(j) // d
            row[k] = q
            for a in row:
                if a != k:
                    item = expression(row, a, k)[0]
                    uses[item].add(pos)
                    new.add(item)
        for item in new:
            if len(uses[item]) > 1:
                heapq.heappush(queue, (-len(uses[item]), item))
    return finish(n, ops, rows)


def finish(n, ops, rows):
    outputs = []
    for row in rows:
        result = list(row.items())
        while len(result) > 1:
            a, c = result.pop()
            b, d = result.pop()
            q, x, y = split(c, d)
            result.append((n + len(ops), q))
            ops.append((a, x, b, y))
        outputs.append(result[0])
    return dict(inputs=n, ops=ops, outputs=outputs)


def transpose(circuit):
    """Reverse the linear circuit, accumulating adjoints with integer weights."""
    n = circuit["inputs"]
    ops = circuit["ops"]
    accum = [defaultdict(int) for _ in range(n + len(ops))]
    for i, (k, c) in enumerate(circuit["outputs"]):
        accum[k][i] += c
    size = len(circuit["outputs"])
    new = []
    for k in reversed(range(n, n + len(ops))):
        a, c, b, d = ops[k - n]
        terms = [(x, y) for x, y in accum[k].items() if y]
        while len(terms) > 1:
            i, s = terms.pop()
            j, t = terms.pop()
            q, x, y = split(s, t)
            terms.append((size + len(new), q))
            new.append((i, x, j, y))
        if terms:
            i, q = terms[0]
            accum[a][i] += c * q
            accum[b][i] += d * q
    return finish(size, new, [{x: y for x, y in row.items() if y} for row in accum[:n]])


def primitive(pairs):
    row = {i: Fraction(x) for i, x in pairs}
    den = lcm(*(v.denominator for v in row.values()))
    g = gcd(*(int(v * den) for v in row.values()))
    return Fraction(g, den), {i: int(v * den) // g for i, v in row.items()}


def generate(path):
    s = json.loads(gzip.decompress(path.read_bytes()))
    m, n, p = s["shape"]
    raw = []
    for term in s["terms"]:
        (a, u), (b, v), (c, w) = map(primitive, term)
        raw.append((u, v, w, a * b * c))
    D = lcm(*(x.denominator for _, _, _, x in raw))
    left = reduce_rows(m * n, [u for u, v, w, z in raw])
    right = reduce_rows(n * p, [v for u, v, w, z in raw])
    output = transpose(
        reduce_rows(m * p, [{i: x * int(D * z) for i, x in w.items()} for u, v, w, z in raw])
    )
    return dict(shape=s["shape"], rank=s["rank"], divisor=D, A=left, B=right, C=output)


def evaluate(circuit, x):
    vals = list(x)
    if len(x) != circuit["inputs"]:
        raise ValueError("input dimension")
    for i, c, j, d in circuit["ops"]:
        vals.append(c * vals[i] + d * vals[j])
    return [vals[i] * c for i, c in circuit["outputs"]]


def multiply(plan, a, b):
    """Exact signed integer inputs and outputs in row-major order."""
    u = evaluate(plan["A"], a)
    v = evaluate(plan["B"], b)
    z = evaluate(plan["C"], [x * y for x, y in zip(u, v, strict=True)])
    d = plan["divisor"]
    if any(t % d for t in z):
        raise ValueError("inexact output division")
    return [t // d for t in z]


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    for file in sorted((ROOT / "schemes").glob("9x13x16_*.json.gz")):
        obj = generate(file)
        raw = json.dumps(obj, separators=(",", ":"), sort_keys=True).encode() + b"\n"
        (OUT / file.name).write_bytes(gzip.compress(raw, mtime=0, compresslevel=9))
        print(file.name, [len(obj[x]["ops"]) for x in "ABC"], obj["divisor"])
