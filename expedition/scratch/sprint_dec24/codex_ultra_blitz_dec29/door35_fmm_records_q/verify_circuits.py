#!/usr/bin/env python3
"""Symbolic circuit replay against separately certified sparse factors."""

import gzip
import json
import os
from fractions import Fraction
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
ROOT = Path(__file__).resolve().parent


def require(condition):
    if not condition:
        raise ValueError("circuit verification failed")


def read(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def replay(net, n, bounds):
    require(net["inputs"] == n)
    sizes = list(bounds)
    vectors = [{i: 1} for i in range(n)]
    scaled = 0

    def get(i, c):
        nonlocal scaled
        require(type(i) is int and 0 <= i < len(vectors) and type(c) is int and c != 0)
        require(abs(c) & (abs(c) - 1) == 0)
        scaled += int(abs(c) != 1)
        return {x: y * c for x, y in vectors[i].items()}, abs(c) * sizes[i]

    for i, c, j, d in net["ops"]:
        u, h = get(i, c)
        v, k = get(j, d)
        for q, r in v.items():
            u[q] = u.get(q, 0) + r
        vectors.append({q: r for q, r in u.items() if r})
        sizes.append(h + k)
    outputs, limits = zip(*(get(i, c) for i, c in net["outputs"]))
    return outputs, limits, max(*limits, *sizes), scaled


def check(file):
    net = read(file)
    scheme = read(ROOT / "schemes" / file.name)
    m, n, p = net["shape"]
    r, D = net["rank"], net["divisor"]
    require(scheme["shape"] == [m, n, p] and scheme["rank"] == r and D in (1, 4))
    u, asizes, ua, sa = replay(net["A"], m * n, [128] * (m * n))
    v, bsizes, ub, sb = replay(net["B"], n * p, [128] * (n * p))
    require(len(u) == len(v) == r)
    products = [x * y for x, y in zip(asizes, bsizes)]
    c, _, uc, sc = replay(net["C"], r, products)
    require(len(c) == m * p)
    w = [{} for _ in range(r)]
    for i, row in enumerate(c):
        for j, x in row.items():
            w[j][i] = x
    for term, realized in zip(scheme["terms"], zip(u, v, w), strict=True):
        scale = 1
        for vec, actual in zip(term, realized, strict=True):
            i, x = vec[0]
            ratio = Fraction(actual[i]) / Fraction(x)
            require(ratio and len(vec) == len(actual))
            require(all(actual[t] == ratio * Fraction(y) for t, y in vec))
            scale *= ratio
        require(scale == D)
    sizes = [len(net[k]["ops"]) for k in "ABC"]
    bound = max(ua, ub, max(products), uc)
    print(
        f"PASS {file.name} adds={'+'.join(map(str, sizes))}={sum(sizes)} "
        f"power_of_two_scales={sa}+{sb}+{sc} divisor={D} "
        f"abs_bound_at_128={bound} signed_bits={bound.bit_length() + 1}"
    )


if __name__ == "__main__":
    files = sorted((ROOT / "circuits").glob("*.json.gz"))
    require(len(files) == 2)
    for file in files:
        check(file)
