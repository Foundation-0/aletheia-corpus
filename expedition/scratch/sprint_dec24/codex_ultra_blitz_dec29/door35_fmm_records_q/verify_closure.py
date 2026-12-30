#!/usr/bin/env python3
"""Independent ordered DP without symmetry reduction. Replays the sum/product columns."""

import csv
import gzip
import os
from itertools import permutations, product
from math import prod
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
BASE = Path(__file__).resolve().parent


def calculate(costs):
    """Full ordered cube, including dimension-one operands."""
    d = costs.copy()
    for shape in sorted(product(range(1, 17), repeat=3), key=prod):
        add = mul = 10**8
        for i in range(3):
            for part in range(1, shape[i]):
                left = shape[:i] + (part,) + shape[i + 1 :]
                right = shape[:i] + (shape[i] - part,) + shape[i + 1 :]
                add = min(add, d[left] + d[right])
        for left in product(*[[w for w in range(1, m + 1) if m % w == 0] for m in shape]):
            if left == shape or prod(left) == 1:
                continue
            right = tuple(x // y for x, y in zip(shape, left))
            mul = min(mul, d[left] * d[right])
        d[shape] = min(d.get(shape, prod(shape)), add, mul)
        if min(shape) > 1:
            yield shape, add, mul, d[shape]


def main():
    with gzip.open(BASE / "audit/permutations.csv.gz", "rt") as f:
        table = list(csv.DictReader(f))
    with (BASE / "results/closure.csv").open() as f:
        reference = {(r["shape"], r["field"]): r for r in csv.DictReader(f)}
    with (BASE / "results/bounds.csv").open() as f:
        results = list(csv.DictReader(f))
    for k in ("Z", "Q", "C", "F2"):
        original = {(int(r["m"]), int(r["n"]), int(r["p"])): int(r[k]) for r in table}
        augmented = original.copy()
        improvements = {}
        for row in results:
            if not row[k + "_new"]:
                continue
            for shape in permutations(map(int, row["shape"].split("x"))):
                augmented[shape] = improvements[shape] = int(row[k + "_new"])
        count = 0
        for shape, add, mul, val in calculate(original):
            r = reference["x".join(map(str, sorted(shape))), k]
            if [add, mul, val] != [int(r[z]) for z in ("sum", "tensor", "closed")]:
                raise ValueError((shape, k, "published closure mismatch"))
            if shape in improvements and improvements[shape] >= val:
                raise ValueError((shape, k, "not a strict gain"))
            count += 1
        if count != 15**3:
            raise ValueError("incomplete ordered table")
        for shape, add, mul, val in calculate(augmented):
            if shape in improvements and min(add, mul) <= improvements[shape]:
                raise ValueError((shape, k, "decomposable among new entries"))
        print(
            k,
            "PASS ordered sums and products before and after new bounds",
            count,
            "nontrivial shapes",
        )


if __name__ == "__main__":
    main()
