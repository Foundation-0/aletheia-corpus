#!/usr/bin/env python3
"""Check the auxiliary polynomial decomposition and tabulate certificate costs."""

import csv
import gzip
import json
import os
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from math import gcd, lcm
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
ROOT = Path(__file__).resolve().parent
RES = ROOT / "results"
SCHEMES = ROOT / "schemes"


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def convolution():
    obj = json.loads((RES / "crt40.json").read_bytes())
    check(
        obj["relation"] == ["x^2=1", "y^2=1"]
        and obj["monomials"] == ["1", "x", "y", "xy"]
        and obj["edges"] == ["ij", "jk", "ki"]
        and obj["constant_coefficient_multiplier"] == "1/2"
        and obj["shape"] == [3, 3, 6]
        and len(obj["packets"]) == 10,
        "CRT header",
    )
    result = Counter()
    for u, v, w in obj["packets"]:
        for terms, n in zip([u, v, w], [9, 18, 18]):
            check(len({i for i, _, _ in terms}) == len(terms), "repeated monomial position")
            check(
                all(0 <= i < n and e in range(4) and x in (-1, 1) for i, e, x in terms),
                "polynomial",
            )
        for a, i, x in u:
            for b, j, y in v:
                for c, k, z in w:
                    # Multiplication adds the two binary exponent vectors modulo two.
                    if i ^ j ^ k == 0:
                        result[a, b, c] += x * y * z
    for a in range(9):
        for b in range(18):
            for c in range(18):
                expected = int(a // 3 == c % 3 and a % 3 == b // 6 and b % 6 == c // 3)
                check(result[a, b, c] == 2 * expected, f"CRT coefficient {a, b, c}")
    print("PASS ten quotient-ring products, 2916 coefficients by direct convolution")


def summary(file):
    obj = json.loads(gzip.decompress(file.read_bytes()))
    m, n, p = obj["shape"]
    r = obj["rank"]
    coeffs = Counter()
    nnz = [0] * 3
    traces = Counter()
    D = 1
    example = ""
    for pos, term in enumerate(obj["terms"]):
        rows = []
        scale = Fraction(1)
        for axis, vec in enumerate(term):
            row = {i: Fraction(x) for i, x in vec}
            coeffs.update(row.values())
            nnz[axis] += len(row)
            d = lcm(*(x.denominator for x in row.values()))
            g = gcd(*(int(x * d) for x in row.values()))
            scale *= Fraction(g, d)
            rows.append(row)
        D = lcm(D, scale.denominator)
        u, v, w = rows
        by_inner = defaultdict(list)
        for b, y in v.items():
            by_inner[b // p].append((b % p, y))
        t = sum(
            x * y * w[i // n * p + j]
            for i, x in u.items()
            for j, y in by_inner[i % n]
            if i // n * p + j in w
        )
        traces[str(t)] += 1
        if t.denominator > 1 and not example:
            example = f"{pos}={t}"
    check(sum(Fraction(x) * c for x, c in traces.items()) == m * n * p, "trace sum")
    shape = f"{m}x{n}x{p}"
    plan = json.loads((RES / "plans" / f"{shape}_r{r}.json").read_bytes())
    check(sum(g["products"] for g in plan["groups"]) == r, "plan")
    is_z = all(x.denominator == 1 for x in coeffs)
    check(is_z == (plan["field"] == "Z"), "domain")
    check(set(map(abs, coeffs)) <= ({1} if is_z else {1, 2, Fraction(1, 2)}), file)
    if (m, n, p, r) == (9, 13, 16, 1143):
        check(
            D == 4 and traces["5/4"] and set(map(abs, coeffs)) == {1, Fraction(1, 2)},
            "primary height",
        )
    adds = [nnz[0] - r, nnz[1] - r, nnz[2] - m * p]
    return dict(
        file=file.name,
        status="control" if plan.get("control") else "improvement",
        shape=shape,
        field=plan["field"],
        rank=r,
        pretrim=sum(g["budget"] for g in plan["groups"]),
        entries=(m * n * p) ** 2,
        D=D,
        height=max(max(abs(q.numerator), q.denominator) for q in coeffs),
        U=nnz[0],
        V=nnz[1],
        W=nnz[2],
        preA=adds[0],
        preB=adds[1],
        postC=adds[2],
        adds=sum(adds),
        zeros=r * (m * n + n * p + m * p) - sum(nnz),
        plus1=coeffs[1],
        minus1=coeffs[-1],
        plusHalf=coeffs[Fraction(1, 2)],
        minusHalf=coeffs[Fraction(-1, 2)],
        plus2=coeffs[2],
        minus2=coeffs[-2],
        crt40=sum(
            1 for g in plan["groups"] if sorted(g["shape"]) == [3, 3, 6] and g["budget"] == 40
        ),
        witness=example,
        traces=json.dumps(traces, sort_keys=True),
    )


def output(name, rows):
    with (RES / name).open("w") as file:
        writer = csv.DictWriter(file, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def dimensions(s):
    return tuple(map(int, s.split("x")))


def main():
    convolution()
    with (RES / "closure.csv").open() as f:
        closed = {(r["shape"], r["field"]): r for r in csv.DictReader(f)}
    with gzip.open(ROOT / "audit/permutations.csv.gz", "rt") as f:
        orders = {
            ((int(r["lo"]), int(r["mid"]), int(r["hi"])), r["order"]): r for r in csv.DictReader(f)
        }
    check(len(orders) == 4080, "six-order table")
    rows = [summary(f) for f in SCHEMES.glob("*.json.gz")]
    rows.sort(key=lambda r: (dimensions(r["shape"]), r["rank"]))
    comparisons = []
    changes = defaultdict(dict)
    for row in rows:
        s = row["shape"]
        d = dimensions(s)
        k = row["field"]
        rank = row["rank"]
        for order in permutations(range(3)):
            code = "".join("mnp"[i] for i in order)
            prior = orders[d, code]
            shape = "x".join(prior[x] for x in "mnp")
            check(dimensions(shape) == tuple(d[j] for j in order), "permutation")
            rec = dict(
                file=row["file"], status=row["status"], order=code, shape=shape, domain=k, rank=rank
            )
            for field in ("Z", "Q", "F2", "C"):
                ref = closed[s, field]
                check(ref["table"] == prior[field], "inconsistent table")
                rec[field] = prior[field]
                rec[field + "_closed"] = ref["with_restriction"]
                if k == "Z" or field in ("Q", "C"):
                    bound = int(ref["with_restriction"])
                    if rank < bound:
                        changes[s][field] = min(changes[s].get(field, bound), rank)
            ref = closed[s, k]
            passes = rank < min(
                int(ref[x]) for x in ("table", "closed", "sum", "tensor", "with_restriction")
            )
            check(passes == (row["status"] == "improvement"), "incorrect classification " + s)
            rec.update(best_sum=ref["sum"], best_tensor=ref["tensor"])
            comparisons.append(rec)
    output("comparisons.csv", comparisons)
    output("statistics.csv", rows)
    report = []
    for s in sorted(changes, key=dimensions):
        row = {"shape": s}
        for k in ("Q", "Z", "F2", "C"):
            ref = closed[s, k]
            row[k + "_table"] = ref["table"]
            row[k + "_closed"] = ref["with_restriction"]
            row[k + "_new"] = changes[s].get(k, "")
        report.append(row)
    output("bounds.csv", report)
    print("PASS", len(rows), "files", len(comparisons), "permutations", len(changes), "formats")
    print("strict improvements", dict(Counter(k for r in changes.values() for k in r)))
    print("CRT schemes", sum(bool(r["crt40"]) for r in rows))
    print("ternary schemes", sum(r["height"] == 1 for r in rows))


if __name__ == "__main__":
    main()
