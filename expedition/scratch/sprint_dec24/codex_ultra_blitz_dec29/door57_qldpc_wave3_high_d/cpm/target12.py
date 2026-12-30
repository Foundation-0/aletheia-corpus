"""Additional search at distance 12 on low-dimensional shift spaces."""

from templates import template, pairs, gauge, solve
from collections import Counter
import json, csv, os, math
from pathlib import Path

base = Path(os.environ.get("UPSTREAM", ".work/main"))
with Path("results/search_thresholds.csv").open() as f:
    cut = {
        (int(x["n"]), int(x["w"])): int(x["packed_k"])
        for x in csv.DictReader(f)
        if x["locality"] == "2" and x["d"] == "12"
    }
seen = Counter()
with Path("results/inventory/board.csv").open() as f:
    pool = sorted(csv.DictReader(f), key=lambda x: -(int(x["d"]) ** 2) * int(x["k"]) / int(x["n"]))
for item in pool:
    n0, k0, d0, w = map(int, (item[i] for i in "nkdw"))
    if item["source"] != "main" or item["code_type"] != "CSS" or w not in (5, 6, 7, 8) or d0 < 8:
        continue
    slug = item["slug"]
    try:
        form = template(json.loads((base / "codes" / (slug + ".json")).read_bytes()))
        _, l, r, t, rows = form
        if l > 26 or r != t or r > 12 or l < 2 * r or 2 * r * w > 160:
            continue
        ix, eq = pairs(form)
        out = solve(ix, eq, gauge(ix, l))
    except ValueError:
        continue
    dim = len(out)
    key = (l, r, w, dim)
    if dim < 2 or dim > 5 or seen[key] > 5:
        continue
    seen[key] += 1
    for p in range(160 // l, 69 // l, -1):
        n = l * p
        if p**dim > 800000 or n - 2 * r * p + 2 <= cut[n, w]:
            continue
        for u in range(1, math.isqrt(p) + 1):
            if p % u or (p // u) % u:
                continue
            print(
                slug + ("_1x%dx%d" % (u, p // u) if u > 1 else ""),
                p,
                l,
                r,
                w,
                dim,
                1,
                u,
                p // u,
                1,
                400,
            )
            print(*(12 if k > cut[n, w] else 0 for k in range(n + 1)))
            for row in rows:
                print(len(row), *[c for c, _ in row])
            for v in out:
                print(*v)
