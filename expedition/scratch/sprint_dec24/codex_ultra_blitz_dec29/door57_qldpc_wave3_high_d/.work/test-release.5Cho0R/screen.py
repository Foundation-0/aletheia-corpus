from css_io import read
import csv
from pathlib import Path


def table(path):
    p = (
        Path("results/search_thresholds.csv")
        if path == "thresholds"
        else Path("results/inventory/" + path + ".csv")
    )
    with p.open() as f:
        return list(csv.DictReader(f))


t = {
    (int(r["locality"]), int(r["w"]), int(r["d"]), int(r["n"])): int(r["packed_k"])
    for r in table("thresholds")
}
db = table("board")


def tally(l, w, d, n):
    return t[l, w, d, n]


def parents(l=2):
    for r in db:
        if r["source"] != "main" or r["code_type"] != "CSS":
            continue
        n, k, d, w = map(int, (r[z] for z in "nkdw"))
        if n > 163 or not (6 <= d <= 15 and 4 <= w <= 8):
            continue
        if d < 9 and k * d * d <= 10 * (n - 1) and not (n <= 101 and d == 8):
            continue
        if k <= tally(l, w, d, n - 1):
            continue
        yield r["slug"], n, k, d, w


if __name__ == "__main__":
    for s, n, k, d, w in sorted(parents(), key=lambda v: (v[-1], v[3], v[1])):
        a = read(s)
        print(
            s,
            w,
            "gap",
            k - tally(2, w, d, n - 1),
            "redundancy",
            sum(map(len, a["checks"].values())) - n + k,
            "d-1",
            k - tally(2, w, d - 1, n - 1) if d > 6 else "-",
        )
