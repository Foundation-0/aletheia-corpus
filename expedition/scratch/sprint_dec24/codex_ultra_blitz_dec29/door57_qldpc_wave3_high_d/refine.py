"""Iterate rank-preserving contractions with exact distance tests."""

from shorten import *


def change(c, n, k, s, i, j, thin_out=False):
    t = "X" if s == "Z" else "Z"
    a = list(map(mask, c[s]))
    b = list(map(mask, c[t]))
    m = (1 << j) | (1 << i)
    bb = [strip(v, j) for v in b if not ((v & m).bit_count() & 1)]
    aa = [strip(v, j) ^ ((1 << i) if j != i and v & (1 << j) else 0) for v in a]
    aa = list(filter(None, aa))
    bb = list(filter(None, bb))
    if n - 1 - len(thin(aa)) - len(thin(bb)) != k:
        return
    return checks(s, thin(aa) if thin_out else aa, thin(bb) if thin_out else bb)


def lower(slug, c, n, k, d, w, moves, depth):
    if depth == 0:
        return
    for s, t in ("XZ", "ZX"):
        options = [(i, i) for i in range(n)] + sorted(
            {tuple(p) for row in c[t] for p in combinations(row, 2)}
        )
        forbid = {p for v in logs(n, c, s, d) for p in combinations(v, 2)}
        forbid.update((i, i) for i, j in forbid.copy())
        forbid.update((j, j) for i, j in forbid.copy())
        for i, j in options:
            if (i, j) in forbid:
                continue
            tmp = change(c, n, k, s, i, j)
            if not tmp or call(n - 1, tmp, s, d - 1):
                continue
            full = change(c, n, k, s, i, j, True)
            r = cert(n - 1, full)
            if r["d"] < d or r["k"] != k:
                continue
            step = moves + [[s, i, j]]
            print(slug, n - 1, k, r["d"], r["q"], step, flush=True)
            out = dict(source=slug, n=n - 1, k=k, d=r["d"], w=r["w"], q=r["q"], steps=step, checks=full)
            (Path(".work/refine") / (slug + ".json")).write_text(json.dumps(out))
            return lower(slug, tmp, n - 1, k, r["d"], w, step, depth - 1)


if __name__ == "__main__":
    Path(".work/refine").mkdir(exist_ok=True)
    for slug in sys.argv[1:]:
        if Path("lp", slug + ".json").exists():
            a = json.loads(Path("lp", slug + ".json").read_text())
        else:
            a = read(slug)
        c = a["checks"]
        n = a["n"]
        r = cert(n, c)
        lower(slug, c, n, r["k"], r["d"], r["w"], [], 20)
