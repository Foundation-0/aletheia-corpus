"""Contract a pair or delete one qubit. Use a rank-preserving basis on the
other side to guarantee exactly the same logical dimension."""

from shorten import *


def contract(slug, n, k, d, w):
    c = read(slug)["checks"]
    for s, t in ("XZ", "ZX"):
        a = list(map(mask, c[s]))
        b = list(map(mask, c[t]))
        old = len(thin(b))
        pairs = {tuple(p) for row in c[t] for p in combinations(row, 2)}
        pairs.update((i, i) for i in range(n))
        possible = []
        for i, j in pairs:
            m = (1 << j) | (1 << i)
            bb = thin(strip(v, j) for v in b if not ((v & m).bit_count() & 1))
            if len(bb) != old - 1:
                continue
            possible.append((i, j))
        if not possible:
            continue
        forbid = {p for v in logs(n, c, s, d) for p in combinations(v, 2)}
        forbid.update((i, i) for i, j in forbid.copy())
        forbid.update((j, j) for i, j in forbid.copy())
        eligible = sorted(set(possible) - forbid)
        print("screen", slug, s, len(possible), len(eligible), flush=True)
        for i, j in eligible:
            m = (1 << j) | (1 << i)
            bb = thin(strip(v, j) for v in b if not ((v & m).bit_count() & 1))
            aa = thin(strip(v, j) ^ ((1 << i) if j != i and v & (1 << j) else 0) for v in a)
            if n - 1 - len(aa) - len(bb) != k:
                continue
            if call(n - 1, checks(s, aa, bb), s, d - 1):
                continue
            save(slug, s, [i, j], n - 1, aa, bb, ([], []), d)
            return


if __name__ == "__main__":
    Path(".work/short").mkdir(exist_ok=True)
    for item in sorted(parents(), key=lambda v: (v[3], v[4])):
        s, n, k, d, w = item
        if d < 9 or d > 14 or n > 161 or w < 5:
            continue
        contract(*item)
