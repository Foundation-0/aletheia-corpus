"""Shorten a CSS code, then trade logical qubits for sparse checks.
This is a search procedure. The actual final test always recomputes distances.
"""

from css_io import *
from screen import *
from itertools import combinations
import sys


def mask(v):
    return sum(1 << i for i in v)


def indices(v):
    while v:
        low = v & -v
        yield low.bit_length() - 1
        v -= low


def strip(x, i):
    return (x & ((1 << i) - 1)) + ((x >> (i + 1)) << i)


def basis(rows):
    b = {}
    out = []
    for r in rows:
        v = r
        while v:
            p = v.bit_length() - 1
            if p not in b:
                b[p] = v
                out.append(r)
                break
            v ^= b[p]
    return out, b


def thin(rows):
    return basis(rows)[0]


def rem(v, b):
    for p in sorted(b, reverse=True):
        if (v >> p) & 1:
            v ^= b[p]
    return v


def checks(s, a, b):
    return {k: [list(indices(x)) for x in r] for k, r in [(s, a), ("Z" if s == "X" else "X", b)]}


def promotion(a, b, short, options, budget, limit=6000):
    space = basis(a)[1]
    classes = {rem(x, space): x for x in short}
    classes.pop(0, None)
    if not classes:
        return [], []
    # Transpose the class bits to evaluate intersection parities in bulk.
    cols = [0] * 192
    for j, v in enumerate(classes):
        for i in indices(v):
            cols[i] |= 1 << j
    masks = {}
    for v in options:
        m = 0
        for i in indices(v):
            m ^= cols[i]
        if m:
            masks.setdefault(m, v)
    c = list(classes)
    allbits = (1 << len(c)) - 1

    def visit(todo, left, avail):
        nonlocal limit
        if not todo:
            return [], []
        if not left or limit <= 0:
            return
        limit -= 1
        if todo.bit_count() < 1 << left:
            keep = thin(c[i] for i in indices(todo))
            if len(keep) <= left:
                return [classes[v] for v in keep], []
        if todo in masks:
            return [], [masks[todo]]
        if left == 1:
            for m in avail:
                if m & todo == todo:
                    return [], [masks[m]]
            return
        # Keep one check for each restriction. Try hits in descending coverage.
        sub = {m & todo: m for m in avail if m & todo}
        pool = [sub[m] for m in sorted(sub, key=int.bit_count)]
        while pool and limit > 0:
            m = pool.pop()
            ans = visit(todo & ~m, left - 1, pool)
            if ans:
                return ans[0], ans[1] + [masks[m]]

    for depth in range(1, budget + 1):
        limit = 6000 if depth < 4 else 2000
        r = visit(allbits, depth, list(masks))
        if r:
            return r


def save(slug, s, moves, n, a, b, add, expected):
    c = checks(s, a + add[0], b + add[1])
    r = cert(n, c)
    if r["d"] < expected:
        return False  # a sum of repaired classes may survive
    title = f"{n}-{r['k']}-{r['d']}-w{r['w']}"
    print("HIT", title, slug, s, moves, "q", r["q"], "budget", list(map(len, add)), flush=True)
    path = Path(".work/short") / (
        title + "-" + slug + "-" + s + "-" + "-".join(map(str, moves)) + ".json"
    )
    path.write_text(
        json.dumps(
            dict(
                n=n,
                checks=c,
                source=slug,
                side=s,
                moves=moves,
                add=checks(s, *add),
                k=r["k"],
                d=r["d"],
                w=r["w"],
            )
        )
    )
    return True


def scan(slug, n, k, d, w, samples=8, locality=2):
    target = tally(locality, w, d, n - 1) + 1
    if d < 8:
        target = max(target, 10 * (n - 1) // (d * d) + 1)
    if target > k:
        return
    c = read(slug)["checks"]
    for s, t in ("XZ", "ZX"):
        old = list(map(mask, c[s]))
        opp = list(map(mask, c[t]))
        options = list(map(mask, logs(n, c, t, w))) if d <= w else []
        seen = set()
        for i in range(n):
            a = thin(strip(v, i) for v in old)
            b = thin(strip(v, i) for v in opp if not ((v >> i) & 1))
            budget = n - 1 - len(a) - len(b) - target
            if budget < 0:
                continue
            tmp = checks(s, a, b)
            forced = list(map(mask, logs(n - 1, tmp, t, d - 1)))
            if any(v.bit_count() > w for v in forced):
                continue
            b = thin(b + forced)
            budget = n - 1 - len(a) - len(b) - target
            if budget < 0:
                continue
            tmp = checks(s, a, b)
            short = list(map(mask, logs(n - 1, tmp, s, d - 1)))
            opts = [strip(v, i) for v in options if not ((v >> i) & 1)]
            key = (len(a), len(b), len(short), len(opts))
            if key in seen:
                continue
            seen.add(key)
            print("test", slug, s, i, "sizes", key, "budget", budget, flush=True)
            r = promotion(a, b, short, opts, budget)
            if r:
                if not all(v.bit_count() <= w for v in r[0]):
                    continue
                if not save(slug, s, [i], n - 1, a, b, r, d):
                    continue
                if n - 1 - len(a) - len(b) - sum(map(len, r)) >= k - 1:
                    return
            if len(seen) >= samples:
                break


if __name__ == "__main__":
    Path(".work/short").mkdir(exist_ok=True)
    for s in sys.argv[1:]:
        r = next(x for x in db if x["slug"] == s)
        scan(s, *[int(r[x]) for x in "nkdw"])
