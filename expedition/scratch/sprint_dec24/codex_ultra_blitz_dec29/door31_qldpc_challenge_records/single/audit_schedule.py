"""Count schedules after quotienting independent permutations within cells."""

from hook_order import bb, hook, solve
import itertools as it


def count(w, t):
    rows = bb(w, t)
    opts = []
    for i, r in enumerate(rows):
        others = rows[2:] if i < 2 else rows[:2]
        a = [u for u in it.permutations(r) if hook(u, others)]
        if i < 2:
            a = [
                u
                for u in a
                if all(
                    [q for q in u if q in v and q] == sorted(set(r) & set(v) - {0})
                    for v in others
                )
            ]
        opts.append(a)
    print("row options", list(map(len, opts)))
    totals = [0, 0]
    for x, y in it.product(*opts[:2]):
        if x.index(0) == y.index(0):
            continue
        candidates = [[], []]
        for slot, orders in enumerate(opts[2:]):
            for z in orders:
                if any(q in (a, b) for a, b, q in zip(x, y, z)):
                    continue
                valid = all(
                    sum(z.index(q) < r.index(q) for q in set(z) & set(r)) % 2 == 0
                    for r in (x, y)
                )
                candidates[slot].append((z.index(0), valid))
        from collections import Counter

        for mode in [0, 1]:
            g, h = [
                Counter(i for i, valid in o if valid or not mode) for o in candidates
            ]
            totals[mode] += sum((sum(h.values()) - h[i]) * g[i] for i in g)
    print("no-conflict and hook-safe, including commutation", totals)
    x = solve(w, t)
    print(
        "inversions",
        [
            [sum(z.index(q) < r.index(q) for q in set(z) & set(r)) for z in x[2:]]
            for r in x[:2]
        ],
    )


if __name__ == "__main__":
    count(5, 1)
if __name__ == "__main__":
    count(7, 3)
