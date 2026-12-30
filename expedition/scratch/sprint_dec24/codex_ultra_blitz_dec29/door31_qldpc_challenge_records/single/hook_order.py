import itertools as it


def bb(w, t):
    s = w - 1 - t
    a = range(1, t + 1)
    b = range(t + 1, w)
    c = range(w, w + s)
    d = range(w + s, 2 * w - 1)
    return [[0, *a, *b], [0, *c, *d], [0, *a, *c], [0, *b, *d]]


def synd(q, rows):
    return sum(1 << i for i, r in enumerate(rows) if q in r)


def hook(order, rows):
    a = 0
    for q in order[:-1]:
        a ^= synd(q, rows)
        if not a:
            return False
    return a == synd(order[-1], rows)


def solve(w, t):
    rows = bb(w, t)
    perm = [[] for _ in rows]
    for i, row in enumerate(rows):
        others = rows[2:] if i < 2 else rows[:2]
        for order in it.permutations(row):
            if i < 2 and [q for q in order if q in others[0] and q] != sorted(
                set(row) & set(others[0]) - {0}
            ):
                continue
            if i < 2 and [q for q in order if q in others[1] and q] != sorted(
                set(row) & set(others[1]) - {0}
            ):
                continue
            if hook(order, others):
                perm[i].append(order)

    def rec(p):
        i = len(p)
        if i == 4:
            return p
        for order in perm[i]:
            if any(q == r for row in p for q, r in zip(order, row)):
                continue
            if i >= 2 and any(
                sum(order.index(q) < row.index(q) for q in set(order) & set(row)) % 2
                for row in p[:2]
            ):
                continue
            z = rec(p + [order])
            if z:
                return z

    return rec([])


if __name__ == "__main__":
    for w in (5, 7):
        for t in range(1, w // 2 + 1, 2):
            p = solve(w, t)
            print(w, t, bb(w, t), p)
