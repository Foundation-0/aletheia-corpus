"""Root utilities for orbits.py. Node 0 is affine."""


def setup(n):
    global adj, M, R, r
    r = n
    M = [1] + {
        6: [1, 2, 2, 3, 2, 1],
        7: [2, 2, 3, 4, 3, 2, 1],
        8: [2, 3, 4, 6, 5, 4, 3, 2],
    }[n]
    adj = [[] for i in M]
    for a, b in [(1, 3), (2, 4), (0, {6: 2, 7: 1, 8: 8}[n])] + [
        (i, i + 1) for i in range(3, n)
    ]:
        adj[a].append(b)
        adj[b].append(a)
    R = {tuple(int(i == a) for i in range(n + 1)) for a in range(1, n + 1)}
    S = list(R)
    for rt in S:
        for i in range(1, n + 1):
            sig = 2 * rt[i] - sum(rt[j] for j in adj[i])
            if sig < 0:
                new = rt[:i] + (rt[i] + 1,) + rt[i + 1 :]
                if new not in R:
                    R.add(new)
                    S.append(new)
    assert len(R) == {6: 36, 7: 63, 8: 120}[n]


def kac(m):
    x = [m - sum(M) + 1] + [1] * r
    while min(x) < 0:
        i = x.index(min(x))
        c = x[i]
        for j in adj[i]:
            x[j] += c
        x[i] = -c
    return x


def components(A):
    A = set(A)
    while A:
        f = [A.pop()]
        for i in f:
            for j in adj[i]:
                if j in A:
                    A.remove(j)
                    f.append(j)
        yield sorted(f)


def typ(A):
    l = []
    for comp in components(A):
        s = len(comp)
        tt = "A"
        for i in comp:
            if len(set(comp) & set(adj[i])) == 3:
                tt = (
                    "D"
                    if min(sorted(map(len, components(set(comp) - {i})))[1:]) == 1
                    else "E"
                )
        l.append(tt + str(s))
    return "".join(sorted(l))


def zeros(x):
    return [i for i, a in enumerate(x) if a == 0]


def types(n):
    return [set(j for j in range(n + 1) if k >> j & 1) for k in range(1 << (n + 1))]


def count(A):
    return sum(
        {
            "A": i * (i + 1),
            "D": 2 * i * (i - 1),
            "E": {6: 72, 7: 126, 8: 240}.get(i, 0),
        }[t]
        for t, i in [(s[0], int(s[1])) for s in [typ(c) for c in components(A)]]
    )
