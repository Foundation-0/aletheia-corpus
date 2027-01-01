"""Find a standard Levi representative for each of the fourteen E-type rows."""

import roots as e
from sympy import Matrix

if not __debug__:
    raise RuntimeError("Run without -O. The checks use assertions.")

# Rank, denominator, numerator, nodes of the centralizer, Bala--Carter label.
data = [
    (6, 9, 2, "012346", "A4+A1"),
    (6, 9, 4, "1245", "A2+A1"),
    (6, 9, 7, "24", "A1"),
    (7, 14, 3, "0123467", "A4+A2"),
    (7, 14, 9, "145", "2A1"),
    (7, 14, 11, "34", "A1"),
    (7, 18, 7, "02356", "A2+3A1"),
    (8, 10, 3, "01234568", "D4(a1)+A1"),
    (8, 15, 2, "02345678", "D7(a2)"),
    (8, 15, 4, "01234578", "D4(a1)+A2"),
    (8, 15, 7, "234578", "A2+A1"),
    (8, 20, 3, "01345678", "A6+A1"),
    (8, 20, 13, "3467", "2A1"),
    (8, 24, 19, "45", "A1"),
]


def path(C):
    p = [min(i for i in C if len(set(C) & set(e.adj[i])) < 2)]
    while len(p) < len(C):
        p.append(next(iter((set(e.adj[p[-1]]) & set(C)) - set(p))))
    return p


def wt(part):
    return sorted((j for b in part for j in range(1 - b, b, 2)), reverse=True)


def dif(v):
    return [a - b for a, b in zip(v, v[1:])]


def dlabel(part):
    w = wt(part)
    v = w[: len(w) // 2]
    return dif(v) + [v[-1] + v[-2]]


def labels(H, I):
    a = {}
    for C in e.components(H):
        t = e.typ(C)
        if t[0] == "A":
            nodes = path(C)
            sizes = [1]
            for i in nodes:
                if i in I:
                    sizes[-1] += 1
                else:
                    sizes.append(1)
            part = [sum(j >= b for j in sizes) for b in range(1, max(sizes) + 1)]
            a.update(zip(nodes, dif(wt(part))))
        elif t[0] == "D":
            nodes, part = {
                "D8": ([0, 8, 7, 6, 5, 4, 2, 3], [9, 5, 1, 1]),
                "D5": ([1, 3, 4, 2, 5], [5, 3, 1, 1]),
                "D4": ([5, 4, 2, 3], [3, 3, 1, 1]),
            }[t]
            assert sorted(nodes) == C
            a.update(zip(nodes, dlabel(part)))
        else:
            assert t == "E6"
            a.update({j: 2 * (j == 4) for j in C})
    return a


def dom(h):
    J = list(h)
    T = Matrix([[2 * (i == j) - (1 if j in e.adj[i] else 0) for i in J] for j in J])
    coeff = T.inv() * Matrix([h[i] for i in J])
    x = [
        sum(c * (2 * (i == j) - (1 if j in e.adj[i] else 0)) for i, c in zip(J, coeff))
        for j in range(e.r + 1)
    ]
    while min(x[1:]) < 0:
        i = x.index(min(x[1:]), 1)
        for j in e.adj[i]:
            x[j] += x[i]
        x[i] = -x[i]
    return x[1:]


def central(x):
    return e.r + sum(
        {0: 2, 1: 1}.get(sum(u * v for u, v in zip(x, b[1:])), 0) for b in e.R
    )


def matches_standard(name, x):
    for J in e.types(e.r):
        if 0 in J:
            continue
        L = e.typ(J)
        expect = {
            "D7(a2)": "D7",
            "D4(a1)+A1": "A1D4",
            "D4(a1)+A2": "A2D4",
            "2A1": "A1A1",
            "A2+3A1": "A1A1A1A2",
        }.get(name, "".join(sorted(name.split("+"))))
        if expect != L:
            continue
        h = {i: 2 for i in J}
        for C in e.components(J):
            if e.typ(C)[0] != "D":
                continue
            fork = next(i for i in C if len(set(C) & set(e.adj[i])) == 3)
            arms = [
                i for i in e.adj[fork] if i in C and len(set(C) & set(e.adj[i])) == 1
            ][:2]
            chain = path(sorted(set(C) - set(arms)))
            if chain[0] == fork:
                chain.reverse()
            assert chain[-1] == fork
            h.update(zip(chain + arms, dlabel([9, 5] if len(C) == 7 else [5, 3])))
        if dom(h) == x:
            return "".join(map(str, sorted(J)))
    raise AssertionError((name, x))


if __name__ == "__main__":
    for n, m, a, H0, name in data:
        e.setup(n)
        I = set(e.zeros(e.kac(m)))
        H = set(map(int, H0))
        assert I <= H and 0 not in I and all(i in (0, 1) for i in e.kac(m))
        cost = sum(v for i, v in enumerate(e.M) if i not in H)
        h = labels(H, I)
        x = dom(h)
        print(
            n,
            f"{a}/{m}",
            "".join(map(str, sorted(I))) or "-",
            H0,
            e.typ(H),
            name,
            "".join(map(str, x)),
            central(x),
            2 * len(e.R) * a // m,
            "Levi",
            matches_standard(name, x),
        )
        assert (
            central(x) * m == 2 * len(e.R) * a
            and cost == a
            and m * (e.r + e.count(I)) == 2 * len(e.R)
        )
