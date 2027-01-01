#!/usr/bin/env python3
"""Exact Wave 3B checks. Run with python -I -B, also under -O or -W error."""

from collections import Counter
from heapq import heappop, heappush
from itertools import combinations, combinations_with_replacement
from math import gcd
from random import Random


def require(condition, message):
    if not condition:
        raise ValueError(message)


def apery(gens):
    """Shortest paths mod m, then certify reachability and minimality."""
    m, *rest = gens
    w = [0] + [m * gens[-1]] * (m - 1)  # simple paths use at most m-1 edges
    queue = [(0, 0)]
    while queue:
        dist, r = heappop(queue)
        if dist != w[r]:
            continue
        for g in rest:
            v = dist + g
            j = v % m
            if v < w[j]:
                w[j] = v
                heappush(queue, (v, j))
    for r, v in enumerate(w):
        require(v % m == r and (not r or any(v - g == w[(r - g) % m] for g in rest)),
                ("path", gens, r, v))
        require(all(v + g >= w[(r + g) % m] for g in rest), ("shorter path", gens, r))
    return w


def atoms(candidates, w):
    """The table may use any positive modulus in the monoid."""
    m = len(w)
    return tuple(x for x in candidates
                 if not any(y < x and x - y >= w[(x - y) % m] for y in candidates))


def betti_degrees(gens, w):
    """Factorizations containing a fixed atom form a clique.

    The clique overlap graph has edge i,j iff n-g_i-g_j belongs to S.
    A disconnected graph has a component avoiding m. Each vertex g there
    has n-g in Ap(S,m), so only the degrees below need to be visited.
    """
    m = gens[0]
    candidates = {v + g for v in w for g in gens[1:]}
    answer = {}
    for n in candidates:
        unseen = [g for g in gens if n - g >= w[(n - g) % m]]
        components = 0
        while unseen:
            components += 1
            todo = [unseen.pop()]
            while todo and unseen:
                v = n - todo.pop()
                for j in range(len(unseen) - 1, -1, -1):
                    diff = v - unseen[j]
                    if diff >= w[diff % m]:
                        todo.append(unseen.pop(j))
        if components > 1:
            answer[n] = components - 1
    return answer


def literal_check(gens, w, pf, new, degrees):
    """Separate oracle. Enumerate exponent vectors, gaps and all splits."""
    m = gens[0]
    end = max(w) + gens[-1]
    fibers = [[] for _ in range(end + 1)]

    def build(i, n, vector):
        if i == len(gens):
            fibers[n].append(vector)
            return
        for exponent in range((end - n) // gens[i] + 1):
            build(i + 1, n + exponent * gens[i], vector + (exponent,))

    build(0, 0, ())
    s = {n for n, fiber in enumerate(fibers) if fiber}
    require(w == [min(x for x in range(r, end + 1, m) if x in s) for r in range(m)],
            ("literal Ap", gens))
    gaps = set(range(max(w) + 1)) - s
    maximal = {x for x in gaps if not any(y - x in s for y in gaps if y > x)}
    require(maximal == set(pf), ("literal PF", gens))
    t = s | maximal
    actual = tuple(n for n in sorted(t) if n and
                   not any(i in t and n - i in t for i in range(1, n // 2 + 1)))
    require(actual == new, ("literal T", gens, actual, new))
    graph = {}
    for n, fiber in enumerate(fibers):
        # One support per factorization, retaining duplicates. Adjacency is intersection.
        left = [sum(1 << i for i, v in enumerate(f) if v) for f in fiber]
        count = 0
        while left:
            count += 1
            seen = left.pop()
            while True:
                before = len(left)
                for j in range(before - 1, -1, -1):
                    if left[j] & seen:
                        seen |= left.pop(j)
                if before == len(left):
                    break
        if count > 1:
            graph[n] = count - 1
    require(graph == degrees, ("literal graph", gens, graph, degrees))


def inspect_semigroup(gens, literal=False):
    """Return None only for non-coprime or redundant increasing inputs."""
    if gcd(*gens) != 1:
        return None
    w = apery(gens)
    if atoms(gens, w) != gens:
        return None
    m = gens[0]
    pf = tuple(sorted(v - m for v in w[1:]
                      if all(v + g > w[(v + g) % m] for g in gens[1:])))
    require(pf and pf[-1] == max(w) - m and pf[0] > 0, ("Frobenius", gens, pf))
    # Every PF lowers a distinct residue minimum by exactly m.
    tw = w.copy()
    for p in pf:
        require(tw[p % m] == p + m, ("PF residue", gens, p))
        tw[p % m] = p
    new = atoms(sorted(gens + pf), tw)
    lost = tuple(g for g in gens if g not in new)
    bad = []
    for p, q in combinations_with_replacement(pf, 2):
        if p + q < w[(p + q) % m]:
            require(p + q in pf, ("T closure", gens, p, q))
            bad.append((p, q))
    degrees = betti_degrees(gens, w)
    beta = sum(degrees.values())
    require(beta >= len(gens) - 1, ("rank", gens, beta))
    if literal:
        literal_check(gens, w, pf, new, degrees)
    if len(gens) == 4:
        if len(pf) >= 5:
            require(not lost, ("B1", gens, pf, lost))
        if len(pf) == 4 and lost:
            require(len(lost) == 1 and len(new) == beta == 7 and set(pf) <= set(new),
                    ("B2", gens, pf, new, degrees))
        if len(pf) >= 4:
            require(not bad and set(pf) <= set(new), ("B3", gens, pf, bad, new))
    genus = sum(x // m for x in w)
    return pf, new, lost, bad, beta, genus


def samples():
    for g in combinations(range(4, 35), 4):
        yield "box", g, None
    rng = Random(314159265)
    for cap, size in ((350, 1200), (4000, 128), (50000, 6)):
        for _ in range(size):
            m = rng.randrange(cap // 2, cap + 1)
            # Include weights far beyond 64 bits.
            limit = 10 ** rng.randrange(6, 28)
            others = tuple(sorted(rng.randrange(limit, 2 * limit) for _ in range(3)))
            if len(set(others)) == 3:
                yield "random", (m,) + others, None
    for _ in range(128):
        m = rng.randrange(1000, 4501)
        yield "clustered", (m, *sorted(rng.sample(range(m + 1, 2 * m), 3))), None
    for q in range(4, 101, 2):
        yield "Bresinsky", (q * (q - 1), q * q - 1, q * (q + 1),
                            q * (q + 1) + q - 1), q
    for n in range(2, 33):
        k = 3 * n + 2
        for r in (k, k + 17):
            s = r * k + 3
            yield "Backelin", (s, s + 3, s + k - 1, s + k), n
    for h in range(1, 801, 2):
        if gcd(10, h) == 1:
            yield "almost symmetric", (10, 10 + h, 10 + 3 * h, 10 + 4 * h), h
    for d in range(2, 202):
        # Glue <5,6,7> to N using v = (2d-1)*5 + 6 coprime to d.
        yield "gluing", (5 * d, 6 * d, 7 * d, 10 * d + 1), d
    for j in range(1, 301):
        yield "loss", (7, 8 + 7 * j, 10 + 7 * j, 19 + 14 * j), j


def check_semigroups():
    kinds = Counter()
    seen = set()
    high = four = losses = pairs = diagonal = mixed = large = literal = 0
    max_type = max_beta = 0
    for family, gens, param in samples():
        direct = family == "box" and gens[-1] <= 24
        data = inspect_semigroup(gens, direct)
        if data is None:
            require(family in ("box", "random", "clustered"), ("invalid sample", family, gens))
            continue
        pf, new, lost, bad, beta, genus = data
        t = len(pf)
        if family == "Bresinsky":
            require((t, beta) == (2 * param - 3, 2 * param), (gens, pf, beta))
        if family == "Backelin":
            require(t >= 2 * param + 2, (gens, pf))
        if family == "almost symmetric":
            require(t == 3 and 2 * genus == pf[-1] + t and bad, (gens, pf, genus))
        if family == "gluing":
            require((t, beta) == (2, 4), ("gluing", gens, pf, beta))
        if family == "loss":
            require(t == 4 and lost == gens[-1:], (gens, pf, lost))
        kinds[family] += 1
        if gens in seen:
            continue
        seen.add(gens)
        literal += direct
        four += t == 4
        losses += t == 4 and bool(lost)
        high += t > 4
        large += gens[-1] > 2 ** 64
        max_type, max_beta = max(max_type, t), max(max_beta, beta)
        if t >= 4:
            pairs += t * (t + 1) // 2
        for p, q in bad:
            diagonal += p == q
            mixed += p != q
    require(min(four, high, large, losses, diagonal, mixed) > 0 and literal > 1000,
            ("coverage", kinds, literal))
    print("B samples (overlap allowed)", dict(kinds))
    print(f"B distinct={len(seen)} literal={literal} above64bit={large} "
          f"t4={four} t4-loss={losses} higher={high} max(t)={max_type} max(beta)={max_beta}")
    print(f"B3 t>=4 pairs={pairs} violations=0, lower-type diagonal={diagonal} mixed={mixed}")
    for gens, expected_pf, expected_lost in (
        ((4, 6, 7, 9), (2, 3, 5), (4, 6, 7, 9)),  # 4 = 2 + 2 in T
        ((7, 8, 10, 19), (9, 11, 12, 13), (19,)),
        ((7, 9, 10, 22), (11, 12, 13, 15), (22,)),  # 2Z = b
        ((10, 11, 13, 14, 29), (12, 15, 16, 17, 18, 19), (29,)),
    ):
        pf, new, lost, bad, beta, _ = inspect_semigroup(gens, True)
        require((pf, lost) == (expected_pf, expected_lost), ("witness", gens, pf, lost))
        if gens[0] == 4:
            require((2, 3) in bad, ("threshold", bad))
        if gens == (7, 9, 10, 22):
            require(2 * pf[0] == lost[0] and pf[-1] == lost[0] - gens[0],
                    ("double and difference", gens, pf, lost))
        print(f"{gens} PF={pf} atoms(T)={new} beta={beta}")


def meet_switch(covers):
    """Number colors from 1 in a linear extension. Reserve 0 for vacancies."""
    from itertools import product

    down = [set()]
    for x, parents in enumerate(covers, 1):
        require(all(0 < y < x for y in parents), ("covers", x, parents))
        down.append({x}.union(*(down[y] for y in parents)))

    def switch(x, y):
        if not x or not y:
            return y, x
        common = down[x] & down[y]
        greatest = [z for z in common if down[z] == common]
        require(len(greatest) == 1, ("missing meet", x, y))
        return x, greatest[0]

    labels = range(len(down))
    table = [[switch(x, y) for y in labels] for x in labels]
    require(len({p for row in table for p in row}) < len(labels) ** 2, "injective")
    for x, y, z in product(labels, repeat=3):
        u, v = table[x][y]
        w, t = table[v][z]
        lhs = (*table[u][w], t)
        u, v = table[y][z]
        w, t = table[x][u]
        rhs = (w, *table[t][v])
        require(lhs == rhs, ("braid", x, y, z, lhs, rhs))
    return table


def layer_depth(state, table, depths):
    """Trace actual sites and bond parity until a repeat or a solved node."""
    phase = 0
    path = []
    while state not in depths[phase]:
        # Negative labels encode indices on this unfinished path.
        depths[phase][state] = ~len(path)
        path.append((phase, state))
        out = list(state)
        # Odd bonds include the wraparound pair (-1, 0).
        for i in range(-phase, len(state) - phase, 2):
            out[i], out[i + 1] = table[state[i]][state[i + 1]]
        state = tuple(out)
        phase ^= 1
    depth = depths[phase][state]
    if depth < 0:
        start = ~depth
        period = len(path) - start
        require(period % 2 == 0 and len(state) % period == 0, ("period", period, state))
        for p, word in path[start:]:
            depths[p][word] = 0
        del path[start:]
        depth = 0
    for p, word in reversed(path):
        depth += 1
        depths[p][word] = depth
    return depth


def entry_bound(m, a, b):
    if not a or not b:
        return 0
    q, r = divmod(a - 1, b)
    return 2 * m - a + 1 + q * m + r + (m - b if r else 0)


def entry_witness(m, a, b):
    # Colors 1 and 2 form a chain in every test. Seed the left mover at site 1.
    word = [0] * (2 * m)
    for i in range(1, a + 1):
        word[2 * (i % m)] = 2
    for j in range(b):
        word[2 * (-j % m) + 1] = 2 if j else 1
    return tuple(word)


def census_rings(table, m):
    from itertools import product

    k = len(table) - 1
    depths = ({}, {})
    maxima = [[-1] * (m + 1) for _ in range(m + 1)]
    recurrent = 0
    for state in product(range(k + 1), repeat=2 * m):
        depth = layer_depth(state, table, depths)
        recurrent += depth == 0
        a, b = m - state[::2].count(0), m - state[1::2].count(0)
        if depth > maxima[a][b]:
            maxima[a][b] = depth
    expected = 2 * (k + 1) ** m - 1 + k * (2 ** m - 1) ** 2
    require(recurrent == expected, ("recurrent", k, m, recurrent, expected))
    for a, row in enumerate(maxima):
        for b, observed in enumerate(row):
            witness = entry_witness(m, a, b)
            require(observed == entry_bound(m, a, b) == depths[0][witness],
                    ("entry", k, m, a, b, observed))
    require(max(map(max, maxima)) == m * m + 1, ("global", k, m))
    return len(depths[0]), recurrent


def check_braid():
    boolean = tuple(tuple(1 + (x ^ bit) for bit in (1, 2, 4) if x & bit)
                    for x in range(8))
    cases = (
        ("chain", ((), (1,)), 5),
        ("fork", ((), (1,), (1,)), 4),
        ("tree", ((), (1,), (1,), (2,), (2,)), 3),
        ("M3", ((), (1,), (1,), (1,), (2, 3, 4)), 3),
        ("N5", ((), (1,), (1,), (2,), (3, 4)), 3),
        ("Boolean3", boolean, 2),
    )
    total = recurrent = 0
    for name, covers, limit in cases:
        table = meet_switch(covers)
        for m in range(1, limit + 1):
            n, rec = census_rings(table, m)
            total += n
            recurrent += rec
    count = 0
    table = meet_switch(boolean)
    for m in (7, 12, 23, 32):
        for a in range(m + 1):
            for b in range(m + 1):
                observed = layer_depth(entry_witness(m, a, b), table, ({}, {}))
                require(observed == entry_bound(m, a, b), ("large", m, a, b, observed))
                count += 1
    print(f"C1 {len(cases)} posets, {total} states, {recurrent} recurrent, "
          f"{count} additional extremizers")


if __name__ == "__main__":
    check_semigroups()
    check_braid()
    print("PASS")
