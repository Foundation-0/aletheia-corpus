"""Weight restrictions and perpendicular root systems for E7 over a splitting field."""
from itertools import combinations, product

SIGNS = (-1, 1)


def pair(i, j, a, b, rank=8):
    v = [0] * rank
    v[i], v[j] = 2 * a, 2 * b
    return tuple(v)


def orthogonal_roots(rank):
    return {pair(i, j, a, b, rank) for i, j in combinations(range(rank), 2)
            for a, b in product(SIGNS, repeat=2)}


def spin(rank, parity):
    return {v for v in product(SIGNS, repeat=rank) if v.count(-1) % 2 == parity}


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def restrictions(roots, level):
    # Pair with the first A1 coroot. The first six coordinates retain scale two.
    subset = [r for r in roots if r[6] + r[7] == 2 * level]
    weights = {((r[6] - r[7]) // 2, r[:6]) for r in subset}
    assert len(weights) == len(subset)
    return weights


def check_branching():
    e8 = orthogonal_roots(8) | spin(8, 0)
    e7 = {r for r in e8 if r[6] + r[7] == 0}
    assert (len(e8), len(e7)) == (240, 126)
    vector = {tuple(2 * sign * (j == i) for j in range(6))
              for i in range(6) for sign in SIGNS}
    minuscule = set(product(SIGNS, vector)) | set(product([0], spin(6, 0)))
    assert len(minuscule) == 56 and minuscule == restrictions(e8, 1)
    a1 = {(-2, (0,) * 6), (2, (0,) * 6)}
    d6 = {(0, r) for r in orthogonal_roots(6)}
    mixed = set(product(SIGNS, spin(6, 1)))
    assert (len(a1), len(d6), len(mixed)) == (2, 60, 64)
    assert a1 | d6 | mixed == restrictions(e8, 0)
    print("E7 minuscule: 24 + 32 = 56")
    print("E7 adjoint including Cartan: 3 + 66 + 64 = 133")
    return e7


def check_triples(e7):
    alpha = pair(6, 7, 1, -1)
    counts = {8: 0, 24: 0}
    for signs in product(SIGNS, repeat=3):
        selected = [alpha] + [pair(2*i, 2*i+1, 1, s) for i, s in enumerate(signs)]
        other = [pair(2*i, 2*i+1, 1, -s) for i, s in enumerate(signs)]
        complement = {r for r in e7 if all(dot(r, b) == 0 for b in other)}
        expected = {tuple(s * x for x in r) for r in selected for s in SIGNS}
        if signs.count(-1) % 2:
            # The odd half-spin representation is S_+ in the paper.
            expected |= {tuple(dot(t, col) // 2 for col in zip(*selected))
                         for t in product(SIGNS, repeat=4)}
        assert expected == complement, signs
        counts[len(complement)] += 1
    assert counts == {8: 4, 24: 4}
    print("Perpendicular systems: 4 of type D4, 4 of type A1^4")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    check_triples(check_branching())
