"""Exact finite checks of the capped Property B potential and exposure.

The Fano example uses y0 = 1/3, y = 5/9 and d = 1/5. The checks concern
the identities and the coupling. They do not check asymptotic estimates.
"""

from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import prod


def check(condition):
    if not condition:
        raise AssertionError("finite identity failed")


def subsets(space):
    for size in range(len(space) + 1):
        yield from map(frozenset, combinations(space, size))


def potential(edges, vertices, k):
    u = len(edges)
    counts = [sum(x in edge for edge in edges) for x in vertices]

    def f(t):
        return Q(t * t, k + t)

    gamma = sum(Q(k * m * (u - m), (k + u) * (k + u - m)) for m in counts)
    # Pointwise contribution to y times the derivative, less 3 f(u).
    check(sum(f(u) - f(u - m) for m in counts) - 3 * f(u) == gamma)
    return gamma


def nested():
    vertices = range(5)
    triples = list(map(frozenset, combinations(vertices, 3)))
    for k in (1, 2, 5):
        gamma = {A: potential(A, vertices, k) for A in subsets(triples)}
        pairs = 0
        for B in gamma:
            for A in subsets(B):
                check(gamma[A] <= 2 * gamma[B])
                pairs += 1
        check(len(gamma) == 2**10 and pairs == 3**10)
        print(f"k={k}, {len(gamma)} pointwise identities, {pairs} nested pairs")


V = frozenset(range(7))
H = tuple(frozenset((i, (i + 1) % 7, (i + 3) % 7)) for i in V)
y0, y, d = Q(1, 3), Q(5, 9), Q(1, 5)


@cache
def expose(low):
    queried = frozenset()
    while True:
        weights = tuple(Q(0) if F & queried & low else
                        (1 - y0) ** (-len(F & queried)) for F in H)
        scale = len(H) + sum(weights)
        for x in sorted(V - queried):
            if sum(w for F, w in zip(H, weights) if x in F) > d * scale:
                queried = queried | {x}
                break
        else:
            return queried, weights, scale / len(H)


def fano():
    gamma = {A: potential([E for E in H if E <= A], V, 2) for A in subsets(V)}
    plain = weighted = Q(0)
    tilted, coupled = defaultdict(Q), defaultdict(Q)
    # Under T -> y0 + (1-y0) T the new rank is early iff T <= y0.
    check((y - y0) / (1 - y0) == y0)
    probs = (y0, y - y0, 1 - y)
    for states in product(range(3), repeat=len(V)):
        mass = prod(probs[s] for s in states)
        low = frozenset(x for x in V if states[x] == 0)
        early = frozenset(x for x in V if states[x] <= 1)
        queried, weights, S = expose(low)
        plain += mass * gamma[early]
        weighted += mass * S * gamma[early]
        for F, w in zip(H, weights):
            if w:
                tilted[F, queried, queried & low, early] += mass * w
            # Only queried members of F are transformed. Unqueried ranks
            # stay fixed even though the adaptive query path may change.
            moved, _, _ = expose(low - F)
            new_early = early - (moved & F - low)
            check(new_early <= early and gamma[new_early] <= 2 * gamma[early])
            coupled[F, moved, moved & (low - F), new_early] += mass
    check(tilted == coupled and sum(coupled.values()) == len(H))
    check(weighted == plain + sum(p * gamma[key[-1]]
                                  for key, p in coupled.items()) / len(H))
    check(0 < weighted <= 3 * plain)
    print(f"Fano plane, {3**len(V)} configurations, {len(coupled)} coupled outcomes")
    print(f"E[S Gamma] = {weighted}, 3 E[Gamma] = {3 * plain}")


if __name__ == "__main__":
    nested()
    fano()
