"""Finite valuation checks for Notes IV and VI."""

from itertools import combinations, product
from typing import NamedTuple


class Route(NamedTuple):
    a: int
    b: int
    examined: int
    full_models: tuple
    without_q: tuple  # countermodel counts for A0 and A1
    without_bundle: tuple  # same counts when all of Lambda0 is removed


def implies(left, right):
    return not left or right


def inspect(a, b):
    """Test entailment by searching for countermodels to each goal."""
    models = []
    without_q = [0, 0]
    without_bundle = [0, 0]
    examined = 0
    for row in product(range(2), repeat=10):
        examined += 1
        p, q, hs, hd, u, v, a0, a1, b0, b1 = row
        A, B, C = (a0, a1), (b0, b1), (p and q, v)
        retained = p and implies(p, hs) and implies(q, hd)
        second = u and implies(u, v)
        links = all(
            implies(B[i ^ a], A[i]) and implies(C[i ^ b], B[i])
            for i in range(2)
        )
        if not (second and links):
            continue
        if retained and q:
            models.append(row)
        for i in range(2):
            if not A[i]:
                without_bundle[i] += 1
                if retained:
                    without_q[i] += 1
    return Route(a, b, examined, tuple(models), tuple(without_q), tuple(without_bundle))


def routes():
    return [inspect(a, b) for a, b in product(range(2), repeat=2)]


def transcripts(route):
    """Project each full model to the three local records before any deletion.

    All requests use the same fixed label order. Private routing bits stay
    local. The derived dependence bit is deliberately absent from the records.
    """
    for row in route.full_models:
        p, q, hs, hd, u, v, a0, a1, b0, b1 = row
        A, B, C = (a0, a1), (b0, b1), (p and q, v)
        yield {
            "S1": ((p, q, hs, hd, u, v), A, C),
            "M1": (route.a, A, B),
            "M2": (route.b, B, C),
        }


def possible_dependencies(runs, *observers):
    """Return possible values of D for each observed record."""
    groups = {}
    for run in runs:
        needed = run.without_q[0] > 0
        for record in transcripts(run):
            view = tuple(record[agent] for agent in observers)
            groups.setdefault(view, set()).add(needed)
    return groups


def lamp_cases():
    """Only the Boolean case split under the at-most-one-red condition."""
    for green in product((False, True), repeat=3):
        if green.count(False) > 1:
            continue
        pairs = tuple(
            (i + 1, j + 1) for i, j in combinations(range(3), 2)
            if green[i] and green[j]
        )
        yield green, pairs
